// Lean compiler output
// Module: Lean.Meta.Eval
// Imports: public import Lean.AddDecl public import Lean.Meta.Check public import Lean.Util.CollectLevelParams import Lean.Compiler.Options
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
lean_object* lean_mk_array(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addAndCompile(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
uint8_t lean_has_compile_error(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
struct lean_results_1 l_Lean_Environment_evalConst___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_meta_restrict;
extern lean_object* l_Lean_Elab_abortCommandExceptionId;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_Compiler_compiler_relaxedMetaCheck;
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
extern lean_object* l_Lean_maxRecDepth;
extern lean_object* l_Lean_Compiler_compiler_postponeCompile;
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_markMeta(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
struct lean_results_1 l_Lean_traceBlock___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_async;
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkPrivateName(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_collectLevelParams(lean_object*, lean_object*);
lean_object* l_Lean_Environment_importEnv_x3f(lean_object*);
lean_object* l_Lean_Expr_getUsedConstants(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_Environment_isImportedConst(lean_object*, lean_object*);
lean_object* l_Lean_Environment_unlockAsync(lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHasTypeButIsExpectedMsg___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__7___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg___boxed(lean_object*);
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Cannot evaluate `"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__0 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__1;
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "`: code generation is disabled by `meta.restrict`"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__2 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___boxed(lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_evalExprCore_spec__7(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_evalExprCore_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4;
static const lean_string_object l_Lean_Meta_evalExprCore___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "compiler env"};
static const lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__5_value;
static const lean_string_object l_Lean_Meta_evalExprCore___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_tmp"};
static const lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__6 = (const lean_object*)&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__6_value;
static const lean_ctor_object l_Lean_Meta_evalExprCore___redArg___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__6_value),LEAN_SCALAR_PTR_LITERAL(156, 26, 231, 16, 169, 5, 155, 241)}};
static const lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__7 = (const lean_object*)&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__7_value;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__8;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__9;
static const lean_array_object l_Lean_Meta_evalExprCore___redArg___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__10 = (const lean_object*)&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__10_value;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__11;
static const lean_string_object l_Lean_Meta_evalExprCore___redArg___lam__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "failed to evaluate expression, it contains metavariables"};
static const lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__12 = (const lean_object*)&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__12_value;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__13;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__15;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExprCore___redArg___lam__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExprCore___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExprCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "unexpected type at evalExpr"};
static const lean_object* l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExpr_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExpr_x27___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExpr_x27(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_evalExpr___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_evalExpr___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_evalExpr___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_Meta_evalExpr___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "unexpected type at `evalExpr` "};
static const lean_object* l_Lean_Meta_evalExpr___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_evalExpr___redArg___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_Meta_evalExpr___redArg___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExpr___redArg___lam__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExpr___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExpr___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExpr(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = l_Lean_Expr_hasMVar(v_e_1_);
if (v___x_4_ == 0)
{
uint8_t v_tag_5_; 
v_tag_5_ = 0;
struct lean_results_1 _res = {v_e_1_, v_tag_5_};
return _res;
}
else
{
lean_object* v___x_6_; lean_object* v_mctx_7_; lean_object* v___x_8_; lean_object* v_fst_9_; lean_object* v_snd_10_; lean_object* v___x_11_; lean_object* v_cache_12_; lean_object* v_zetaDeltaFVarIds_13_; lean_object* v_postponed_14_; lean_object* v_diag_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_24_; 
v___x_6_ = lean_st_ref_get(v___y_2_);
v_mctx_7_ = lean_ctor_get(v___x_6_, 0);
lean_inc_ref(v_mctx_7_);
lean_dec(v___x_6_);
v___x_8_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1_, v_mctx_7_);
v_fst_9_ = lean_ctor_get(v___x_8_, 0);
lean_inc(v_fst_9_);
v_snd_10_ = lean_ctor_get(v___x_8_, 1);
lean_inc(v_snd_10_);
lean_dec_ref(v___x_8_);
v___x_11_ = lean_st_ref_take(v___y_2_);
v_cache_12_ = lean_ctor_get(v___x_11_, 1);
v_zetaDeltaFVarIds_13_ = lean_ctor_get(v___x_11_, 2);
v_postponed_14_ = lean_ctor_get(v___x_11_, 3);
v_diag_15_ = lean_ctor_get(v___x_11_, 4);
v_isSharedCheck_24_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_24_ == 0)
{
lean_object* v_unused_25_; 
v_unused_25_ = lean_ctor_get(v___x_11_, 0);
lean_dec(v_unused_25_);
v___x_17_ = v___x_11_;
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_diag_15_);
lean_inc(v_postponed_14_);
lean_inc(v_zetaDeltaFVarIds_13_);
lean_inc(v_cache_12_);
lean_dec(v___x_11_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v___x_20_; 
if (v_isShared_18_ == 0)
{
lean_ctor_set(v___x_17_, 0, v_snd_10_);
v___x_20_ = v___x_17_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v_snd_10_);
lean_ctor_set(v_reuseFailAlloc_23_, 1, v_cache_12_);
lean_ctor_set(v_reuseFailAlloc_23_, 2, v_zetaDeltaFVarIds_13_);
lean_ctor_set(v_reuseFailAlloc_23_, 3, v_postponed_14_);
lean_ctor_set(v_reuseFailAlloc_23_, 4, v_diag_15_);
v___x_20_ = v_reuseFailAlloc_23_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
lean_object* v___x_21_; uint8_t v_tag_22_; 
v___x_21_ = lean_st_ref_put(v___y_2_, v___x_20_);
v_tag_22_ = 0;
struct lean_results_1 _res = {v_fst_9_, v_tag_22_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg(v_e_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg(v_e_30_, v___y_32_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___boxed(lean_object* v_e_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_){
_start:
{
lean_object* v_res_44_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0(v_e_38_, v___y_39_, v___y_40_, v___y_41_, v___y_42_);
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
lean_dec(v___y_42_);
lean_dec_ref(v___y_41_);
lean_dec(v___y_40_);
lean_dec_ref(v___y_39_);
return v_res_44_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_45_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_46_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0);
v___x_47_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_47_, 0, v___x_46_);
return v___x_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg(){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__1);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___boxed(lean_object* v___dummy_50_){
_start:
{
lean_object* v_res_51_; 
v_res_51_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg();
return v_res_51_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0(void){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg();
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2(lean_object* v_00_u03b2_53_){
_start:
{
lean_object* v___x_54_; 
v___x_54_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__3(lean_object* v_opts_55_, lean_object* v_opt_56_){
_start:
{
lean_object* v_name_57_; lean_object* v_defValue_58_; lean_object* v_map_59_; lean_object* v___x_60_; 
v_name_57_ = lean_ctor_get(v_opt_56_, 0);
v_defValue_58_ = lean_ctor_get(v_opt_56_, 1);
v_map_59_ = lean_ctor_get(v_opts_55_, 0);
v___x_60_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_59_, v_name_57_);
if (!lean_is_scalar(v___x_60_))
{
lean_object* v_val_61_; 
v_val_61_ = lean_ctor_get(v___x_60_, 0);
lean_inc(v_val_61_);
lean_dec_ref_known(v___x_60_, 1);
if (lean_obj_tag(v_val_61_) == 3)
{
lean_object* v_v_62_; 
v_v_62_ = lean_ctor_get(v_val_61_, 0);
lean_inc(v_v_62_);
lean_dec_ref_known(v_val_61_, 1);
return v_v_62_;
}
else
{
lean_dec(v_val_61_);
lean_inc(v_defValue_58_);
return v_defValue_58_;
}
}
else
{
lean_inc(v_defValue_58_);
return v_defValue_58_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__3___boxed(lean_object* v_opts_63_, lean_object* v_opt_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__3(v_opts_63_, v_opt_64_);
lean_dec_ref(v_opt_64_);
lean_dec_ref(v_opts_63_);
return v_res_65_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6_spec__10(lean_object* v_msgData_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_){
_start:
{
lean_object* v___x_72_; lean_object* v_env_73_; uint8_t v___x_74_; lean_object* v_env_75_; lean_object* v___x_76_; lean_object* v_toCold_77_; lean_object* v_mctx_78_; lean_object* v_lctx_79_; lean_object* v_options_80_; lean_object* v___x_81_; lean_object* v___x_82_; uint8_t v_tag_83_; 
v___x_72_ = lean_st_ref_get(v___y_70_);
v_env_73_ = lean_ctor_get(v___x_72_, 0);
lean_inc_ref(v_env_73_);
lean_dec(v___x_72_);
v___x_74_ = 0;
v_env_75_ = l_Lean_Environment_setRecordingDeps(v_env_73_, v___x_74_);
v___x_76_ = lean_st_ref_get(v___y_68_);
v_toCold_77_ = lean_ctor_get(v___y_69_, 0);
v_mctx_78_ = lean_ctor_get(v___x_76_, 0);
lean_inc_ref(v_mctx_78_);
lean_dec(v___x_76_);
v_lctx_79_ = lean_ctor_get(v___y_67_, 2);
v_options_80_ = lean_ctor_get(v_toCold_77_, 2);
lean_inc_ref(v_options_80_);
lean_inc_ref(v_lctx_79_);
v___x_81_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_81_, 0, v_env_75_);
lean_ctor_set(v___x_81_, 1, v_mctx_78_);
lean_ctor_set(v___x_81_, 2, v_lctx_79_);
lean_ctor_set(v___x_81_, 3, v_options_80_);
v___x_82_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_82_, 0, v___x_81_);
lean_ctor_set(v___x_82_, 1, v_msgData_66_);
v_tag_83_ = 0;
struct lean_results_1 _res = {v___x_82_, v_tag_83_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6_spec__10___boxed(lean_object* v_msgData_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6_spec__10(v_msgData_84_, v___y_85_, v___y_86_, v___y_87_, v___y_88_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v___y_88_);
lean_dec_ref(v___y_87_);
lean_dec(v___y_86_);
lean_dec_ref(v___y_85_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(lean_object* v_msg_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_){
_start:
{
lean_object* v_ref_97_; lean_object* v___y_98_; uint8_t v___y_99_; lean_object* v___x_100_; uint8_t v_tag_101_; 
v_ref_97_ = lean_ctor_get(v___y_94_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6_spec__10(v_msg_91_, v___y_92_, v___y_93_, v___y_94_, v___y_95_);
v___y_98_ = _res.v0;
v___y_99_ = _res.v1;
}
lean_inc(v_ref_97_);
v___x_100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_100_, 0, v_ref_97_);
lean_ctor_set(v___x_100_, 1, v___y_98_);
v_tag_101_ = 1;
struct lean_results_1 _res = {v___x_100_, v_tag_101_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg___boxed(lean_object* v_msg_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_){
_start:
{
lean_object* v_res_108_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(v_msg_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_);
v_res_108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_108_, 0, _res.v0);
}
lean_dec(v___y_106_);
lean_dec_ref(v___y_105_);
lean_dec(v___y_104_);
lean_dec_ref(v___y_103_);
return v_res_108_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__7(lean_object* v_opts_109_, lean_object* v_opt_110_){
_start:
{
lean_object* v_name_111_; lean_object* v_defValue_112_; lean_object* v_map_113_; lean_object* v___x_114_; 
v_name_111_ = lean_ctor_get(v_opt_110_, 0);
v_defValue_112_ = lean_ctor_get(v_opt_110_, 1);
v_map_113_ = lean_ctor_get(v_opts_109_, 0);
v___x_114_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_113_, v_name_111_);
if (!lean_is_scalar(v___x_114_))
{
lean_object* v_val_116_; 
v_val_116_ = lean_ctor_get(v___x_114_, 0);
lean_inc(v_val_116_);
lean_dec_ref_known(v___x_114_, 1);
if (lean_obj_tag(v_val_116_) == 1)
{
uint8_t v_v_117_; 
v_v_117_ = lean_ctor_get_uint8(v_val_116_, 0);
lean_dec_ref_known(v_val_116_, 0);
return v_v_117_;
}
else
{
uint8_t v___x_118_; 
lean_dec(v_val_116_);
v___x_118_ = lean_unbox(v_defValue_112_);
return v___x_118_;
}
}
else
{
uint8_t v___x_115_; 
v___x_115_ = lean_unbox(v_defValue_112_);
return v___x_115_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__7___boxed(lean_object* v_opts_119_, lean_object* v_opt_120_){
_start:
{
uint8_t v_res_121_; lean_object* v_r_122_; 
v_res_121_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__7(v_opts_119_, v_opt_120_);
lean_dec_ref(v_opt_120_);
lean_dec_ref(v_opts_119_);
v_r_122_ = lean_box(v_res_121_);
return v_r_122_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_123_ = lean_box(0);
v___x_124_ = l_Lean_Elab_abortCommandExceptionId;
v___x_125_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_125_, 0, v___x_124_);
lean_ctor_set(v___x_125_, 1, v___x_123_);
return v___x_125_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg(){
_start:
{
lean_object* v___x_127_; uint8_t v_tag_128_; 
v___x_127_ = lean_obj_once(&l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg___closed__0, &l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg___closed__0);
v_tag_128_ = 1;
struct lean_results_1 _res = {v___x_127_, v_tag_128_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg___boxed(lean_object* v___y_129_){
_start:
{
lean_object* v_res_130_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg();
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
return v_res_130_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_132_; lean_object* v___x_133_; 
v___x_132_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__0));
v___x_133_ = l_Lean_stringToMessageData(v___x_132_);
return v___x_133_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_135_; lean_object* v___x_136_; 
v___x_135_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__2));
v___x_136_ = l_Lean_stringToMessageData(v___x_135_);
return v___x_136_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg(lean_object* v_constName_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_){
_start:
{
lean_object* v___x_143_; lean_object* v___x_144_; uint8_t v___x_145_; 
v___x_143_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_140_);
v___x_144_ = l_Lean_meta_restrict;
v___x_145_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__7(v___x_143_, v___x_144_);
lean_dec_ref(v___x_143_);
if (v___x_145_ == 0)
{
lean_dec(v_constName_137_);
return l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg();
}
else
{
lean_object* v___x_148_; uint8_t v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___y_154_; uint8_t v___y_155_; uint8_t v_tag_156_; 
v___x_148_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__1, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__1_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__1);
v___x_149_ = 0;
v___x_150_ = l_Lean_MessageData_ofConstName(v_constName_137_, v___x_149_);
v___x_151_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_151_, 0, v___x_148_);
lean_ctor_set(v___x_151_, 1, v___x_150_);
v___x_152_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__3, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__3_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__3);
v___x_153_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_153_, 0, v___x_151_);
lean_ctor_set(v___x_153_, 1, v___x_152_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(v___x_153_, v___y_138_, v___y_139_, v___y_140_, v___y_141_);
v___y_154_ = _res.v0;
v___y_155_ = _res.v1;
}
v_tag_156_ = 1;
struct lean_results_1 _res = {v___y_154_, v_tag_156_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___boxed(lean_object* v_constName_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_){
_start:
{
lean_object* v_res_163_; 
{
struct lean_results_1 _res = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg(v_constName_157_, v___y_158_, v___y_159_, v___y_160_, v___y_161_);
v_res_163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_163_, 0, _res.v0);
}
lean_dec(v___y_161_);
lean_dec_ref(v___y_160_);
lean_dec(v___y_159_);
lean_dec_ref(v___y_158_);
return v_res_163_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___redArg(lean_object* v_x_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_){
_start:
{
if (lean_ptr_tag(v_x_164_) == 0)
{
lean_object* v_a_170_; lean_object* v___x_171_; 
v_a_170_ = lean_ctor_get(v_x_164_, 0);
lean_inc(v_a_170_);
lean_dec_ref_known(v_x_164_, 1);
v___x_171_ = l_Lean_stringToMessageData(v_a_170_);
return l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(v___x_171_, v___y_165_, v___y_166_, v___y_167_, v___y_168_);
}
else
{
lean_object* v_a_174_; uint8_t v_tag_175_; 
v_a_174_ = lean_ctor_get(v_x_164_, 0);
lean_inc(v_a_174_);
lean_dec_ref_known(v_x_164_, 1);
v_tag_175_ = 0;
struct lean_results_1 _res = {v_a_174_, v_tag_175_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___redArg___boxed(lean_object* v_x_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_){
_start:
{
lean_object* v_res_182_; 
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___redArg(v_x_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_);
v_res_182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_182_, 0, _res.v0);
}
lean_dec(v___y_180_);
lean_dec_ref(v___y_179_);
lean_dec(v___y_178_);
lean_dec_ref(v___y_177_);
return v_res_182_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___redArg(lean_object* v_constName_183_, uint8_t v_checkMeta_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_){
_start:
{
lean_object* v___x_190_; lean_object* v_env_191_; uint8_t v___x_192_; 
v___x_190_ = lean_st_ref_get(v___y_188_);
v_env_191_ = lean_ctor_get(v___x_190_, 0);
lean_inc_ref(v_env_191_);
lean_dec(v___x_190_);
v___x_192_ = lean_has_compile_error(v_env_191_, v_constName_183_);
lean_dec_ref(v_env_191_);
if (v___x_192_ == 0)
{
lean_object* v___x_193_; lean_object* v_env_194_; lean_object* v___x_195_; lean_object* v___x_196_; 
v___x_193_ = lean_st_ref_get(v___y_188_);
v_env_194_ = lean_ctor_get(v___x_193_, 0);
lean_inc_ref(v_env_194_);
lean_dec(v___x_193_);
v___x_195_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_187_);
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_194_, v___x_195_, v_constName_183_, v_checkMeta_184_);
v___x_196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_196_, 0, _res.v0);
}
lean_dec(v_constName_183_);
lean_dec_ref(v___x_195_);
lean_dec_ref(v_env_194_);
return l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___redArg(v___x_196_, v___y_185_, v___y_186_, v___y_187_, v___y_188_);
}
else
{
lean_object* v___y_199_; uint8_t v___y_200_; 
lean_inc(v_constName_183_);
{
struct lean_results_1 _res = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg(v_constName_183_, v___y_185_, v___y_186_, v___y_187_, v___y_188_);
v___y_199_ = _res.v0;
v___y_200_ = _res.v1;
}
if (v___y_200_ == 0)
{
lean_object* v___x_201_; lean_object* v_env_202_; lean_object* v___x_203_; lean_object* v___x_204_; 
lean_dec(v___y_199_);
v___x_201_ = lean_st_ref_get(v___y_188_);
v_env_202_ = lean_ctor_get(v___x_201_, 0);
lean_inc_ref(v_env_202_);
lean_dec(v___x_201_);
v___x_203_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_187_);
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_202_, v___x_203_, v_constName_183_, v_checkMeta_184_);
v___x_204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_204_, 0, _res.v0);
}
lean_dec(v_constName_183_);
lean_dec_ref(v___x_203_);
lean_dec_ref(v_env_202_);
return l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___redArg(v___x_204_, v___y_185_, v___y_186_, v___y_187_, v___y_188_);
}
else
{
uint8_t v_tag_207_; 
lean_dec(v_constName_183_);
v_tag_207_ = 1;
struct lean_results_1 _res = {v___y_199_, v_tag_207_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___redArg___boxed(lean_object* v_constName_208_, lean_object* v_checkMeta_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_){
_start:
{
uint8_t v_checkMeta_boxed_215_; lean_object* v_res_216_; 
v_checkMeta_boxed_215_ = lean_unbox(v_checkMeta_209_);
{
struct lean_results_1 _res = l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___redArg(v_constName_208_, v_checkMeta_boxed_215_, v___y_210_, v___y_211_, v___y_212_, v___y_213_);
v_res_216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_216_, 0, _res.v0);
}
lean_dec(v___y_213_);
lean_dec_ref(v___y_212_);
lean_dec(v___y_211_);
lean_dec_ref(v___y_210_);
return v_res_216_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_217_; lean_object* v___x_218_; 
v___x_217_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0);
v___x_218_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_218_, 0, v___x_217_);
return v___x_218_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg(){
_start:
{
lean_object* v___x_220_; 
v___x_220_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0);
return v___x_220_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___boxed(lean_object* v___dummy_221_){
_start:
{
lean_object* v_res_222_; 
v_res_222_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg();
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8(lean_object* v_o_226_, lean_object* v_k_227_, uint8_t v_v_228_){
_start:
{
lean_object* v_map_229_; uint8_t v_hasTrace_230_; lean_object* v___x_232_; uint8_t v_isShared_233_; uint8_t v_isSharedCheck_244_; 
v_map_229_ = lean_ctor_get(v_o_226_, 0);
v_hasTrace_230_ = lean_ctor_get_uint8(v_o_226_, sizeof(void*)*1);
v_isSharedCheck_244_ = !lean_is_exclusive(v_o_226_);
if (v_isSharedCheck_244_ == 0)
{
v___x_232_ = v_o_226_;
v_isShared_233_ = v_isSharedCheck_244_;
goto v_resetjp_231_;
}
else
{
lean_inc(v_map_229_);
lean_dec(v_o_226_);
v___x_232_ = lean_box(0);
v_isShared_233_ = v_isSharedCheck_244_;
goto v_resetjp_231_;
}
v_resetjp_231_:
{
lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_234_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_234_, 0, v_v_228_);
lean_inc(v_k_227_);
v___x_235_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_227_, v___x_234_, v_map_229_);
if (v_hasTrace_230_ == 0)
{
lean_object* v___x_236_; uint8_t v___x_237_; lean_object* v___x_239_; 
v___x_236_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8___closed__1));
v___x_237_ = l_Lean_Name_isPrefixOf(v___x_236_, v_k_227_);
lean_dec(v_k_227_);
if (v_isShared_233_ == 0)
{
lean_ctor_set(v___x_232_, 0, v___x_235_);
v___x_239_ = v___x_232_;
goto v_reusejp_238_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v___x_235_);
v___x_239_ = v_reuseFailAlloc_240_;
goto v_reusejp_238_;
}
v_reusejp_238_:
{
lean_ctor_set_uint8(v___x_239_, sizeof(void*)*1, v___x_237_);
return v___x_239_;
}
}
else
{
lean_object* v___x_242_; 
lean_dec(v_k_227_);
if (v_isShared_233_ == 0)
{
lean_ctor_set(v___x_232_, 0, v___x_235_);
v___x_242_ = v___x_232_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v___x_235_);
lean_ctor_set_uint8(v_reuseFailAlloc_243_, sizeof(void*)*1, v_hasTrace_230_);
v___x_242_ = v_reuseFailAlloc_243_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
return v___x_242_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8___boxed(lean_object* v_o_245_, lean_object* v_k_246_, lean_object* v_v_247_){
_start:
{
uint8_t v_v_boxed_248_; lean_object* v_res_249_; 
v_v_boxed_248_ = lean_unbox(v_v_247_);
v_res_249_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8(v_o_245_, v_k_246_, v_v_boxed_248_);
return v_res_249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5(lean_object* v_opts_250_, lean_object* v_opt_251_, uint8_t v_val_252_){
_start:
{
lean_object* v_name_253_; lean_object* v___x_254_; 
v_name_253_ = lean_ctor_get(v_opt_251_, 0);
lean_inc(v_name_253_);
lean_dec_ref(v_opt_251_);
v___x_254_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8(v_opts_250_, v_name_253_, v_val_252_);
return v___x_254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5___boxed(lean_object* v_opts_255_, lean_object* v_opt_256_, lean_object* v_val_257_){
_start:
{
uint8_t v_val_boxed_258_; lean_object* v_res_259_; 
v_val_boxed_258_ = lean_unbox(v_val_257_);
v_res_259_ = l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5(v_opts_255_, v_opt_256_, v_val_boxed_258_);
return v_res_259_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_evalExprCore_spec__7(lean_object* v___x_260_, lean_object* v___x_261_, lean_object* v_as_262_, size_t v_i_263_, size_t v_stop_264_){
_start:
{
uint8_t v___x_269_; 
v___x_269_ = lean_usize_dec_eq(v_i_263_, v_stop_264_);
if (v___x_269_ == 0)
{
lean_object* v___x_270_; uint8_t v___x_271_; 
v___x_270_ = lean_array_uget_borrowed(v_as_262_, v_i_263_);
v___x_271_ = l_Lean_Environment_isImportedConst(v___x_260_, v___x_270_);
if (v___x_271_ == 0)
{
lean_object* v___x_272_; uint8_t v___x_273_; 
v___x_272_ = lean_unsigned_to_nat(0u);
v___x_273_ = lean_nat_dec_lt(v___x_272_, v___x_261_);
if (v___x_273_ == 0)
{
goto v___jp_265_;
}
else
{
return v___x_273_;
}
}
else
{
goto v___jp_265_;
}
}
else
{
uint8_t v___x_274_; 
v___x_274_ = 0;
return v___x_274_;
}
v___jp_265_:
{
size_t v___x_266_; size_t v___x_267_; 
v___x_266_ = ((size_t)1ULL);
v___x_267_ = lean_usize_add(v_i_263_, v___x_266_);
v_i_263_ = v___x_267_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_evalExprCore_spec__7___boxed(lean_object* v___x_275_, lean_object* v___x_276_, lean_object* v_as_277_, lean_object* v_i_278_, lean_object* v_stop_279_){
_start:
{
size_t v_i_boxed_280_; size_t v_stop_boxed_281_; uint8_t v_res_282_; lean_object* v_r_283_; 
v_i_boxed_280_ = lean_unbox_usize(v_i_278_);
lean_dec(v_i_278_);
v_stop_boxed_281_ = lean_unbox_usize(v_stop_279_);
lean_dec(v_stop_279_);
v_res_282_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_evalExprCore_spec__7(v___x_275_, v___x_276_, v_as_277_, v_i_boxed_280_, v_stop_boxed_281_);
lean_dec_ref(v_as_277_);
lean_dec(v___x_276_);
lean_dec_ref(v___x_275_);
v_r_283_ = lean_box(v_res_282_);
return v_r_283_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_284_; lean_object* v___x_285_; 
v___x_284_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0);
v___x_285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_285_, 0, v___x_284_);
return v___x_285_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_286_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0);
v___x_287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_287_, 0, v___x_286_);
lean_ctor_set(v___x_287_, 1, v___x_286_);
return v___x_287_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_288_; 
v___x_288_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg();
return v___x_288_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_289_; lean_object* v___x_290_; 
v___x_289_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0);
v___x_290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_290_, 0, v___x_289_);
lean_ctor_set(v___x_290_, 1, v___x_289_);
return v___x_290_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4(void){
_start:
{
lean_object* v___x_291_; lean_object* v___x_292_; 
v___x_291_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0);
v___x_292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_292_, 0, v___x_291_);
lean_ctor_set(v___x_292_, 1, v___x_291_);
return v___x_292_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__8(void){
_start:
{
lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; 
v___x_297_ = lean_box(0);
v___x_298_ = lean_unsigned_to_nat(16u);
v___x_299_ = lean_mk_array(v___x_298_, v___x_297_);
return v___x_299_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__9(void){
_start:
{
lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_300_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__8, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__8_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__8);
v___x_301_ = lean_unsigned_to_nat(0u);
v___x_302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_302_, 0, v___x_301_);
lean_ctor_set(v___x_302_, 1, v___x_300_);
return v___x_302_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__11(void){
_start:
{
lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; 
v___x_305_ = ((lean_object*)(l_Lean_Meta_evalExprCore___redArg___lam__0___closed__10));
v___x_306_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__9, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__9_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__9);
v___x_307_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_307_, 0, v___x_306_);
lean_ctor_set(v___x_307_, 1, v___x_306_);
lean_ctor_set(v___x_307_, 2, v___x_305_);
return v___x_307_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__13(void){
_start:
{
lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_309_ = ((lean_object*)(l_Lean_Meta_evalExprCore___redArg___lam__0___closed__12));
v___x_310_ = l_Lean_stringToMessageData(v___x_309_);
return v___x_310_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14(void){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_311_ = lean_unsigned_to_nat(0u);
v___x_312_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0);
v___x_313_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_313_, 0, v___x_312_);
lean_ctor_set(v___x_313_, 1, v___x_312_);
lean_ctor_set(v___x_313_, 2, v___x_311_);
return v___x_313_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__15(void){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_314_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0);
v___x_315_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4);
v___x_316_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14);
v___x_317_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3);
v___x_318_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0);
v___x_319_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2);
v___x_320_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_320_, 0, v___x_319_);
lean_ctor_set(v___x_320_, 1, v___x_318_);
lean_ctor_set(v___x_320_, 2, v___x_317_);
lean_ctor_set(v___x_320_, 3, v___x_318_);
lean_ctor_set(v___x_320_, 4, v___x_318_);
lean_ctor_set(v___x_320_, 5, v___x_318_);
lean_ctor_set(v___x_320_, 6, v___x_316_);
lean_ctor_set(v___x_320_, 7, v___x_315_);
lean_ctor_set(v___x_320_, 8, v___x_314_);
return v___x_320_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExprCore___redArg___lam__0(uint8_t v_checkMeta_321_, lean_object* v_checkType_322_, uint8_t v_safety_323_, lean_object* v_value_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_){
_start:
{
lean_object* v___y_331_; lean_object* v___y_332_; lean_object* v___y_333_; lean_object* v___y_334_; uint8_t v___y_335_; lean_object* v___y_336_; uint16_t v___y_337_; lean_object* v___y_338_; uint8_t v___y_339_; lean_object* v___y_340_; lean_object* v___y_341_; lean_object* v___y_381_; uint8_t v___y_382_; lean_object* v___y_383_; uint8_t v___y_384_; lean_object* v___y_385_; lean_object* v___y_386_; uint16_t v___y_387_; uint8_t v___y_388_; lean_object* v___y_389_; lean_object* v___y_390_; lean_object* v___y_391_; lean_object* v___y_392_; lean_object* v___y_393_; lean_object* v___y_415_; lean_object* v___y_416_; uint8_t v___y_417_; lean_object* v___y_418_; lean_object* v___y_419_; uint16_t v___y_420_; uint8_t v___y_421_; lean_object* v___y_422_; lean_object* v___y_423_; lean_object* v___y_424_; uint8_t v___y_425_; lean_object* v___y_426_; lean_object* v___y_427_; uint8_t v___y_428_; lean_object* v___y_430_; lean_object* v___y_431_; lean_object* v___y_432_; uint8_t v___y_433_; lean_object* v___y_434_; lean_object* v___y_435_; lean_object* v___y_436_; lean_object* v___y_437_; lean_object* v___y_438_; uint8_t v___y_439_; lean_object* v___y_440_; lean_object* v___y_450_; lean_object* v___y_451_; uint16_t v___y_452_; lean_object* v___y_453_; lean_object* v___y_454_; uint8_t v___y_455_; lean_object* v___y_456_; lean_object* v___y_457_; lean_object* v___y_458_; uint8_t v___y_459_; lean_object* v___y_460_; lean_object* v___y_461_; lean_object* v___y_499_; uint16_t v___y_500_; lean_object* v___y_501_; lean_object* v___y_502_; uint8_t v___y_503_; lean_object* v___y_504_; uint8_t v___y_505_; lean_object* v___y_506_; uint8_t v___y_507_; lean_object* v___y_508_; lean_object* v___y_509_; lean_object* v___y_510_; lean_object* v___y_511_; lean_object* v___y_533_; uint16_t v___y_534_; lean_object* v___y_535_; lean_object* v___y_536_; uint8_t v___y_537_; uint8_t v___y_538_; lean_object* v___y_539_; uint8_t v___y_540_; lean_object* v___y_541_; lean_object* v___y_542_; lean_object* v___y_543_; lean_object* v___y_544_; lean_object* v___y_545_; uint8_t v___y_546_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v___y_550_; lean_object* v___y_551_; lean_object* v___y_552_; uint8_t v___y_553_; lean_object* v___y_554_; lean_object* v___y_555_; lean_object* v___y_556_; uint8_t v___y_557_; lean_object* v___y_558_; lean_object* v___y_568_; lean_object* v___y_569_; lean_object* v___y_570_; lean_object* v___y_571_; lean_object* v___y_572_; uint8_t v___y_573_; lean_object* v___y_574_; uint16_t v___y_575_; uint8_t v___y_576_; lean_object* v___y_577_; lean_object* v___y_578_; lean_object* v___y_617_; lean_object* v___y_618_; lean_object* v___y_619_; uint8_t v___y_620_; lean_object* v___y_621_; lean_object* v___y_622_; uint8_t v___y_623_; lean_object* v___y_624_; lean_object* v___y_625_; uint8_t v___y_626_; lean_object* v___y_627_; uint16_t v___y_628_; lean_object* v___y_650_; lean_object* v___y_651_; lean_object* v___y_652_; uint8_t v___y_653_; lean_object* v___y_654_; lean_object* v___y_655_; uint8_t v___y_656_; lean_object* v___y_657_; lean_object* v___y_658_; lean_object* v___y_659_; uint16_t v___y_660_; uint8_t v___y_661_; uint8_t v___y_662_; lean_object* v___y_664_; lean_object* v___y_665_; lean_object* v___y_666_; lean_object* v___y_667_; uint8_t v___y_668_; lean_object* v___y_669_; lean_object* v___y_670_; lean_object* v___y_671_; uint8_t v___y_672_; lean_object* v___y_673_; lean_object* v___y_683_; lean_object* v___y_684_; lean_object* v___y_685_; lean_object* v___y_686_; lean_object* v___y_687_; lean_object* v___y_688_; lean_object* v___y_689_; lean_object* v___y_690_; lean_object* v___y_691_; lean_object* v_nextMacroScope_793_; lean_object* v_ngen_794_; lean_object* v_auxDeclNGen_795_; lean_object* v_traceState_796_; lean_object* v_recordedDeps_797_; lean_object* v_messages_798_; lean_object* v_infoState_799_; lean_object* v_snapshotTasks_800_; lean_object* v___y_801_; lean_object* v___x_820_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; uint8_t v___x_837_; 
v___x_820_ = lean_st_ref_get(v___y_328_);
lean_inc_ref(v_value_324_);
v___x_834_ = l_Lean_Expr_getUsedConstants(v_value_324_);
v___x_835_ = lean_unsigned_to_nat(0u);
v___x_836_ = lean_array_get_size(v___x_834_);
v___x_837_ = lean_nat_dec_lt(v___x_835_, v___x_836_);
if (v___x_837_ == 0)
{
lean_dec_ref(v___x_834_);
lean_dec(v___x_820_);
goto v___jp_821_;
}
else
{
if (v___x_837_ == 0)
{
lean_dec_ref(v___x_834_);
lean_dec(v___x_820_);
goto v___jp_821_;
}
else
{
lean_object* v_env_838_; size_t v___x_839_; size_t v___x_840_; uint8_t v___x_841_; 
v_env_838_ = lean_ctor_get(v___x_820_, 0);
lean_inc_ref(v_env_838_);
lean_dec(v___x_820_);
v___x_839_ = ((size_t)0ULL);
v___x_840_ = lean_usize_of_nat(v___x_836_);
v___x_841_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_evalExprCore_spec__7(v_env_838_, v___x_836_, v___x_834_, v___x_839_, v___x_840_);
lean_dec_ref(v___x_834_);
lean_dec_ref(v_env_838_);
if (v___x_841_ == 0)
{
goto v___jp_821_;
}
else
{
goto v___jp_769_;
}
}
}
v___jp_330_:
{
lean_object* v_toCold_342_; lean_object* v_currRecDepth_343_; lean_object* v_ref_344_; uint8_t v_suppressElabErrors_345_; uint8_t v_checkDeprecated_346_; uint8_t v_isRecordingDeps_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_379_; 
v_toCold_342_ = lean_ctor_get(v___y_340_, 0);
v_currRecDepth_343_ = lean_ctor_get(v___y_340_, 1);
v_ref_344_ = lean_ctor_get(v___y_340_, 2);
v_suppressElabErrors_345_ = lean_ctor_get_uint8(v___y_340_, sizeof(void*)*3 + 2);
v_checkDeprecated_346_ = lean_ctor_get_uint8(v___y_340_, sizeof(void*)*3 + 3);
v_isRecordingDeps_347_ = lean_ctor_get_uint8(v___y_340_, sizeof(void*)*3 + 4);
v_isSharedCheck_379_ = !lean_is_exclusive(v___y_340_);
if (v_isSharedCheck_379_ == 0)
{
v___x_349_ = v___y_340_;
v_isShared_350_ = v_isSharedCheck_379_;
goto v_resetjp_348_;
}
else
{
lean_inc(v_ref_344_);
lean_inc(v_currRecDepth_343_);
lean_inc(v_toCold_342_);
lean_dec(v___y_340_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_379_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
lean_object* v_fileName_351_; lean_object* v_fileMap_352_; lean_object* v_currNamespace_353_; lean_object* v_openDecls_354_; lean_object* v_initHeartbeats_355_; lean_object* v_maxHeartbeats_356_; lean_object* v_quotContext_357_; lean_object* v_currMacroScope_358_; lean_object* v_cancelTk_x3f_359_; lean_object* v_inheritedTraceOptions_360_; lean_object* v___x_362_; uint8_t v_isShared_363_; uint8_t v_isSharedCheck_376_; 
v_fileName_351_ = lean_ctor_get(v_toCold_342_, 0);
v_fileMap_352_ = lean_ctor_get(v_toCold_342_, 1);
v_currNamespace_353_ = lean_ctor_get(v_toCold_342_, 4);
v_openDecls_354_ = lean_ctor_get(v_toCold_342_, 5);
v_initHeartbeats_355_ = lean_ctor_get(v_toCold_342_, 6);
v_maxHeartbeats_356_ = lean_ctor_get(v_toCold_342_, 7);
v_quotContext_357_ = lean_ctor_get(v_toCold_342_, 8);
v_currMacroScope_358_ = lean_ctor_get(v_toCold_342_, 9);
v_cancelTk_x3f_359_ = lean_ctor_get(v_toCold_342_, 10);
v_inheritedTraceOptions_360_ = lean_ctor_get(v_toCold_342_, 11);
v_isSharedCheck_376_ = !lean_is_exclusive(v_toCold_342_);
if (v_isSharedCheck_376_ == 0)
{
lean_object* v_unused_377_; lean_object* v_unused_378_; 
v_unused_377_ = lean_ctor_get(v_toCold_342_, 3);
lean_dec(v_unused_377_);
v_unused_378_ = lean_ctor_get(v_toCold_342_, 2);
lean_dec(v_unused_378_);
v___x_362_ = v_toCold_342_;
v_isShared_363_ = v_isSharedCheck_376_;
goto v_resetjp_361_;
}
else
{
lean_inc(v_inheritedTraceOptions_360_);
lean_inc(v_cancelTk_x3f_359_);
lean_inc(v_currMacroScope_358_);
lean_inc(v_quotContext_357_);
lean_inc(v_maxHeartbeats_356_);
lean_inc(v_initHeartbeats_355_);
lean_inc(v_openDecls_354_);
lean_inc(v_currNamespace_353_);
lean_inc(v_fileMap_352_);
lean_inc(v_fileName_351_);
lean_dec(v_toCold_342_);
v___x_362_ = lean_box(0);
v_isShared_363_ = v_isSharedCheck_376_;
goto v_resetjp_361_;
}
v_resetjp_361_:
{
lean_object* v___x_364_; lean_object* v___x_366_; 
v___x_364_ = l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__3(v___y_332_, v___y_338_);
if (v_isShared_363_ == 0)
{
lean_ctor_set(v___x_362_, 3, v___x_364_);
lean_ctor_set(v___x_362_, 2, v___y_332_);
v___x_366_ = v___x_362_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v_fileName_351_);
lean_ctor_set(v_reuseFailAlloc_375_, 1, v_fileMap_352_);
lean_ctor_set(v_reuseFailAlloc_375_, 2, v___y_332_);
lean_ctor_set(v_reuseFailAlloc_375_, 3, v___x_364_);
lean_ctor_set(v_reuseFailAlloc_375_, 4, v_currNamespace_353_);
lean_ctor_set(v_reuseFailAlloc_375_, 5, v_openDecls_354_);
lean_ctor_set(v_reuseFailAlloc_375_, 6, v_initHeartbeats_355_);
lean_ctor_set(v_reuseFailAlloc_375_, 7, v_maxHeartbeats_356_);
lean_ctor_set(v_reuseFailAlloc_375_, 8, v_quotContext_357_);
lean_ctor_set(v_reuseFailAlloc_375_, 9, v_currMacroScope_358_);
lean_ctor_set(v_reuseFailAlloc_375_, 10, v_cancelTk_x3f_359_);
lean_ctor_set(v_reuseFailAlloc_375_, 11, v_inheritedTraceOptions_360_);
v___x_366_ = v_reuseFailAlloc_375_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
lean_object* v___x_368_; 
if (v_isShared_350_ == 0)
{
lean_ctor_set(v___x_349_, 0, v___x_366_);
v___x_368_ = v___x_349_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v___x_366_);
lean_ctor_set(v_reuseFailAlloc_374_, 1, v_currRecDepth_343_);
lean_ctor_set(v_reuseFailAlloc_374_, 2, v_ref_344_);
lean_ctor_set_uint8(v_reuseFailAlloc_374_, sizeof(void*)*3 + 2, v_suppressElabErrors_345_);
lean_ctor_set_uint8(v_reuseFailAlloc_374_, sizeof(void*)*3 + 3, v_checkDeprecated_346_);
lean_ctor_set_uint8(v_reuseFailAlloc_374_, sizeof(void*)*3 + 4, v_isRecordingDeps_347_);
v___x_368_ = v_reuseFailAlloc_374_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
lean_object* v___y_369_; uint8_t v___y_370_; 
lean_ctor_set_uint16(v___x_368_, sizeof(void*)*3, v___y_337_);
{
struct lean_results_1 _res = l_Lean_addAndCompile(v___y_333_, v___y_335_, v___y_339_, v___x_368_, v___y_341_);
v___y_369_ = _res.v0;
v___y_370_ = _res.v1;
}
if (v___y_370_ == 0)
{
lean_object* v___y_371_; uint8_t v___y_372_; 
lean_dec(v___y_369_);
{
struct lean_results_1 _res = l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___redArg(v___y_334_, v_checkMeta_321_, v___y_331_, v___y_336_, v___x_368_, v___y_341_);
v___y_371_ = _res.v0;
v___y_372_ = _res.v1;
}
lean_dec(v___y_341_);
lean_dec_ref(v___x_368_);
lean_dec(v___y_336_);
lean_dec_ref(v___y_331_);
struct lean_results_1 _res = {v___y_371_, v___y_372_};
return _res;
}
else
{
uint8_t v_tag_373_; 
lean_dec_ref(v___x_368_);
lean_dec(v___y_341_);
lean_dec(v___y_336_);
lean_dec(v___y_334_);
lean_dec_ref(v___y_331_);
v_tag_373_ = 1;
struct lean_results_1 _res = {v___y_369_, v_tag_373_};
return _res;
}
}
}
}
}
}
v___jp_380_:
{
lean_object* v___x_394_; lean_object* v_env_395_; lean_object* v_nextMacroScope_396_; lean_object* v_ngen_397_; lean_object* v_auxDeclNGen_398_; lean_object* v_traceState_399_; lean_object* v_recordedDeps_400_; lean_object* v_messages_401_; lean_object* v_infoState_402_; lean_object* v_snapshotTasks_403_; lean_object* v___x_405_; uint8_t v_isShared_406_; uint8_t v_isSharedCheck_412_; 
v___x_394_ = lean_st_ref_take(v___y_392_);
v_env_395_ = lean_ctor_get(v___x_394_, 0);
v_nextMacroScope_396_ = lean_ctor_get(v___x_394_, 1);
v_ngen_397_ = lean_ctor_get(v___x_394_, 2);
v_auxDeclNGen_398_ = lean_ctor_get(v___x_394_, 3);
v_traceState_399_ = lean_ctor_get(v___x_394_, 4);
v_recordedDeps_400_ = lean_ctor_get(v___x_394_, 6);
v_messages_401_ = lean_ctor_get(v___x_394_, 7);
v_infoState_402_ = lean_ctor_get(v___x_394_, 8);
v_snapshotTasks_403_ = lean_ctor_get(v___x_394_, 9);
v_isSharedCheck_412_ = !lean_is_exclusive(v___x_394_);
if (v_isSharedCheck_412_ == 0)
{
lean_object* v_unused_413_; 
v_unused_413_ = lean_ctor_get(v___x_394_, 5);
lean_dec(v_unused_413_);
v___x_405_ = v___x_394_;
v_isShared_406_ = v_isSharedCheck_412_;
goto v_resetjp_404_;
}
else
{
lean_inc(v_snapshotTasks_403_);
lean_inc(v_infoState_402_);
lean_inc(v_messages_401_);
lean_inc(v_recordedDeps_400_);
lean_inc(v_traceState_399_);
lean_inc(v_auxDeclNGen_398_);
lean_inc(v_ngen_397_);
lean_inc(v_nextMacroScope_396_);
lean_inc(v_env_395_);
lean_dec(v___x_394_);
v___x_405_ = lean_box(0);
v_isShared_406_ = v_isSharedCheck_412_;
goto v_resetjp_404_;
}
v_resetjp_404_:
{
lean_object* v___x_407_; lean_object* v___x_409_; 
v___x_407_ = l_Lean_Kernel_enableDiag(v_env_395_, v___y_382_);
lean_inc_ref(v___y_391_);
if (v_isShared_406_ == 0)
{
lean_ctor_set(v___x_405_, 5, v___y_391_);
lean_ctor_set(v___x_405_, 0, v___x_407_);
v___x_409_ = v___x_405_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v___x_407_);
lean_ctor_set(v_reuseFailAlloc_411_, 1, v_nextMacroScope_396_);
lean_ctor_set(v_reuseFailAlloc_411_, 2, v_ngen_397_);
lean_ctor_set(v_reuseFailAlloc_411_, 3, v_auxDeclNGen_398_);
lean_ctor_set(v_reuseFailAlloc_411_, 4, v_traceState_399_);
lean_ctor_set(v_reuseFailAlloc_411_, 5, v___y_391_);
lean_ctor_set(v_reuseFailAlloc_411_, 6, v_recordedDeps_400_);
lean_ctor_set(v_reuseFailAlloc_411_, 7, v_messages_401_);
lean_ctor_set(v_reuseFailAlloc_411_, 8, v_infoState_402_);
lean_ctor_set(v_reuseFailAlloc_411_, 9, v_snapshotTasks_403_);
v___x_409_ = v_reuseFailAlloc_411_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
lean_object* v___x_410_; 
v___x_410_ = lean_st_ref_put(v___y_392_, v___x_409_);
v___y_331_ = v___y_389_;
v___y_332_ = v___y_390_;
v___y_333_ = v___y_381_;
v___y_334_ = v___y_383_;
v___y_335_ = v___y_384_;
v___y_336_ = v___y_386_;
v___y_337_ = v___y_387_;
v___y_338_ = v___y_393_;
v___y_339_ = v___y_388_;
v___y_340_ = v___y_385_;
v___y_341_ = v___y_392_;
goto v___jp_330_;
}
}
}
v___jp_414_:
{
if (v___y_428_ == 0)
{
if (v___y_425_ == 0)
{
v___y_331_ = v___y_422_;
v___y_332_ = v___y_423_;
v___y_333_ = v___y_415_;
v___y_334_ = v___y_416_;
v___y_335_ = v___y_417_;
v___y_336_ = v___y_419_;
v___y_337_ = v___y_420_;
v___y_338_ = v___y_427_;
v___y_339_ = v___y_421_;
v___y_340_ = v___y_418_;
v___y_341_ = v___y_426_;
goto v___jp_330_;
}
else
{
v___y_381_ = v___y_415_;
v___y_382_ = v___y_428_;
v___y_383_ = v___y_416_;
v___y_384_ = v___y_417_;
v___y_385_ = v___y_418_;
v___y_386_ = v___y_419_;
v___y_387_ = v___y_420_;
v___y_388_ = v___y_421_;
v___y_389_ = v___y_422_;
v___y_390_ = v___y_423_;
v___y_391_ = v___y_424_;
v___y_392_ = v___y_426_;
v___y_393_ = v___y_427_;
goto v___jp_380_;
}
}
else
{
if (v___y_425_ == 0)
{
v___y_381_ = v___y_415_;
v___y_382_ = v___y_428_;
v___y_383_ = v___y_416_;
v___y_384_ = v___y_417_;
v___y_385_ = v___y_418_;
v___y_386_ = v___y_419_;
v___y_387_ = v___y_420_;
v___y_388_ = v___y_421_;
v___y_389_ = v___y_422_;
v___y_390_ = v___y_423_;
v___y_391_ = v___y_424_;
v___y_392_ = v___y_426_;
v___y_393_ = v___y_427_;
goto v___jp_380_;
}
else
{
v___y_331_ = v___y_422_;
v___y_332_ = v___y_423_;
v___y_333_ = v___y_415_;
v___y_334_ = v___y_416_;
v___y_335_ = v___y_417_;
v___y_336_ = v___y_419_;
v___y_337_ = v___y_420_;
v___y_338_ = v___y_427_;
v___y_339_ = v___y_421_;
v___y_340_ = v___y_418_;
v___y_341_ = v___y_426_;
goto v___jp_330_;
}
}
}
v___jp_429_:
{
uint16_t v___x_441_; lean_object* v___x_442_; lean_object* v_env_443_; uint8_t v___x_444_; uint16_t v___x_445_; uint16_t v___x_446_; uint16_t v___x_447_; uint8_t v___x_448_; 
v___x_441_ = l_Lean_OptionFlags_ofOptions(v___y_440_);
v___x_442_ = lean_st_ref_get(v___y_436_);
v_env_443_ = lean_ctor_get(v___x_442_, 0);
lean_inc_ref(v_env_443_);
lean_dec(v___x_442_);
v___x_444_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_443_);
lean_dec_ref(v_env_443_);
v___x_445_ = 512;
v___x_446_ = lean_uint16_land(v___x_441_, v___x_445_);
v___x_447_ = 0;
v___x_448_ = lean_uint16_dec_eq(v___x_446_, v___x_447_);
if (v___x_448_ == 0)
{
v___y_415_ = v___y_431_;
v___y_416_ = v___y_434_;
v___y_417_ = v___y_433_;
v___y_418_ = v___y_435_;
v___y_419_ = v___y_437_;
v___y_420_ = v___x_441_;
v___y_421_ = v___y_439_;
v___y_422_ = v___y_430_;
v___y_423_ = v___y_440_;
v___y_424_ = v___y_432_;
v___y_425_ = v___x_444_;
v___y_426_ = v___y_436_;
v___y_427_ = v___y_438_;
v___y_428_ = v___y_433_;
goto v___jp_414_;
}
else
{
v___y_415_ = v___y_431_;
v___y_416_ = v___y_434_;
v___y_417_ = v___y_433_;
v___y_418_ = v___y_435_;
v___y_419_ = v___y_437_;
v___y_420_ = v___x_441_;
v___y_421_ = v___y_439_;
v___y_422_ = v___y_430_;
v___y_423_ = v___y_440_;
v___y_424_ = v___y_432_;
v___y_425_ = v___x_444_;
v___y_426_ = v___y_436_;
v___y_427_ = v___y_438_;
v___y_428_ = v___y_439_;
goto v___jp_414_;
}
}
v___jp_449_:
{
lean_object* v_toCold_462_; lean_object* v_currRecDepth_463_; lean_object* v_ref_464_; uint8_t v_suppressElabErrors_465_; uint8_t v_checkDeprecated_466_; uint8_t v_isRecordingDeps_467_; lean_object* v___x_469_; uint8_t v_isShared_470_; uint8_t v_isSharedCheck_497_; 
v_toCold_462_ = lean_ctor_get(v___y_460_, 0);
v_currRecDepth_463_ = lean_ctor_get(v___y_460_, 1);
v_ref_464_ = lean_ctor_get(v___y_460_, 2);
v_suppressElabErrors_465_ = lean_ctor_get_uint8(v___y_460_, sizeof(void*)*3 + 2);
v_checkDeprecated_466_ = lean_ctor_get_uint8(v___y_460_, sizeof(void*)*3 + 3);
v_isRecordingDeps_467_ = lean_ctor_get_uint8(v___y_460_, sizeof(void*)*3 + 4);
v_isSharedCheck_497_ = !lean_is_exclusive(v___y_460_);
if (v_isSharedCheck_497_ == 0)
{
v___x_469_ = v___y_460_;
v_isShared_470_ = v_isSharedCheck_497_;
goto v_resetjp_468_;
}
else
{
lean_inc(v_ref_464_);
lean_inc(v_currRecDepth_463_);
lean_inc(v_toCold_462_);
lean_dec(v___y_460_);
v___x_469_ = lean_box(0);
v_isShared_470_ = v_isSharedCheck_497_;
goto v_resetjp_468_;
}
v_resetjp_468_:
{
lean_object* v_fileName_471_; lean_object* v_fileMap_472_; lean_object* v_currNamespace_473_; lean_object* v_openDecls_474_; lean_object* v_initHeartbeats_475_; lean_object* v_maxHeartbeats_476_; lean_object* v_quotContext_477_; lean_object* v_currMacroScope_478_; lean_object* v_cancelTk_x3f_479_; lean_object* v_inheritedTraceOptions_480_; lean_object* v___x_482_; uint8_t v_isShared_483_; uint8_t v_isSharedCheck_494_; 
v_fileName_471_ = lean_ctor_get(v_toCold_462_, 0);
v_fileMap_472_ = lean_ctor_get(v_toCold_462_, 1);
v_currNamespace_473_ = lean_ctor_get(v_toCold_462_, 4);
v_openDecls_474_ = lean_ctor_get(v_toCold_462_, 5);
v_initHeartbeats_475_ = lean_ctor_get(v_toCold_462_, 6);
v_maxHeartbeats_476_ = lean_ctor_get(v_toCold_462_, 7);
v_quotContext_477_ = lean_ctor_get(v_toCold_462_, 8);
v_currMacroScope_478_ = lean_ctor_get(v_toCold_462_, 9);
v_cancelTk_x3f_479_ = lean_ctor_get(v_toCold_462_, 10);
v_inheritedTraceOptions_480_ = lean_ctor_get(v_toCold_462_, 11);
v_isSharedCheck_494_ = !lean_is_exclusive(v_toCold_462_);
if (v_isSharedCheck_494_ == 0)
{
lean_object* v_unused_495_; lean_object* v_unused_496_; 
v_unused_495_ = lean_ctor_get(v_toCold_462_, 3);
lean_dec(v_unused_495_);
v_unused_496_ = lean_ctor_get(v_toCold_462_, 2);
lean_dec(v_unused_496_);
v___x_482_ = v_toCold_462_;
v_isShared_483_ = v_isSharedCheck_494_;
goto v_resetjp_481_;
}
else
{
lean_inc(v_inheritedTraceOptions_480_);
lean_inc(v_cancelTk_x3f_479_);
lean_inc(v_currMacroScope_478_);
lean_inc(v_quotContext_477_);
lean_inc(v_maxHeartbeats_476_);
lean_inc(v_initHeartbeats_475_);
lean_inc(v_openDecls_474_);
lean_inc(v_currNamespace_473_);
lean_inc(v_fileMap_472_);
lean_inc(v_fileName_471_);
lean_dec(v_toCold_462_);
v___x_482_ = lean_box(0);
v_isShared_483_ = v_isSharedCheck_494_;
goto v_resetjp_481_;
}
v_resetjp_481_:
{
lean_object* v___x_484_; lean_object* v___x_486_; 
v___x_484_ = l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__3(v___y_458_, v___y_457_);
lean_inc_ref(v___y_458_);
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 3, v___x_484_);
lean_ctor_set(v___x_482_, 2, v___y_458_);
v___x_486_ = v___x_482_;
goto v_reusejp_485_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v_fileName_471_);
lean_ctor_set(v_reuseFailAlloc_493_, 1, v_fileMap_472_);
lean_ctor_set(v_reuseFailAlloc_493_, 2, v___y_458_);
lean_ctor_set(v_reuseFailAlloc_493_, 3, v___x_484_);
lean_ctor_set(v_reuseFailAlloc_493_, 4, v_currNamespace_473_);
lean_ctor_set(v_reuseFailAlloc_493_, 5, v_openDecls_474_);
lean_ctor_set(v_reuseFailAlloc_493_, 6, v_initHeartbeats_475_);
lean_ctor_set(v_reuseFailAlloc_493_, 7, v_maxHeartbeats_476_);
lean_ctor_set(v_reuseFailAlloc_493_, 8, v_quotContext_477_);
lean_ctor_set(v_reuseFailAlloc_493_, 9, v_currMacroScope_478_);
lean_ctor_set(v_reuseFailAlloc_493_, 10, v_cancelTk_x3f_479_);
lean_ctor_set(v_reuseFailAlloc_493_, 11, v_inheritedTraceOptions_480_);
v___x_486_ = v_reuseFailAlloc_493_;
goto v_reusejp_485_;
}
v_reusejp_485_:
{
lean_object* v___x_488_; 
if (v_isShared_470_ == 0)
{
lean_ctor_set(v___x_469_, 0, v___x_486_);
v___x_488_ = v___x_469_;
goto v_reusejp_487_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v___x_486_);
lean_ctor_set(v_reuseFailAlloc_492_, 1, v_currRecDepth_463_);
lean_ctor_set(v_reuseFailAlloc_492_, 2, v_ref_464_);
lean_ctor_set_uint8(v_reuseFailAlloc_492_, sizeof(void*)*3 + 2, v_suppressElabErrors_465_);
lean_ctor_set_uint8(v_reuseFailAlloc_492_, sizeof(void*)*3 + 3, v_checkDeprecated_466_);
lean_ctor_set_uint8(v_reuseFailAlloc_492_, sizeof(void*)*3 + 4, v_isRecordingDeps_467_);
v___x_488_ = v_reuseFailAlloc_492_;
goto v_reusejp_487_;
}
v_reusejp_487_:
{
lean_ctor_set_uint16(v___x_488_, sizeof(void*)*3, v___y_452_);
if (v_isRecordingDeps_467_ == 0)
{
lean_object* v___x_489_; lean_object* v___x_490_; 
v___x_489_ = l_Lean_Compiler_compiler_relaxedMetaCheck;
v___x_490_ = l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5(v___y_458_, v___x_489_, v___y_455_);
v___y_430_ = v___y_450_;
v___y_431_ = v___y_451_;
v___y_432_ = v___y_453_;
v___y_433_ = v___y_455_;
v___y_434_ = v___y_454_;
v___y_435_ = v___x_488_;
v___y_436_ = v___y_461_;
v___y_437_ = v___y_456_;
v___y_438_ = v___y_457_;
v___y_439_ = v___y_459_;
v___y_440_ = v___x_490_;
goto v___jp_429_;
}
else
{
lean_object* v___x_491_; 
v___x_491_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v___y_458_);
v___y_430_ = v___y_450_;
v___y_431_ = v___y_451_;
v___y_432_ = v___y_453_;
v___y_433_ = v___y_455_;
v___y_434_ = v___y_454_;
v___y_435_ = v___x_488_;
v___y_436_ = v___y_461_;
v___y_437_ = v___y_456_;
v___y_438_ = v___y_457_;
v___y_439_ = v___y_459_;
v___y_440_ = v___x_491_;
goto v___jp_429_;
}
}
}
}
}
}
v___jp_498_:
{
lean_object* v___x_512_; lean_object* v_env_513_; lean_object* v_nextMacroScope_514_; lean_object* v_ngen_515_; lean_object* v_auxDeclNGen_516_; lean_object* v_traceState_517_; lean_object* v_recordedDeps_518_; lean_object* v_messages_519_; lean_object* v_infoState_520_; lean_object* v_snapshotTasks_521_; lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_530_; 
v___x_512_ = lean_st_ref_take(v___y_508_);
v_env_513_ = lean_ctor_get(v___x_512_, 0);
v_nextMacroScope_514_ = lean_ctor_get(v___x_512_, 1);
v_ngen_515_ = lean_ctor_get(v___x_512_, 2);
v_auxDeclNGen_516_ = lean_ctor_get(v___x_512_, 3);
v_traceState_517_ = lean_ctor_get(v___x_512_, 4);
v_recordedDeps_518_ = lean_ctor_get(v___x_512_, 6);
v_messages_519_ = lean_ctor_get(v___x_512_, 7);
v_infoState_520_ = lean_ctor_get(v___x_512_, 8);
v_snapshotTasks_521_ = lean_ctor_get(v___x_512_, 9);
v_isSharedCheck_530_ = !lean_is_exclusive(v___x_512_);
if (v_isSharedCheck_530_ == 0)
{
lean_object* v_unused_531_; 
v_unused_531_ = lean_ctor_get(v___x_512_, 5);
lean_dec(v_unused_531_);
v___x_523_ = v___x_512_;
v_isShared_524_ = v_isSharedCheck_530_;
goto v_resetjp_522_;
}
else
{
lean_inc(v_snapshotTasks_521_);
lean_inc(v_infoState_520_);
lean_inc(v_messages_519_);
lean_inc(v_recordedDeps_518_);
lean_inc(v_traceState_517_);
lean_inc(v_auxDeclNGen_516_);
lean_inc(v_ngen_515_);
lean_inc(v_nextMacroScope_514_);
lean_inc(v_env_513_);
lean_dec(v___x_512_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_530_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
lean_object* v___x_525_; lean_object* v___x_527_; 
v___x_525_ = l_Lean_Kernel_enableDiag(v_env_513_, v___y_507_);
lean_inc_ref(v___y_509_);
if (v_isShared_524_ == 0)
{
lean_ctor_set(v___x_523_, 5, v___y_509_);
lean_ctor_set(v___x_523_, 0, v___x_525_);
v___x_527_ = v___x_523_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v___x_525_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v_nextMacroScope_514_);
lean_ctor_set(v_reuseFailAlloc_529_, 2, v_ngen_515_);
lean_ctor_set(v_reuseFailAlloc_529_, 3, v_auxDeclNGen_516_);
lean_ctor_set(v_reuseFailAlloc_529_, 4, v_traceState_517_);
lean_ctor_set(v_reuseFailAlloc_529_, 5, v___y_509_);
lean_ctor_set(v_reuseFailAlloc_529_, 6, v_recordedDeps_518_);
lean_ctor_set(v_reuseFailAlloc_529_, 7, v_messages_519_);
lean_ctor_set(v_reuseFailAlloc_529_, 8, v_infoState_520_);
lean_ctor_set(v_reuseFailAlloc_529_, 9, v_snapshotTasks_521_);
v___x_527_ = v_reuseFailAlloc_529_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
lean_object* v___x_528_; 
v___x_528_ = lean_st_ref_put(v___y_508_, v___x_527_);
v___y_450_ = v___y_506_;
v___y_451_ = v___y_499_;
v___y_452_ = v___y_500_;
v___y_453_ = v___y_509_;
v___y_454_ = v___y_502_;
v___y_455_ = v___y_503_;
v___y_456_ = v___y_504_;
v___y_457_ = v___y_510_;
v___y_458_ = v___y_511_;
v___y_459_ = v___y_505_;
v___y_460_ = v___y_501_;
v___y_461_ = v___y_508_;
goto v___jp_449_;
}
}
}
v___jp_532_:
{
if (v___y_546_ == 0)
{
if (v___y_538_ == 0)
{
v___y_450_ = v___y_541_;
v___y_451_ = v___y_533_;
v___y_452_ = v___y_534_;
v___y_453_ = v___y_543_;
v___y_454_ = v___y_536_;
v___y_455_ = v___y_537_;
v___y_456_ = v___y_539_;
v___y_457_ = v___y_544_;
v___y_458_ = v___y_545_;
v___y_459_ = v___y_540_;
v___y_460_ = v___y_535_;
v___y_461_ = v___y_542_;
goto v___jp_449_;
}
else
{
v___y_499_ = v___y_533_;
v___y_500_ = v___y_534_;
v___y_501_ = v___y_535_;
v___y_502_ = v___y_536_;
v___y_503_ = v___y_537_;
v___y_504_ = v___y_539_;
v___y_505_ = v___y_540_;
v___y_506_ = v___y_541_;
v___y_507_ = v___y_546_;
v___y_508_ = v___y_542_;
v___y_509_ = v___y_543_;
v___y_510_ = v___y_544_;
v___y_511_ = v___y_545_;
goto v___jp_498_;
}
}
else
{
if (v___y_538_ == 0)
{
v___y_499_ = v___y_533_;
v___y_500_ = v___y_534_;
v___y_501_ = v___y_535_;
v___y_502_ = v___y_536_;
v___y_503_ = v___y_537_;
v___y_504_ = v___y_539_;
v___y_505_ = v___y_540_;
v___y_506_ = v___y_541_;
v___y_507_ = v___y_546_;
v___y_508_ = v___y_542_;
v___y_509_ = v___y_543_;
v___y_510_ = v___y_544_;
v___y_511_ = v___y_545_;
goto v___jp_498_;
}
else
{
v___y_450_ = v___y_541_;
v___y_451_ = v___y_533_;
v___y_452_ = v___y_534_;
v___y_453_ = v___y_543_;
v___y_454_ = v___y_536_;
v___y_455_ = v___y_537_;
v___y_456_ = v___y_539_;
v___y_457_ = v___y_544_;
v___y_458_ = v___y_545_;
v___y_459_ = v___y_540_;
v___y_460_ = v___y_535_;
v___y_461_ = v___y_542_;
goto v___jp_449_;
}
}
}
v___jp_547_:
{
uint16_t v___x_559_; lean_object* v___x_560_; lean_object* v_env_561_; uint8_t v___x_562_; uint16_t v___x_563_; uint16_t v___x_564_; uint16_t v___x_565_; uint8_t v___x_566_; 
v___x_559_ = l_Lean_OptionFlags_ofOptions(v___y_558_);
v___x_560_ = lean_st_ref_get(v___y_550_);
v_env_561_ = lean_ctor_get(v___x_560_, 0);
lean_inc_ref(v_env_561_);
lean_dec(v___x_560_);
v___x_562_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_561_);
lean_dec_ref(v_env_561_);
v___x_563_ = 512;
v___x_564_ = lean_uint16_land(v___x_559_, v___x_563_);
v___x_565_ = 0;
v___x_566_ = lean_uint16_dec_eq(v___x_564_, v___x_565_);
if (v___x_566_ == 0)
{
v___y_533_ = v___y_549_;
v___y_534_ = v___x_559_;
v___y_535_ = v___y_552_;
v___y_536_ = v___y_554_;
v___y_537_ = v___y_553_;
v___y_538_ = v___x_562_;
v___y_539_ = v___y_555_;
v___y_540_ = v___y_557_;
v___y_541_ = v___y_548_;
v___y_542_ = v___y_550_;
v___y_543_ = v___y_551_;
v___y_544_ = v___y_556_;
v___y_545_ = v___y_558_;
v___y_546_ = v___y_553_;
goto v___jp_532_;
}
else
{
v___y_533_ = v___y_549_;
v___y_534_ = v___x_559_;
v___y_535_ = v___y_552_;
v___y_536_ = v___y_554_;
v___y_537_ = v___y_553_;
v___y_538_ = v___x_562_;
v___y_539_ = v___y_555_;
v___y_540_ = v___y_557_;
v___y_541_ = v___y_548_;
v___y_542_ = v___y_550_;
v___y_543_ = v___y_551_;
v___y_544_ = v___y_556_;
v___y_545_ = v___y_558_;
v___y_546_ = v___y_557_;
goto v___jp_532_;
}
}
v___jp_567_:
{
lean_object* v_toCold_579_; lean_object* v_currRecDepth_580_; lean_object* v_ref_581_; uint8_t v_suppressElabErrors_582_; uint8_t v_checkDeprecated_583_; uint8_t v_isRecordingDeps_584_; lean_object* v___x_586_; uint8_t v_isShared_587_; uint8_t v_isSharedCheck_615_; 
v_toCold_579_ = lean_ctor_get(v___y_577_, 0);
v_currRecDepth_580_ = lean_ctor_get(v___y_577_, 1);
v_ref_581_ = lean_ctor_get(v___y_577_, 2);
v_suppressElabErrors_582_ = lean_ctor_get_uint8(v___y_577_, sizeof(void*)*3 + 2);
v_checkDeprecated_583_ = lean_ctor_get_uint8(v___y_577_, sizeof(void*)*3 + 3);
v_isRecordingDeps_584_ = lean_ctor_get_uint8(v___y_577_, sizeof(void*)*3 + 4);
v_isSharedCheck_615_ = !lean_is_exclusive(v___y_577_);
if (v_isSharedCheck_615_ == 0)
{
v___x_586_ = v___y_577_;
v_isShared_587_ = v_isSharedCheck_615_;
goto v_resetjp_585_;
}
else
{
lean_inc(v_ref_581_);
lean_inc(v_currRecDepth_580_);
lean_inc(v_toCold_579_);
lean_dec(v___y_577_);
v___x_586_ = lean_box(0);
v_isShared_587_ = v_isSharedCheck_615_;
goto v_resetjp_585_;
}
v_resetjp_585_:
{
lean_object* v_fileName_588_; lean_object* v_fileMap_589_; lean_object* v_currNamespace_590_; lean_object* v_openDecls_591_; lean_object* v_initHeartbeats_592_; lean_object* v_maxHeartbeats_593_; lean_object* v_quotContext_594_; lean_object* v_currMacroScope_595_; lean_object* v_cancelTk_x3f_596_; lean_object* v_inheritedTraceOptions_597_; lean_object* v___x_599_; uint8_t v_isShared_600_; uint8_t v_isSharedCheck_612_; 
v_fileName_588_ = lean_ctor_get(v_toCold_579_, 0);
v_fileMap_589_ = lean_ctor_get(v_toCold_579_, 1);
v_currNamespace_590_ = lean_ctor_get(v_toCold_579_, 4);
v_openDecls_591_ = lean_ctor_get(v_toCold_579_, 5);
v_initHeartbeats_592_ = lean_ctor_get(v_toCold_579_, 6);
v_maxHeartbeats_593_ = lean_ctor_get(v_toCold_579_, 7);
v_quotContext_594_ = lean_ctor_get(v_toCold_579_, 8);
v_currMacroScope_595_ = lean_ctor_get(v_toCold_579_, 9);
v_cancelTk_x3f_596_ = lean_ctor_get(v_toCold_579_, 10);
v_inheritedTraceOptions_597_ = lean_ctor_get(v_toCold_579_, 11);
v_isSharedCheck_612_ = !lean_is_exclusive(v_toCold_579_);
if (v_isSharedCheck_612_ == 0)
{
lean_object* v_unused_613_; lean_object* v_unused_614_; 
v_unused_613_ = lean_ctor_get(v_toCold_579_, 3);
lean_dec(v_unused_613_);
v_unused_614_ = lean_ctor_get(v_toCold_579_, 2);
lean_dec(v_unused_614_);
v___x_599_ = v_toCold_579_;
v_isShared_600_ = v_isSharedCheck_612_;
goto v_resetjp_598_;
}
else
{
lean_inc(v_inheritedTraceOptions_597_);
lean_inc(v_cancelTk_x3f_596_);
lean_inc(v_currMacroScope_595_);
lean_inc(v_quotContext_594_);
lean_inc(v_maxHeartbeats_593_);
lean_inc(v_initHeartbeats_592_);
lean_inc(v_openDecls_591_);
lean_inc(v_currNamespace_590_);
lean_inc(v_fileMap_589_);
lean_inc(v_fileName_588_);
lean_dec(v_toCold_579_);
v___x_599_ = lean_box(0);
v_isShared_600_ = v_isSharedCheck_612_;
goto v_resetjp_598_;
}
v_resetjp_598_:
{
lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_604_; 
v___x_601_ = l_Lean_maxRecDepth;
v___x_602_ = l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__3(v___y_571_, v___x_601_);
lean_inc_ref(v___y_571_);
if (v_isShared_600_ == 0)
{
lean_ctor_set(v___x_599_, 3, v___x_602_);
lean_ctor_set(v___x_599_, 2, v___y_571_);
v___x_604_ = v___x_599_;
goto v_reusejp_603_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v_fileName_588_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v_fileMap_589_);
lean_ctor_set(v_reuseFailAlloc_611_, 2, v___y_571_);
lean_ctor_set(v_reuseFailAlloc_611_, 3, v___x_602_);
lean_ctor_set(v_reuseFailAlloc_611_, 4, v_currNamespace_590_);
lean_ctor_set(v_reuseFailAlloc_611_, 5, v_openDecls_591_);
lean_ctor_set(v_reuseFailAlloc_611_, 6, v_initHeartbeats_592_);
lean_ctor_set(v_reuseFailAlloc_611_, 7, v_maxHeartbeats_593_);
lean_ctor_set(v_reuseFailAlloc_611_, 8, v_quotContext_594_);
lean_ctor_set(v_reuseFailAlloc_611_, 9, v_currMacroScope_595_);
lean_ctor_set(v_reuseFailAlloc_611_, 10, v_cancelTk_x3f_596_);
lean_ctor_set(v_reuseFailAlloc_611_, 11, v_inheritedTraceOptions_597_);
v___x_604_ = v_reuseFailAlloc_611_;
goto v_reusejp_603_;
}
v_reusejp_603_:
{
lean_object* v___x_606_; 
if (v_isShared_587_ == 0)
{
lean_ctor_set(v___x_586_, 0, v___x_604_);
v___x_606_ = v___x_586_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v___x_604_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v_currRecDepth_580_);
lean_ctor_set(v_reuseFailAlloc_610_, 2, v_ref_581_);
lean_ctor_set_uint8(v_reuseFailAlloc_610_, sizeof(void*)*3 + 2, v_suppressElabErrors_582_);
lean_ctor_set_uint8(v_reuseFailAlloc_610_, sizeof(void*)*3 + 3, v_checkDeprecated_583_);
lean_ctor_set_uint8(v_reuseFailAlloc_610_, sizeof(void*)*3 + 4, v_isRecordingDeps_584_);
v___x_606_ = v_reuseFailAlloc_610_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
lean_ctor_set_uint16(v___x_606_, sizeof(void*)*3, v___y_575_);
if (v_isRecordingDeps_584_ == 0)
{
lean_object* v___x_607_; lean_object* v___x_608_; 
v___x_607_ = l_Lean_Compiler_compiler_postponeCompile;
v___x_608_ = l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5(v___y_571_, v___x_607_, v_isRecordingDeps_584_);
v___y_548_ = v___y_568_;
v___y_549_ = v___y_569_;
v___y_550_ = v___y_578_;
v___y_551_ = v___y_570_;
v___y_552_ = v___x_606_;
v___y_553_ = v___y_573_;
v___y_554_ = v___y_572_;
v___y_555_ = v___y_574_;
v___y_556_ = v___x_601_;
v___y_557_ = v___y_576_;
v___y_558_ = v___x_608_;
goto v___jp_547_;
}
else
{
lean_object* v___x_609_; 
v___x_609_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v___y_571_);
v___y_548_ = v___y_568_;
v___y_549_ = v___y_569_;
v___y_550_ = v___y_578_;
v___y_551_ = v___y_570_;
v___y_552_ = v___x_606_;
v___y_553_ = v___y_573_;
v___y_554_ = v___y_572_;
v___y_555_ = v___y_574_;
v___y_556_ = v___x_601_;
v___y_557_ = v___y_576_;
v___y_558_ = v___x_609_;
goto v___jp_547_;
}
}
}
}
}
}
v___jp_616_:
{
lean_object* v___x_629_; lean_object* v_env_630_; lean_object* v_nextMacroScope_631_; lean_object* v_ngen_632_; lean_object* v_auxDeclNGen_633_; lean_object* v_traceState_634_; lean_object* v_recordedDeps_635_; lean_object* v_messages_636_; lean_object* v_infoState_637_; lean_object* v_snapshotTasks_638_; lean_object* v___x_640_; uint8_t v_isShared_641_; uint8_t v_isSharedCheck_647_; 
v___x_629_ = lean_st_ref_take(v___y_625_);
v_env_630_ = lean_ctor_get(v___x_629_, 0);
v_nextMacroScope_631_ = lean_ctor_get(v___x_629_, 1);
v_ngen_632_ = lean_ctor_get(v___x_629_, 2);
v_auxDeclNGen_633_ = lean_ctor_get(v___x_629_, 3);
v_traceState_634_ = lean_ctor_get(v___x_629_, 4);
v_recordedDeps_635_ = lean_ctor_get(v___x_629_, 6);
v_messages_636_ = lean_ctor_get(v___x_629_, 7);
v_infoState_637_ = lean_ctor_get(v___x_629_, 8);
v_snapshotTasks_638_ = lean_ctor_get(v___x_629_, 9);
v_isSharedCheck_647_ = !lean_is_exclusive(v___x_629_);
if (v_isSharedCheck_647_ == 0)
{
lean_object* v_unused_648_; 
v_unused_648_ = lean_ctor_get(v___x_629_, 5);
lean_dec(v_unused_648_);
v___x_640_ = v___x_629_;
v_isShared_641_ = v_isSharedCheck_647_;
goto v_resetjp_639_;
}
else
{
lean_inc(v_snapshotTasks_638_);
lean_inc(v_infoState_637_);
lean_inc(v_messages_636_);
lean_inc(v_recordedDeps_635_);
lean_inc(v_traceState_634_);
lean_inc(v_auxDeclNGen_633_);
lean_inc(v_ngen_632_);
lean_inc(v_nextMacroScope_631_);
lean_inc(v_env_630_);
lean_dec(v___x_629_);
v___x_640_ = lean_box(0);
v_isShared_641_ = v_isSharedCheck_647_;
goto v_resetjp_639_;
}
v_resetjp_639_:
{
lean_object* v___x_642_; lean_object* v___x_644_; 
v___x_642_ = l_Lean_Kernel_enableDiag(v_env_630_, v___y_626_);
lean_inc_ref(v___y_627_);
if (v_isShared_641_ == 0)
{
lean_ctor_set(v___x_640_, 5, v___y_627_);
lean_ctor_set(v___x_640_, 0, v___x_642_);
v___x_644_ = v___x_640_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v___x_642_);
lean_ctor_set(v_reuseFailAlloc_646_, 1, v_nextMacroScope_631_);
lean_ctor_set(v_reuseFailAlloc_646_, 2, v_ngen_632_);
lean_ctor_set(v_reuseFailAlloc_646_, 3, v_auxDeclNGen_633_);
lean_ctor_set(v_reuseFailAlloc_646_, 4, v_traceState_634_);
lean_ctor_set(v_reuseFailAlloc_646_, 5, v___y_627_);
lean_ctor_set(v_reuseFailAlloc_646_, 6, v_recordedDeps_635_);
lean_ctor_set(v_reuseFailAlloc_646_, 7, v_messages_636_);
lean_ctor_set(v_reuseFailAlloc_646_, 8, v_infoState_637_);
lean_ctor_set(v_reuseFailAlloc_646_, 9, v_snapshotTasks_638_);
v___x_644_ = v_reuseFailAlloc_646_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
lean_object* v___x_645_; 
v___x_645_ = lean_st_ref_put(v___y_625_, v___x_644_);
v___y_568_ = v___y_624_;
v___y_569_ = v___y_617_;
v___y_570_ = v___y_627_;
v___y_571_ = v___y_618_;
v___y_572_ = v___y_619_;
v___y_573_ = v___y_620_;
v___y_574_ = v___y_622_;
v___y_575_ = v___y_628_;
v___y_576_ = v___y_623_;
v___y_577_ = v___y_621_;
v___y_578_ = v___y_625_;
goto v___jp_567_;
}
}
}
v___jp_649_:
{
if (v___y_662_ == 0)
{
if (v___y_661_ == 0)
{
v___y_568_ = v___y_657_;
v___y_569_ = v___y_650_;
v___y_570_ = v___y_659_;
v___y_571_ = v___y_651_;
v___y_572_ = v___y_652_;
v___y_573_ = v___y_653_;
v___y_574_ = v___y_655_;
v___y_575_ = v___y_660_;
v___y_576_ = v___y_656_;
v___y_577_ = v___y_654_;
v___y_578_ = v___y_658_;
goto v___jp_567_;
}
else
{
v___y_617_ = v___y_650_;
v___y_618_ = v___y_651_;
v___y_619_ = v___y_652_;
v___y_620_ = v___y_653_;
v___y_621_ = v___y_654_;
v___y_622_ = v___y_655_;
v___y_623_ = v___y_656_;
v___y_624_ = v___y_657_;
v___y_625_ = v___y_658_;
v___y_626_ = v___y_662_;
v___y_627_ = v___y_659_;
v___y_628_ = v___y_660_;
goto v___jp_616_;
}
}
else
{
if (v___y_661_ == 0)
{
v___y_617_ = v___y_650_;
v___y_618_ = v___y_651_;
v___y_619_ = v___y_652_;
v___y_620_ = v___y_653_;
v___y_621_ = v___y_654_;
v___y_622_ = v___y_655_;
v___y_623_ = v___y_656_;
v___y_624_ = v___y_657_;
v___y_625_ = v___y_658_;
v___y_626_ = v___y_662_;
v___y_627_ = v___y_659_;
v___y_628_ = v___y_660_;
goto v___jp_616_;
}
else
{
v___y_568_ = v___y_657_;
v___y_569_ = v___y_650_;
v___y_570_ = v___y_659_;
v___y_571_ = v___y_651_;
v___y_572_ = v___y_652_;
v___y_573_ = v___y_653_;
v___y_574_ = v___y_655_;
v___y_575_ = v___y_660_;
v___y_576_ = v___y_656_;
v___y_577_ = v___y_654_;
v___y_578_ = v___y_658_;
goto v___jp_567_;
}
}
}
v___jp_663_:
{
uint16_t v___x_674_; lean_object* v___x_675_; lean_object* v_env_676_; uint8_t v___x_677_; uint16_t v___x_678_; uint16_t v___x_679_; uint16_t v___x_680_; uint8_t v___x_681_; 
v___x_674_ = l_Lean_OptionFlags_ofOptions(v___y_673_);
v___x_675_ = lean_st_ref_get(v___y_666_);
v_env_676_ = lean_ctor_get(v___x_675_, 0);
lean_inc_ref(v_env_676_);
lean_dec(v___x_675_);
v___x_677_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_676_);
lean_dec_ref(v_env_676_);
v___x_678_ = 512;
v___x_679_ = lean_uint16_land(v___x_674_, v___x_678_);
v___x_680_ = 0;
v___x_681_ = lean_uint16_dec_eq(v___x_679_, v___x_680_);
if (v___x_681_ == 0)
{
v___y_650_ = v___y_665_;
v___y_651_ = v___y_673_;
v___y_652_ = v___y_669_;
v___y_653_ = v___y_668_;
v___y_654_ = v___y_670_;
v___y_655_ = v___y_671_;
v___y_656_ = v___y_672_;
v___y_657_ = v___y_664_;
v___y_658_ = v___y_666_;
v___y_659_ = v___y_667_;
v___y_660_ = v___x_674_;
v___y_661_ = v___x_677_;
v___y_662_ = v___y_668_;
goto v___jp_649_;
}
else
{
v___y_650_ = v___y_665_;
v___y_651_ = v___y_673_;
v___y_652_ = v___y_669_;
v___y_653_ = v___y_668_;
v___y_654_ = v___y_670_;
v___y_655_ = v___y_671_;
v___y_656_ = v___y_672_;
v___y_657_ = v___y_664_;
v___y_658_ = v___y_666_;
v___y_659_ = v___y_667_;
v___y_660_ = v___x_674_;
v___y_661_ = v___x_677_;
v___y_662_ = v___y_672_;
goto v___jp_649_;
}
}
v___jp_682_:
{
lean_object* v___x_692_; 
lean_inc_ref(v___y_684_);
v___x_692_ = lean_infer_type(v___y_684_, v___y_688_, v___y_689_, v___y_690_, v___y_691_);
if (lean_ptr_tag(v___x_692_) == 0)
{
lean_object* v_a_693_; lean_object* v___x_694_; 
v_a_693_ = lean_ctor_get(v___x_692_, 0);
lean_inc_n(v_a_693_, 2);
lean_dec_ref_known(v___x_692_, 1);
lean_inc(v___y_691_);
lean_inc_ref(v___y_690_);
lean_inc(v___y_689_);
lean_inc_ref(v___y_688_);
v___x_694_ = lean_apply_6(v_checkType_322_, v_a_693_, v___y_688_, v___y_689_, v___y_690_, v___y_691_, lean_box(0));
if (lean_ptr_tag(v___x_694_) == 0)
{
lean_object* v___x_696_; uint8_t v_isShared_697_; uint8_t v_isSharedCheck_763_; 
v_isSharedCheck_763_ = !lean_is_exclusive(v___x_694_);
if (v_isSharedCheck_763_ == 0)
{
lean_object* v_unused_764_; 
v_unused_764_ = lean_ctor_get(v___x_694_, 0);
lean_dec(v_unused_764_);
v___x_696_ = v___x_694_;
v_isShared_697_ = v_isSharedCheck_763_;
goto v_resetjp_695_;
}
else
{
lean_dec(v___x_694_);
v___x_696_ = lean_box(0);
v_isShared_697_ = v_isSharedCheck_763_;
goto v_resetjp_695_;
}
v_resetjp_695_:
{
lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_704_; 
v___x_698_ = lean_array_to_list(v___y_687_);
lean_inc_n(v___y_686_, 2);
v___x_699_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_699_, 0, v___y_686_);
lean_ctor_set(v___x_699_, 1, v___x_698_);
lean_ctor_set(v___x_699_, 2, v_a_693_);
v___x_700_ = lean_box(0);
lean_inc(v___y_683_);
v___x_701_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_701_, 0, v___y_686_);
lean_ctor_set(v___x_701_, 1, v___y_683_);
v___x_702_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_702_, 0, v___x_699_);
lean_ctor_set(v___x_702_, 1, v___y_684_);
lean_ctor_set(v___x_702_, 2, v___x_700_);
lean_ctor_set(v___x_702_, 3, v___x_701_);
lean_ctor_set_uint8(v___x_702_, sizeof(void*)*4, v_safety_323_);
if (v_isShared_697_ == 0)
{
lean_ctor_set_tag(v___x_696_, 1);
lean_ctor_set(v___x_696_, 0, v___x_702_);
v___x_704_ = v___x_696_;
goto v_reusejp_703_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v___x_702_);
v___x_704_ = v_reuseFailAlloc_762_;
goto v_reusejp_703_;
}
v_reusejp_703_:
{
lean_object* v___x_705_; lean_object* v_env_706_; lean_object* v_nextMacroScope_707_; lean_object* v_ngen_708_; lean_object* v_auxDeclNGen_709_; lean_object* v_traceState_710_; lean_object* v_recordedDeps_711_; lean_object* v_messages_712_; lean_object* v_infoState_713_; lean_object* v_snapshotTasks_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_760_; 
v___x_705_ = lean_st_ref_take(v___y_691_);
v_env_706_ = lean_ctor_get(v___x_705_, 0);
v_nextMacroScope_707_ = lean_ctor_get(v___x_705_, 1);
v_ngen_708_ = lean_ctor_get(v___x_705_, 2);
v_auxDeclNGen_709_ = lean_ctor_get(v___x_705_, 3);
v_traceState_710_ = lean_ctor_get(v___x_705_, 4);
v_recordedDeps_711_ = lean_ctor_get(v___x_705_, 6);
v_messages_712_ = lean_ctor_get(v___x_705_, 7);
v_infoState_713_ = lean_ctor_get(v___x_705_, 8);
v_snapshotTasks_714_ = lean_ctor_get(v___x_705_, 9);
v_isSharedCheck_760_ = !lean_is_exclusive(v___x_705_);
if (v_isSharedCheck_760_ == 0)
{
lean_object* v_unused_761_; 
v_unused_761_ = lean_ctor_get(v___x_705_, 5);
lean_dec(v_unused_761_);
v___x_716_ = v___x_705_;
v_isShared_717_ = v_isSharedCheck_760_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_snapshotTasks_714_);
lean_inc(v_infoState_713_);
lean_inc(v_messages_712_);
lean_inc(v_recordedDeps_711_);
lean_inc(v_traceState_710_);
lean_inc(v_auxDeclNGen_709_);
lean_inc(v_ngen_708_);
lean_inc(v_nextMacroScope_707_);
lean_inc(v_env_706_);
lean_dec(v___x_705_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_760_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_722_; 
lean_inc(v___y_686_);
v___x_718_ = l_Lean_markMeta(v_env_706_, v___y_686_);
v___x_719_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0);
v___x_720_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 5, v___x_720_);
lean_ctor_set(v___x_716_, 0, v___x_718_);
v___x_722_ = v___x_716_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v___x_718_);
lean_ctor_set(v_reuseFailAlloc_759_, 1, v_nextMacroScope_707_);
lean_ctor_set(v_reuseFailAlloc_759_, 2, v_ngen_708_);
lean_ctor_set(v_reuseFailAlloc_759_, 3, v_auxDeclNGen_709_);
lean_ctor_set(v_reuseFailAlloc_759_, 4, v_traceState_710_);
lean_ctor_set(v_reuseFailAlloc_759_, 5, v___x_720_);
lean_ctor_set(v_reuseFailAlloc_759_, 6, v_recordedDeps_711_);
lean_ctor_set(v_reuseFailAlloc_759_, 7, v_messages_712_);
lean_ctor_set(v_reuseFailAlloc_759_, 8, v_infoState_713_);
lean_ctor_set(v_reuseFailAlloc_759_, 9, v_snapshotTasks_714_);
v___x_722_ = v_reuseFailAlloc_759_;
goto v_reusejp_721_;
}
v_reusejp_721_:
{
lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v_mctx_725_; lean_object* v_zetaDeltaFVarIds_726_; lean_object* v_postponed_727_; lean_object* v_diag_728_; lean_object* v___x_730_; uint8_t v_isShared_731_; uint8_t v_isSharedCheck_757_; 
v___x_723_ = lean_st_ref_put(v___y_691_, v___x_722_);
v___x_724_ = lean_st_ref_take(v___y_689_);
v_mctx_725_ = lean_ctor_get(v___x_724_, 0);
v_zetaDeltaFVarIds_726_ = lean_ctor_get(v___x_724_, 2);
v_postponed_727_ = lean_ctor_get(v___x_724_, 3);
v_diag_728_ = lean_ctor_get(v___x_724_, 4);
v_isSharedCheck_757_ = !lean_is_exclusive(v___x_724_);
if (v_isSharedCheck_757_ == 0)
{
lean_object* v_unused_758_; 
v_unused_758_ = lean_ctor_get(v___x_724_, 1);
lean_dec(v_unused_758_);
v___x_730_ = v___x_724_;
v_isShared_731_ = v_isSharedCheck_757_;
goto v_resetjp_729_;
}
else
{
lean_inc(v_diag_728_);
lean_inc(v_postponed_727_);
lean_inc(v_zetaDeltaFVarIds_726_);
lean_inc(v_mctx_725_);
lean_dec(v___x_724_);
v___x_730_ = lean_box(0);
v_isShared_731_ = v_isSharedCheck_757_;
goto v_resetjp_729_;
}
v_resetjp_729_:
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_739_; 
v___x_732_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2);
v___x_733_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3);
v___x_734_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_734_, 0, v___x_719_);
lean_ctor_set(v___x_734_, 1, v___x_719_);
lean_ctor_set(v___x_734_, 2, v___y_685_);
v___x_735_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0);
v___x_736_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4);
v___x_737_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_737_, 0, v___x_732_);
lean_ctor_set(v___x_737_, 1, v___x_719_);
lean_ctor_set(v___x_737_, 2, v___x_733_);
lean_ctor_set(v___x_737_, 3, v___x_719_);
lean_ctor_set(v___x_737_, 4, v___x_719_);
lean_ctor_set(v___x_737_, 5, v___x_719_);
lean_ctor_set(v___x_737_, 6, v___x_734_);
lean_ctor_set(v___x_737_, 7, v___x_736_);
lean_ctor_set(v___x_737_, 8, v___x_735_);
if (v_isShared_731_ == 0)
{
lean_ctor_set(v___x_730_, 1, v___x_737_);
v___x_739_ = v___x_730_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v_mctx_725_);
lean_ctor_set(v_reuseFailAlloc_756_, 1, v___x_737_);
lean_ctor_set(v_reuseFailAlloc_756_, 2, v_zetaDeltaFVarIds_726_);
lean_ctor_set(v_reuseFailAlloc_756_, 3, v_postponed_727_);
lean_ctor_set(v_reuseFailAlloc_756_, 4, v_diag_728_);
v___x_739_ = v_reuseFailAlloc_756_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v_env_742_; lean_object* v_checked_743_; lean_object* v___x_744_; lean_object* v___y_745_; uint8_t v___y_746_; 
v___x_740_ = lean_st_ref_put(v___y_689_, v___x_739_);
v___x_741_ = lean_st_ref_get(v___y_691_);
v_env_742_ = lean_ctor_get(v___x_741_, 0);
lean_inc_ref(v_env_742_);
lean_dec(v___x_741_);
v_checked_743_ = lean_ctor_get(v_env_742_, 2);
lean_inc_ref(v_checked_743_);
lean_dec_ref(v_env_742_);
v___x_744_ = ((lean_object*)(l_Lean_Meta_evalExprCore___redArg___lam__0___closed__5));
{
struct lean_results_1 _res = l_Lean_traceBlock___redArg(v___x_744_, v_checked_743_, v___y_690_, v___y_691_);
v___y_745_ = _res.v0;
v___y_746_ = _res.v1;
}
if (v___y_746_ == 0)
{
lean_object* v_toCold_747_; uint8_t v_isRecordingDeps_748_; lean_object* v_options_749_; uint8_t v___x_750_; uint8_t v___x_751_; 
lean_dec(v___y_745_);
v_toCold_747_ = lean_ctor_get(v___y_690_, 0);
v_isRecordingDeps_748_ = lean_ctor_get_uint8(v___y_690_, sizeof(void*)*3 + 4);
v_options_749_ = lean_ctor_get(v_toCold_747_, 2);
v___x_750_ = 1;
v___x_751_ = 0;
if (v_isRecordingDeps_748_ == 0)
{
lean_object* v___x_752_; lean_object* v___x_753_; 
v___x_752_ = l_Lean_Elab_async;
lean_inc_ref(v_options_749_);
v___x_753_ = l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5(v_options_749_, v___x_752_, v_isRecordingDeps_748_);
v___y_664_ = v___y_688_;
v___y_665_ = v___x_704_;
v___y_666_ = v___y_691_;
v___y_667_ = v___x_720_;
v___y_668_ = v___x_750_;
v___y_669_ = v___y_686_;
v___y_670_ = v___y_690_;
v___y_671_ = v___y_689_;
v___y_672_ = v___x_751_;
v___y_673_ = v___x_753_;
goto v___jp_663_;
}
else
{
lean_object* v___x_754_; 
lean_inc_ref(v_options_749_);
v___x_754_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_749_);
v___y_664_ = v___y_688_;
v___y_665_ = v___x_704_;
v___y_666_ = v___y_691_;
v___y_667_ = v___x_720_;
v___y_668_ = v___x_750_;
v___y_669_ = v___y_686_;
v___y_670_ = v___y_690_;
v___y_671_ = v___y_689_;
v___y_672_ = v___x_751_;
v___y_673_ = v___x_754_;
goto v___jp_663_;
}
}
else
{
uint8_t v_tag_755_; 
lean_dec_ref(v___x_704_);
lean_dec(v___y_691_);
lean_dec_ref(v___y_690_);
lean_dec(v___y_689_);
lean_dec_ref(v___y_688_);
lean_dec(v___y_686_);
v_tag_755_ = 1;
struct lean_results_1 _res = {v___y_745_, v_tag_755_};
return _res;
}
}
}
}
}
}
}
}
else
{
lean_object* v_a_765_; uint8_t v_tag_766_; 
lean_dec(v_a_693_);
lean_dec(v___y_691_);
lean_dec_ref(v___y_690_);
lean_dec(v___y_689_);
lean_dec_ref(v___y_688_);
lean_dec_ref(v___y_687_);
lean_dec(v___y_686_);
lean_dec(v___y_685_);
lean_dec_ref(v___y_684_);
v_a_765_ = lean_ctor_get(v___x_694_, 0);
lean_inc(v_a_765_);
lean_dec_ref_known(v___x_694_, 1);
v_tag_766_ = 1;
struct lean_results_1 _res = {v_a_765_, v_tag_766_};
return _res;
}
}
else
{
lean_object* v_a_767_; uint8_t v_tag_768_; 
lean_dec(v___y_691_);
lean_dec_ref(v___y_690_);
lean_dec(v___y_689_);
lean_dec_ref(v___y_688_);
lean_dec_ref(v___y_687_);
lean_dec(v___y_686_);
lean_dec(v___y_685_);
lean_dec_ref(v___y_684_);
lean_dec_ref(v_checkType_322_);
v_a_767_ = lean_ctor_get(v___x_692_, 0);
lean_inc(v_a_767_);
lean_dec_ref_known(v___x_692_, 1);
v_tag_768_ = 1;
struct lean_results_1 _res = {v_a_767_, v_tag_768_};
return _res;
}
}
v___jp_769_:
{
lean_object* v___x_770_; lean_object* v_env_771_; lean_object* v___x_772_; lean_object* v___y_773_; uint8_t v___y_774_; 
v___x_770_ = lean_st_ref_get(v___y_328_);
v_env_771_ = lean_ctor_get(v___x_770_, 0);
lean_inc_ref(v_env_771_);
lean_dec(v___x_770_);
v___x_772_ = ((lean_object*)(l_Lean_Meta_evalExprCore___redArg___lam__0___closed__7));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_772_, v___y_327_, v___y_328_);
v___y_773_ = _res.v0;
v___y_774_ = _res.v1;
}
if (v___y_774_ == 0)
{
lean_object* v___x_775_; lean_object* v___y_776_; uint8_t v___y_777_; 
v___x_775_ = l_Lean_mkPrivateName(v_env_771_, v___y_773_);
lean_dec_ref(v_env_771_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg(v_value_324_, v___y_326_);
v___y_776_ = _res.v0;
v___y_777_ = _res.v1;
}
if (v___y_777_ == 0)
{
lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v_params_781_; lean_object* v___x_782_; uint8_t v___x_783_; 
v___x_778_ = lean_unsigned_to_nat(0u);
v___x_779_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__11, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__11_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__11);
lean_inc(v___y_776_);
v___x_780_ = l_Lean_collectLevelParams(v___x_779_, v___y_776_);
v_params_781_ = lean_ctor_get(v___x_780_, 2);
lean_inc_ref(v_params_781_);
lean_dec_ref(v___x_780_);
v___x_782_ = lean_box(0);
v___x_783_ = l_Lean_Expr_hasMVar(v___y_776_);
if (v___x_783_ == 0)
{
v___y_683_ = v___x_782_;
v___y_684_ = v___y_776_;
v___y_685_ = v___x_778_;
v___y_686_ = v___x_775_;
v___y_687_ = v_params_781_;
v___y_688_ = v___y_325_;
v___y_689_ = v___y_326_;
v___y_690_ = v___y_327_;
v___y_691_ = v___y_328_;
goto v___jp_682_;
}
else
{
lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___y_787_; uint8_t v___y_788_; 
v___x_784_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__13, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__13_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__13);
lean_inc(v___y_776_);
v___x_785_ = l_Lean_indentExpr(v___y_776_);
v___x_786_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_786_, 0, v___x_784_);
lean_ctor_set(v___x_786_, 1, v___x_785_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(v___x_786_, v___y_325_, v___y_326_, v___y_327_, v___y_328_);
v___y_787_ = _res.v0;
v___y_788_ = _res.v1;
}
if (v___y_788_ == 0)
{
lean_dec(v___y_787_);
v___y_683_ = v___x_782_;
v___y_684_ = v___y_776_;
v___y_685_ = v___x_778_;
v___y_686_ = v___x_775_;
v___y_687_ = v_params_781_;
v___y_688_ = v___y_325_;
v___y_689_ = v___y_326_;
v___y_690_ = v___y_327_;
v___y_691_ = v___y_328_;
goto v___jp_682_;
}
else
{
uint8_t v_tag_789_; 
lean_dec_ref(v_params_781_);
lean_dec(v___y_776_);
lean_dec(v___x_775_);
lean_dec(v___y_328_);
lean_dec_ref(v___y_327_);
lean_dec(v___y_326_);
lean_dec_ref(v___y_325_);
lean_dec_ref(v_checkType_322_);
v_tag_789_ = 1;
struct lean_results_1 _res = {v___y_787_, v_tag_789_};
return _res;
}
}
}
else
{
uint8_t v_tag_790_; 
lean_dec(v___x_775_);
lean_dec(v___y_328_);
lean_dec_ref(v___y_327_);
lean_dec(v___y_326_);
lean_dec_ref(v___y_325_);
lean_dec_ref(v_checkType_322_);
v_tag_790_ = 1;
struct lean_results_1 _res = {v___y_776_, v_tag_790_};
return _res;
}
}
else
{
uint8_t v_tag_791_; 
lean_dec_ref(v_env_771_);
lean_dec(v___y_328_);
lean_dec_ref(v___y_327_);
lean_dec(v___y_326_);
lean_dec_ref(v___y_325_);
lean_dec_ref(v_value_324_);
lean_dec_ref(v_checkType_322_);
v_tag_791_ = 1;
struct lean_results_1 _res = {v___y_773_, v_tag_791_};
return _res;
}
}
v___jp_792_:
{
lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v_mctx_806_; lean_object* v_zetaDeltaFVarIds_807_; lean_object* v_postponed_808_; lean_object* v_diag_809_; lean_object* v___x_811_; uint8_t v_isShared_812_; uint8_t v_isSharedCheck_818_; 
v___x_802_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1);
v___x_803_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_803_, 0, v___y_801_);
lean_ctor_set(v___x_803_, 1, v_nextMacroScope_793_);
lean_ctor_set(v___x_803_, 2, v_ngen_794_);
lean_ctor_set(v___x_803_, 3, v_auxDeclNGen_795_);
lean_ctor_set(v___x_803_, 4, v_traceState_796_);
lean_ctor_set(v___x_803_, 5, v___x_802_);
lean_ctor_set(v___x_803_, 6, v_recordedDeps_797_);
lean_ctor_set(v___x_803_, 7, v_messages_798_);
lean_ctor_set(v___x_803_, 8, v_infoState_799_);
lean_ctor_set(v___x_803_, 9, v_snapshotTasks_800_);
v___x_804_ = lean_st_ref_put(v___y_328_, v___x_803_);
v___x_805_ = lean_st_ref_take(v___y_326_);
v_mctx_806_ = lean_ctor_get(v___x_805_, 0);
v_zetaDeltaFVarIds_807_ = lean_ctor_get(v___x_805_, 2);
v_postponed_808_ = lean_ctor_get(v___x_805_, 3);
v_diag_809_ = lean_ctor_get(v___x_805_, 4);
v_isSharedCheck_818_ = !lean_is_exclusive(v___x_805_);
if (v_isSharedCheck_818_ == 0)
{
lean_object* v_unused_819_; 
v_unused_819_ = lean_ctor_get(v___x_805_, 1);
lean_dec(v_unused_819_);
v___x_811_ = v___x_805_;
v_isShared_812_ = v_isSharedCheck_818_;
goto v_resetjp_810_;
}
else
{
lean_inc(v_diag_809_);
lean_inc(v_postponed_808_);
lean_inc(v_zetaDeltaFVarIds_807_);
lean_inc(v_mctx_806_);
lean_dec(v___x_805_);
v___x_811_ = lean_box(0);
v_isShared_812_ = v_isSharedCheck_818_;
goto v_resetjp_810_;
}
v_resetjp_810_:
{
lean_object* v___x_813_; lean_object* v___x_815_; 
v___x_813_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__15, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__15_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__15);
if (v_isShared_812_ == 0)
{
lean_ctor_set(v___x_811_, 1, v___x_813_);
v___x_815_ = v___x_811_;
goto v_reusejp_814_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v_mctx_806_);
lean_ctor_set(v_reuseFailAlloc_817_, 1, v___x_813_);
lean_ctor_set(v_reuseFailAlloc_817_, 2, v_zetaDeltaFVarIds_807_);
lean_ctor_set(v_reuseFailAlloc_817_, 3, v_postponed_808_);
lean_ctor_set(v_reuseFailAlloc_817_, 4, v_diag_809_);
v___x_815_ = v_reuseFailAlloc_817_;
goto v_reusejp_814_;
}
v_reusejp_814_:
{
lean_object* v___x_816_; 
v___x_816_ = lean_st_ref_put(v___y_326_, v___x_815_);
goto v___jp_769_;
}
}
}
v___jp_821_:
{
lean_object* v___x_822_; lean_object* v_env_823_; lean_object* v_nextMacroScope_824_; lean_object* v_ngen_825_; lean_object* v_auxDeclNGen_826_; lean_object* v_traceState_827_; lean_object* v_recordedDeps_828_; lean_object* v_messages_829_; lean_object* v_infoState_830_; lean_object* v_snapshotTasks_831_; lean_object* v___x_832_; 
v___x_822_ = lean_st_ref_take(v___y_328_);
v_env_823_ = lean_ctor_get(v___x_822_, 0);
lean_inc_ref_n(v_env_823_, 2);
v_nextMacroScope_824_ = lean_ctor_get(v___x_822_, 1);
lean_inc(v_nextMacroScope_824_);
v_ngen_825_ = lean_ctor_get(v___x_822_, 2);
lean_inc_ref(v_ngen_825_);
v_auxDeclNGen_826_ = lean_ctor_get(v___x_822_, 3);
lean_inc_ref(v_auxDeclNGen_826_);
v_traceState_827_ = lean_ctor_get(v___x_822_, 4);
lean_inc_ref(v_traceState_827_);
v_recordedDeps_828_ = lean_ctor_get(v___x_822_, 6);
lean_inc_ref(v_recordedDeps_828_);
v_messages_829_ = lean_ctor_get(v___x_822_, 7);
lean_inc_ref(v_messages_829_);
v_infoState_830_ = lean_ctor_get(v___x_822_, 8);
lean_inc_ref(v_infoState_830_);
v_snapshotTasks_831_ = lean_ctor_get(v___x_822_, 9);
lean_inc_ref(v_snapshotTasks_831_);
lean_dec(v___x_822_);
v___x_832_ = l_Lean_Environment_importEnv_x3f(v_env_823_);
if (!lean_is_scalar(v___x_832_))
{
lean_object* v_val_833_; 
lean_dec_ref(v_env_823_);
v_val_833_ = lean_ctor_get(v___x_832_, 0);
lean_inc(v_val_833_);
lean_dec_ref_known(v___x_832_, 1);
v_nextMacroScope_793_ = v_nextMacroScope_824_;
v_ngen_794_ = v_ngen_825_;
v_auxDeclNGen_795_ = v_auxDeclNGen_826_;
v_traceState_796_ = v_traceState_827_;
v_recordedDeps_797_ = v_recordedDeps_828_;
v_messages_798_ = v_messages_829_;
v_infoState_799_ = v_infoState_830_;
v_snapshotTasks_800_ = v_snapshotTasks_831_;
v___y_801_ = v_val_833_;
goto v___jp_792_;
}
else
{
v_nextMacroScope_793_ = v_nextMacroScope_824_;
v_ngen_794_ = v_ngen_825_;
v_auxDeclNGen_795_ = v_auxDeclNGen_826_;
v_traceState_796_ = v_traceState_827_;
v_recordedDeps_797_ = v_recordedDeps_828_;
v_messages_798_ = v_messages_829_;
v_infoState_799_ = v_infoState_830_;
v_snapshotTasks_800_ = v_snapshotTasks_831_;
v___y_801_ = v_env_823_;
goto v___jp_792_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___boxed(lean_object* v_checkMeta_842_, lean_object* v_checkType_843_, lean_object* v_safety_844_, lean_object* v_value_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_){
_start:
{
uint8_t v_checkMeta_boxed_851_; uint8_t v_safety_boxed_852_; lean_object* v_res_853_; 
v_checkMeta_boxed_851_ = lean_unbox(v_checkMeta_842_);
v_safety_boxed_852_ = lean_unbox(v_safety_844_);
{
struct lean_results_1 _res = l_Lean_Meta_evalExprCore___redArg___lam__0(v_checkMeta_boxed_851_, v_checkType_843_, v_safety_boxed_852_, v_value_845_, v___y_846_, v___y_847_, v___y_848_, v___y_849_);
v_res_853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_853_, 0, _res.v0);
}
return v_res_853_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg(lean_object* v_env_854_, lean_object* v___y_855_, lean_object* v___y_856_){
_start:
{
lean_object* v___x_858_; lean_object* v_nextMacroScope_859_; lean_object* v_ngen_860_; lean_object* v_auxDeclNGen_861_; lean_object* v_traceState_862_; lean_object* v_recordedDeps_863_; lean_object* v_messages_864_; lean_object* v_infoState_865_; lean_object* v_snapshotTasks_866_; lean_object* v___x_868_; uint8_t v_isShared_869_; uint8_t v_isSharedCheck_892_; 
v___x_858_ = lean_st_ref_take(v___y_856_);
v_nextMacroScope_859_ = lean_ctor_get(v___x_858_, 1);
v_ngen_860_ = lean_ctor_get(v___x_858_, 2);
v_auxDeclNGen_861_ = lean_ctor_get(v___x_858_, 3);
v_traceState_862_ = lean_ctor_get(v___x_858_, 4);
v_recordedDeps_863_ = lean_ctor_get(v___x_858_, 6);
v_messages_864_ = lean_ctor_get(v___x_858_, 7);
v_infoState_865_ = lean_ctor_get(v___x_858_, 8);
v_snapshotTasks_866_ = lean_ctor_get(v___x_858_, 9);
v_isSharedCheck_892_ = !lean_is_exclusive(v___x_858_);
if (v_isSharedCheck_892_ == 0)
{
lean_object* v_unused_893_; lean_object* v_unused_894_; 
v_unused_893_ = lean_ctor_get(v___x_858_, 5);
lean_dec(v_unused_893_);
v_unused_894_ = lean_ctor_get(v___x_858_, 0);
lean_dec(v_unused_894_);
v___x_868_ = v___x_858_;
v_isShared_869_ = v_isSharedCheck_892_;
goto v_resetjp_867_;
}
else
{
lean_inc(v_snapshotTasks_866_);
lean_inc(v_infoState_865_);
lean_inc(v_messages_864_);
lean_inc(v_recordedDeps_863_);
lean_inc(v_traceState_862_);
lean_inc(v_auxDeclNGen_861_);
lean_inc(v_ngen_860_);
lean_inc(v_nextMacroScope_859_);
lean_dec(v___x_858_);
v___x_868_ = lean_box(0);
v_isShared_869_ = v_isSharedCheck_892_;
goto v_resetjp_867_;
}
v_resetjp_867_:
{
lean_object* v___x_870_; lean_object* v___x_872_; 
v___x_870_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1);
if (v_isShared_869_ == 0)
{
lean_ctor_set(v___x_868_, 5, v___x_870_);
lean_ctor_set(v___x_868_, 0, v_env_854_);
v___x_872_ = v___x_868_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_891_; 
v_reuseFailAlloc_891_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_891_, 0, v_env_854_);
lean_ctor_set(v_reuseFailAlloc_891_, 1, v_nextMacroScope_859_);
lean_ctor_set(v_reuseFailAlloc_891_, 2, v_ngen_860_);
lean_ctor_set(v_reuseFailAlloc_891_, 3, v_auxDeclNGen_861_);
lean_ctor_set(v_reuseFailAlloc_891_, 4, v_traceState_862_);
lean_ctor_set(v_reuseFailAlloc_891_, 5, v___x_870_);
lean_ctor_set(v_reuseFailAlloc_891_, 6, v_recordedDeps_863_);
lean_ctor_set(v_reuseFailAlloc_891_, 7, v_messages_864_);
lean_ctor_set(v_reuseFailAlloc_891_, 8, v_infoState_865_);
lean_ctor_set(v_reuseFailAlloc_891_, 9, v_snapshotTasks_866_);
v___x_872_ = v_reuseFailAlloc_891_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v_mctx_875_; lean_object* v_zetaDeltaFVarIds_876_; lean_object* v_postponed_877_; lean_object* v_diag_878_; lean_object* v___x_880_; uint8_t v_isShared_881_; uint8_t v_isSharedCheck_889_; 
v___x_873_ = lean_st_ref_put(v___y_856_, v___x_872_);
v___x_874_ = lean_st_ref_take(v___y_855_);
v_mctx_875_ = lean_ctor_get(v___x_874_, 0);
v_zetaDeltaFVarIds_876_ = lean_ctor_get(v___x_874_, 2);
v_postponed_877_ = lean_ctor_get(v___x_874_, 3);
v_diag_878_ = lean_ctor_get(v___x_874_, 4);
v_isSharedCheck_889_ = !lean_is_exclusive(v___x_874_);
if (v_isSharedCheck_889_ == 0)
{
lean_object* v_unused_890_; 
v_unused_890_ = lean_ctor_get(v___x_874_, 1);
lean_dec(v_unused_890_);
v___x_880_ = v___x_874_;
v_isShared_881_ = v_isSharedCheck_889_;
goto v_resetjp_879_;
}
else
{
lean_inc(v_diag_878_);
lean_inc(v_postponed_877_);
lean_inc(v_zetaDeltaFVarIds_876_);
lean_inc(v_mctx_875_);
lean_dec(v___x_874_);
v___x_880_ = lean_box(0);
v_isShared_881_ = v_isSharedCheck_889_;
goto v_resetjp_879_;
}
v_resetjp_879_:
{
lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_885_; 
v___x_882_ = lean_box(0);
v___x_883_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__15, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__15_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__15);
if (v_isShared_881_ == 0)
{
lean_ctor_set(v___x_880_, 1, v___x_883_);
v___x_885_ = v___x_880_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v_mctx_875_);
lean_ctor_set(v_reuseFailAlloc_888_, 1, v___x_883_);
lean_ctor_set(v_reuseFailAlloc_888_, 2, v_zetaDeltaFVarIds_876_);
lean_ctor_set(v_reuseFailAlloc_888_, 3, v_postponed_877_);
lean_ctor_set(v_reuseFailAlloc_888_, 4, v_diag_878_);
v___x_885_ = v_reuseFailAlloc_888_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
lean_object* v___x_886_; uint8_t v_tag_887_; 
v___x_886_ = lean_st_ref_put(v___y_855_, v___x_885_);
v_tag_887_ = 0;
struct lean_results_1 _res = {v___x_882_, v_tag_887_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg___boxed(lean_object* v_env_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_){
_start:
{
lean_object* v_res_899_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg(v_env_895_, v___y_896_, v___y_897_);
v_res_899_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_899_, 0, _res.v0);
}
lean_dec(v___y_897_);
lean_dec(v___y_896_);
return v_res_899_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___redArg(lean_object* v_env_900_, lean_object* v_x_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_){
_start:
{
lean_object* v___x_907_; lean_object* v_env_908_; lean_object* v_a_910_; lean_object* v___y_914_; uint8_t v___y_915_; lean_object* v___x_916_; 
v___x_907_ = lean_st_ref_get(v___y_905_);
v_env_908_ = lean_ctor_get(v___x_907_, 0);
lean_inc_ref(v_env_908_);
lean_dec(v___x_907_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg(v_env_900_, v___y_903_, v___y_905_);
v___y_914_ = _res.v0;
v___y_915_ = _res.v1;
}
lean_dec(v___y_914_);
lean_inc(v___y_905_);
lean_inc_ref(v___y_904_);
lean_inc(v___y_903_);
lean_inc_ref(v___y_902_);
v___x_916_ = lean_apply_5(v_x_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_, lean_box(0));
if (lean_ptr_tag(v___x_916_) == 0)
{
lean_object* v_a_917_; lean_object* v___y_918_; uint8_t v___y_919_; uint8_t v_tag_920_; 
v_a_917_ = lean_ctor_get(v___x_916_, 0);
lean_inc(v_a_917_);
lean_dec_ref_known(v___x_916_, 1);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg(v_env_908_, v___y_903_, v___y_905_);
v___y_918_ = _res.v0;
v___y_919_ = _res.v1;
}
lean_dec(v___y_918_);
v_tag_920_ = 0;
struct lean_results_1 _res = {v_a_917_, v_tag_920_};
return _res;
}
else
{
lean_object* v_a_921_; 
v_a_921_ = lean_ctor_get(v___x_916_, 0);
lean_inc(v_a_921_);
lean_dec_ref_known(v___x_916_, 1);
v_a_910_ = v_a_921_;
goto v___jp_909_;
}
v___jp_909_:
{
lean_object* v___y_911_; uint8_t v___y_912_; uint8_t v_tag_913_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg(v_env_908_, v___y_903_, v___y_905_);
v___y_911_ = _res.v0;
v___y_912_ = _res.v1;
}
lean_dec(v___y_911_);
v_tag_913_ = 1;
struct lean_results_1 _res = {v_a_910_, v_tag_913_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___redArg___boxed(lean_object* v_env_922_, lean_object* v_x_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_){
_start:
{
lean_object* v_res_929_; 
{
struct lean_results_1 _res = l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___redArg(v_env_922_, v_x_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_);
v_res_929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_929_, 0, _res.v0);
}
lean_dec(v___y_927_);
lean_dec_ref(v___y_926_);
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
return v_res_929_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExprCore___redArg(lean_object* v_value_930_, lean_object* v_checkType_931_, uint8_t v_safety_932_, uint8_t v_checkMeta_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_){
_start:
{
lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___f_941_; lean_object* v___x_942_; lean_object* v_env_943_; lean_object* v___x_944_; 
v___x_939_ = lean_box(v_checkMeta_933_);
v___x_940_ = lean_box(v_safety_932_);
v___f_941_ = lean_alloc_closure((void*)(l_Lean_Meta_evalExprCore___redArg___lam__0___boxed), 9, 4);
lean_closure_set(v___f_941_, 0, v___x_939_);
lean_closure_set(v___f_941_, 1, v_checkType_931_);
lean_closure_set(v___f_941_, 2, v___x_940_);
lean_closure_set(v___f_941_, 3, v_value_930_);
v___x_942_ = lean_st_ref_get(v_a_937_);
v_env_943_ = lean_ctor_get(v___x_942_, 0);
lean_inc_ref(v_env_943_);
lean_dec(v___x_942_);
v___x_944_ = l_Lean_Environment_unlockAsync(v_env_943_);
return l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___redArg(v___x_944_, v___f_941_, v_a_934_, v_a_935_, v_a_936_, v_a_937_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg___boxed(lean_object* v_value_947_, lean_object* v_checkType_948_, lean_object* v_safety_949_, lean_object* v_checkMeta_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_){
_start:
{
uint8_t v_safety_boxed_956_; uint8_t v_checkMeta_boxed_957_; lean_object* v_res_958_; 
v_safety_boxed_956_ = lean_unbox(v_safety_949_);
v_checkMeta_boxed_957_ = lean_unbox(v_checkMeta_950_);
{
struct lean_results_1 _res = l_Lean_Meta_evalExprCore___redArg(v_value_947_, v_checkType_948_, v_safety_boxed_956_, v_checkMeta_boxed_957_, v_a_951_, v_a_952_, v_a_953_, v_a_954_);
v_res_958_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_958_, 0, _res.v0);
}
lean_dec(v_a_954_);
lean_dec_ref(v_a_953_);
lean_dec(v_a_952_);
lean_dec_ref(v_a_951_);
return v_res_958_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExprCore(lean_object* v_00_u03b1_959_, lean_object* v_value_960_, lean_object* v_checkType_961_, uint8_t v_safety_962_, uint8_t v_checkMeta_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_){
_start:
{
return l_Lean_Meta_evalExprCore___redArg(v_value_960_, v_checkType_961_, v_safety_962_, v_checkMeta_963_, v_a_964_, v_a_965_, v_a_966_, v_a_967_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___boxed(lean_object* v_00_u03b1_971_, lean_object* v_value_972_, lean_object* v_checkType_973_, lean_object* v_safety_974_, lean_object* v_checkMeta_975_, lean_object* v_a_976_, lean_object* v_a_977_, lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_){
_start:
{
uint8_t v_safety_boxed_981_; uint8_t v_checkMeta_boxed_982_; lean_object* v_res_983_; 
v_safety_boxed_981_ = lean_unbox(v_safety_974_);
v_checkMeta_boxed_982_ = lean_unbox(v_checkMeta_975_);
{
struct lean_results_1 _res = l_Lean_Meta_evalExprCore(v_00_u03b1_971_, v_value_972_, v_checkType_973_, v_safety_boxed_981_, v_checkMeta_boxed_982_, v_a_976_, v_a_977_, v_a_978_, v_a_979_);
v_res_983_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_983_, 0, _res.v0);
}
lean_dec(v_a_979_);
lean_dec_ref(v_a_978_);
lean_dec(v_a_977_);
lean_dec_ref(v_a_976_);
return v_res_983_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1(lean_object* v_00_u03b2_984_){
_start:
{
lean_object* v___x_985_; 
v___x_985_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2);
return v___x_985_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1___redArg(){
_start:
{
lean_object* v___x_987_; 
v___x_987_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2);
return v___x_987_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1___redArg___boxed(lean_object* v___dummy_988_){
_start:
{
lean_object* v_res_989_; 
v_res_989_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1___redArg();
return v_res_989_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1(lean_object* v_00_u03b2_990_){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2);
return v___x_991_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4(lean_object* v_00_u03b1_992_, lean_object* v_constName_993_, uint8_t v_checkMeta_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_){
_start:
{
return l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___redArg(v_constName_993_, v_checkMeta_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_);
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___boxed(lean_object* v_00_u03b1_1002_, lean_object* v_constName_1003_, lean_object* v_checkMeta_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_){
_start:
{
uint8_t v_checkMeta_boxed_1010_; lean_object* v_res_1011_; 
v_checkMeta_boxed_1010_ = lean_unbox(v_checkMeta_1004_);
{
struct lean_results_1 _res = l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4(v_00_u03b1_1002_, v_constName_1003_, v_checkMeta_boxed_1010_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_);
v_res_1011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1011_, 0, _res.v0);
}
lean_dec(v___y_1008_);
lean_dec_ref(v___y_1007_);
lean_dec(v___y_1006_);
lean_dec_ref(v___y_1005_);
return v_res_1011_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6(lean_object* v_00_u03b1_1012_, lean_object* v_msg_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(v_msg_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___boxed(lean_object* v_00_u03b1_1021_, lean_object* v_msg_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_){
_start:
{
lean_object* v_res_1028_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6(v_00_u03b1_1021_, v_msg_1022_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_);
v_res_1028_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1028_, 0, _res.v0);
}
lean_dec(v___y_1026_);
lean_dec_ref(v___y_1025_);
lean_dec(v___y_1024_);
lean_dec_ref(v___y_1023_);
return v_res_1028_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8(lean_object* v_00_u03b1_1029_, lean_object* v_env_1030_, lean_object* v_x_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_){
_start:
{
return l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___redArg(v_env_1030_, v_x_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_);
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___boxed(lean_object* v_00_u03b1_1039_, lean_object* v_env_1040_, lean_object* v_x_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_){
_start:
{
lean_object* v_res_1047_; 
{
struct lean_results_1 _res = l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8(v_00_u03b1_1039_, v_env_1040_, v_x_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_);
v_res_1047_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1047_, 0, _res.v0);
}
lean_dec(v___y_1045_);
lean_dec_ref(v___y_1044_);
lean_dec(v___y_1043_);
lean_dec_ref(v___y_1042_);
return v_res_1047_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5(lean_object* v_00_u03b1_1048_, lean_object* v_x_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_){
_start:
{
return l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___redArg(v_x_1049_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_);
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___boxed(lean_object* v_00_u03b1_1057_, lean_object* v_x_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
lean_object* v_res_1064_; 
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5(v_00_u03b1_1057_, v_x_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_);
v_res_1064_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1064_, 0, _res.v0);
}
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
lean_dec(v___y_1060_);
lean_dec_ref(v___y_1059_);
return v_res_1064_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8(lean_object* v_00_u03b1_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_){
_start:
{
return l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___boxed(lean_object* v_00_u03b1_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_){
_start:
{
lean_object* v_res_1079_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8(v_00_u03b1_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_);
v_res_1079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1079_, 0, _res.v0);
}
lean_dec(v___y_1077_);
lean_dec_ref(v___y_1076_);
lean_dec(v___y_1075_);
lean_dec_ref(v___y_1074_);
return v_res_1079_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6(lean_object* v_00_u03b1_1080_, lean_object* v_constName_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
return l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg(v_constName_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1089_, lean_object* v_constName_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_){
_start:
{
lean_object* v_res_1096_; 
{
struct lean_results_1 _res = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6(v_00_u03b1_1089_, v_constName_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_);
v_res_1096_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1096_, 0, _res.v0);
}
lean_dec(v___y_1094_);
lean_dec_ref(v___y_1093_);
lean_dec(v___y_1092_);
lean_dec_ref(v___y_1091_);
return v_res_1096_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13(lean_object* v_env_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
return l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg(v_env_1097_, v___y_1099_, v___y_1101_);
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___boxed(lean_object* v_env_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_){
_start:
{
lean_object* v_res_1111_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13(v_env_1105_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_);
v_res_1111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1111_, 0, _res.v0);
}
lean_dec(v___y_1109_);
lean_dec_ref(v___y_1108_);
lean_dec(v___y_1107_);
lean_dec_ref(v___y_1106_);
return v_res_1111_;
}
}
static lean_object* _init_l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___x_1113_ = ((lean_object*)(l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__0));
v___x_1114_ = l_Lean_stringToMessageData(v___x_1113_);
return v___x_1114_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExpr_x27___redArg___lam__0(lean_object* v_typeName_1115_, lean_object* v_type_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_){
_start:
{
lean_object* v___y_1122_; uint8_t v___y_1123_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_type_1116_, v___y_1117_, v___y_1118_, v___y_1119_, v___y_1120_);
v___y_1122_ = _res.v0;
v___y_1123_ = _res.v1;
}
if (v___y_1123_ == 0)
{
uint8_t v___x_1124_; 
v___x_1124_ = l_Lean_Expr_isConstOf(v___y_1122_, v_typeName_1115_);
if (v___x_1124_ == 0)
{
lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1125_ = lean_obj_once(&l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__1, &l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__1);
v___x_1126_ = l_Lean_indentExpr(v___y_1122_);
v___x_1127_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1127_, 0, v___x_1125_);
lean_ctor_set(v___x_1127_, 1, v___x_1126_);
return l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(v___x_1127_, v___y_1117_, v___y_1118_, v___y_1119_, v___y_1120_);
}
else
{
lean_object* v___x_1130_; uint8_t v_tag_1131_; 
lean_dec(v___y_1122_);
v___x_1130_ = lean_box(0);
v_tag_1131_ = 0;
struct lean_results_1 _res = {v___x_1130_, v_tag_1131_};
return _res;
}
}
else
{
uint8_t v_tag_1132_; 
v_tag_1132_ = 1;
struct lean_results_1 _res = {v___y_1122_, v_tag_1132_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___redArg___lam__0___boxed(lean_object* v_typeName_1133_, lean_object* v_type_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_){
_start:
{
lean_object* v_res_1140_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalExpr_x27___redArg___lam__0(v_typeName_1133_, v_type_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_);
v_res_1140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1140_, 0, _res.v0);
}
lean_dec(v___y_1138_);
lean_dec_ref(v___y_1137_);
lean_dec(v___y_1136_);
lean_dec_ref(v___y_1135_);
lean_dec(v_typeName_1133_);
return v_res_1140_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExpr_x27___redArg(lean_object* v_typeName_1141_, lean_object* v_value_1142_, uint8_t v_safety_1143_, uint8_t v_checkMeta_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_){
_start:
{
lean_object* v___f_1150_; 
v___f_1150_ = lean_alloc_closure((void*)(l_Lean_Meta_evalExpr_x27___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1150_, 0, v_typeName_1141_);
return l_Lean_Meta_evalExprCore___redArg(v_value_1142_, v___f_1150_, v_safety_1143_, v_checkMeta_1144_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___redArg___boxed(lean_object* v_typeName_1153_, lean_object* v_value_1154_, lean_object* v_safety_1155_, lean_object* v_checkMeta_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_, lean_object* v_a_1160_, lean_object* v_a_1161_){
_start:
{
uint8_t v_safety_boxed_1162_; uint8_t v_checkMeta_boxed_1163_; lean_object* v_res_1164_; 
v_safety_boxed_1162_ = lean_unbox(v_safety_1155_);
v_checkMeta_boxed_1163_ = lean_unbox(v_checkMeta_1156_);
{
struct lean_results_1 _res = l_Lean_Meta_evalExpr_x27___redArg(v_typeName_1153_, v_value_1154_, v_safety_boxed_1162_, v_checkMeta_boxed_1163_, v_a_1157_, v_a_1158_, v_a_1159_, v_a_1160_);
v_res_1164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1164_, 0, _res.v0);
}
lean_dec(v_a_1160_);
lean_dec_ref(v_a_1159_);
lean_dec(v_a_1158_);
lean_dec_ref(v_a_1157_);
return v_res_1164_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExpr_x27(lean_object* v_00_u03b1_1165_, lean_object* v_typeName_1166_, lean_object* v_value_1167_, uint8_t v_safety_1168_, uint8_t v_checkMeta_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_){
_start:
{
return l_Lean_Meta_evalExpr_x27___redArg(v_typeName_1166_, v_value_1167_, v_safety_1168_, v_checkMeta_1169_, v_a_1170_, v_a_1171_, v_a_1172_, v_a_1173_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___boxed(lean_object* v_00_u03b1_1177_, lean_object* v_typeName_1178_, lean_object* v_value_1179_, lean_object* v_safety_1180_, lean_object* v_checkMeta_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_){
_start:
{
uint8_t v_safety_boxed_1187_; uint8_t v_checkMeta_boxed_1188_; lean_object* v_res_1189_; 
v_safety_boxed_1187_ = lean_unbox(v_safety_1180_);
v_checkMeta_boxed_1188_ = lean_unbox(v_checkMeta_1181_);
{
struct lean_results_1 _res = l_Lean_Meta_evalExpr_x27(v_00_u03b1_1177_, v_typeName_1178_, v_value_1179_, v_safety_boxed_1187_, v_checkMeta_boxed_1188_, v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_);
v_res_1189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1189_, 0, _res.v0);
}
lean_dec(v_a_1185_);
lean_dec_ref(v_a_1184_);
lean_dec(v_a_1183_);
lean_dec_ref(v_a_1182_);
return v_res_1189_;
}
}
static lean_object* _init_l_Lean_Meta_evalExpr___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1193_; lean_object* v___x_1194_; 
v___x_1193_ = ((lean_object*)(l_Lean_Meta_evalExpr___redArg___lam__0___closed__1));
v___x_1194_ = l_Lean_stringToMessageData(v___x_1193_);
return v___x_1194_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExpr___redArg___lam__0(lean_object* v_expectedType_1195_, lean_object* v_type_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_){
_start:
{
lean_object* v___y_1202_; uint8_t v___y_1203_; 
lean_inc_ref(v_expectedType_1195_);
lean_inc_ref(v_type_1196_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_type_1196_, v_expectedType_1195_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_);
v___y_1202_ = _res.v0;
v___y_1203_ = _res.v1;
}
if (v___y_1203_ == 0)
{
uint8_t v___x_1204_; 
v___x_1204_ = lean_unbox(v___y_1202_);
lean_dec(v___y_1202_);
if (v___x_1204_ == 0)
{
lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___y_1207_; uint8_t v___y_1208_; 
v___x_1205_ = lean_box(0);
v___x_1206_ = ((lean_object*)(l_Lean_Meta_evalExpr___redArg___lam__0___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_mkHasTypeButIsExpectedMsg___redArg(v_type_1196_, v_expectedType_1195_, v___x_1205_, v___x_1206_, v___y_1197_);
v___y_1207_ = _res.v0;
v___y_1208_ = _res.v1;
}
if (v___y_1208_ == 0)
{
lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1209_ = lean_obj_once(&l_Lean_Meta_evalExpr___redArg___lam__0___closed__2, &l_Lean_Meta_evalExpr___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExpr___redArg___lam__0___closed__2);
v___x_1210_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1209_);
lean_ctor_set(v___x_1210_, 1, v___y_1207_);
return l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(v___x_1210_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_);
}
else
{
uint8_t v_tag_1213_; 
v_tag_1213_ = 1;
struct lean_results_1 _res = {v___y_1207_, v_tag_1213_};
return _res;
}
}
else
{
lean_object* v___x_1214_; uint8_t v_tag_1215_; 
lean_dec_ref(v_type_1196_);
lean_dec_ref(v_expectedType_1195_);
v___x_1214_ = lean_box(0);
v_tag_1215_ = 0;
struct lean_results_1 _res = {v___x_1214_, v_tag_1215_};
return _res;
}
}
else
{
uint8_t v_tag_1216_; 
lean_dec_ref(v_type_1196_);
lean_dec_ref(v_expectedType_1195_);
v_tag_1216_ = 1;
struct lean_results_1 _res = {v___y_1202_, v_tag_1216_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___redArg___lam__0___boxed(lean_object* v_expectedType_1217_, lean_object* v_type_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_){
_start:
{
lean_object* v_res_1224_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalExpr___redArg___lam__0(v_expectedType_1217_, v_type_1218_, v___y_1219_, v___y_1220_, v___y_1221_, v___y_1222_);
v_res_1224_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1224_, 0, _res.v0);
}
lean_dec(v___y_1222_);
lean_dec_ref(v___y_1221_);
lean_dec(v___y_1220_);
lean_dec_ref(v___y_1219_);
return v_res_1224_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExpr___redArg(lean_object* v_expectedType_1225_, lean_object* v_value_1226_, uint8_t v_safety_1227_, uint8_t v_checkMeta_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_){
_start:
{
lean_object* v___f_1234_; 
v___f_1234_ = lean_alloc_closure((void*)(l_Lean_Meta_evalExpr___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1234_, 0, v_expectedType_1225_);
return l_Lean_Meta_evalExprCore___redArg(v_value_1226_, v___f_1234_, v_safety_1227_, v_checkMeta_1228_, v_a_1229_, v_a_1230_, v_a_1231_, v_a_1232_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___redArg___boxed(lean_object* v_expectedType_1237_, lean_object* v_value_1238_, lean_object* v_safety_1239_, lean_object* v_checkMeta_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_){
_start:
{
uint8_t v_safety_boxed_1246_; uint8_t v_checkMeta_boxed_1247_; lean_object* v_res_1248_; 
v_safety_boxed_1246_ = lean_unbox(v_safety_1239_);
v_checkMeta_boxed_1247_ = lean_unbox(v_checkMeta_1240_);
{
struct lean_results_1 _res = l_Lean_Meta_evalExpr___redArg(v_expectedType_1237_, v_value_1238_, v_safety_boxed_1246_, v_checkMeta_boxed_1247_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_);
v_res_1248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1248_, 0, _res.v0);
}
lean_dec(v_a_1244_);
lean_dec_ref(v_a_1243_);
lean_dec(v_a_1242_);
lean_dec_ref(v_a_1241_);
return v_res_1248_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_evalExpr(lean_object* v_00_u03b1_1249_, lean_object* v_expectedType_1250_, lean_object* v_value_1251_, uint8_t v_safety_1252_, uint8_t v_checkMeta_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_){
_start:
{
return l_Lean_Meta_evalExpr___redArg(v_expectedType_1250_, v_value_1251_, v_safety_1252_, v_checkMeta_1253_, v_a_1254_, v_a_1255_, v_a_1256_, v_a_1257_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___boxed(lean_object* v_00_u03b1_1261_, lean_object* v_expectedType_1262_, lean_object* v_value_1263_, lean_object* v_safety_1264_, lean_object* v_checkMeta_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_){
_start:
{
uint8_t v_safety_boxed_1271_; uint8_t v_checkMeta_boxed_1272_; lean_object* v_res_1273_; 
v_safety_boxed_1271_ = lean_unbox(v_safety_1264_);
v_checkMeta_boxed_1272_ = lean_unbox(v_checkMeta_1265_);
{
struct lean_results_1 _res = l_Lean_Meta_evalExpr(v_00_u03b1_1261_, v_expectedType_1262_, v_value_1263_, v_safety_boxed_1271_, v_checkMeta_boxed_1272_, v_a_1266_, v_a_1267_, v_a_1268_, v_a_1269_);
v_res_1273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1273_, 0, _res.v0);
}
lean_dec(v_a_1269_);
lean_dec_ref(v_a_1268_);
lean_dec(v_a_1267_);
lean_dec_ref(v_a_1266_);
return v_res_1273_;
}
}
lean_object* runtime_initialize_Lean_AddDecl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Check(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_CollectLevelParams(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_Options(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Eval(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectLevelParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Eval(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_AddDecl(uint8_t builtin);
lean_object* initialize_Lean_Meta_Check(uint8_t builtin);
lean_object* initialize_Lean_Util_CollectLevelParams(uint8_t builtin);
lean_object* initialize_Lean_Compiler_Options(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Eval(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_CollectLevelParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Eval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Eval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Eval(builtin);
}
#ifdef __cplusplus
}
#endif
