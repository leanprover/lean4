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
lean_object* l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_addAndCompile(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
uint8_t lean_has_compile_error(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_Environment_evalConst___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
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
lean_object* l_Lean_traceBlock___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_async;
lean_object* l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkPrivateName(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateMVarsCore(lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkHasTypeButIsExpectedMsg___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__6___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Cannot evaluate `"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__0 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__1;
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "`: code generation is disabled by `meta.restrict`"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__2 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_evalExprCore_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_evalExprCore_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4_spec__7___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4_spec__7___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4_spec__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4_spec__7___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4_spec__7___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4_spec__7___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4_spec__7(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3;
static const lean_string_object l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "compiler env"};
static const lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4_value;
static const lean_string_object l_Lean_Meta_evalExprCore___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_tmp"};
static const lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__5_value;
static const lean_ctor_object l_Lean_Meta_evalExprCore___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(156, 26, 231, 16, 169, 5, 155, 241)}};
static const lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__6 = (const lean_object*)&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__6_value;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__7;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__8;
static const lean_array_object l_Lean_Meta_evalExprCore___redArg___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__9 = (const lean_object*)&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__9_value;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__10;
static const lean_string_object l_Lean_Meta_evalExprCore___redArg___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "failed to evaluate expression, it contains metavariables"};
static const lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__11 = (const lean_object*)&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__11_value;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__12;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__13;
static lean_once_cell_t l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14;
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "unexpected type at evalExpr"};
static const lean_object* l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_evalExpr___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_evalExpr___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_evalExpr___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_Meta_evalExpr___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "unexpected type at `evalExpr` "};
static const lean_object* l_Lean_Meta_evalExpr___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_evalExpr___redArg___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_Meta_evalExpr___redArg___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_evalExpr___redArg___lam__0___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = l_Lean_Expr_hasMVar(v_e_1_);
if (v___x_4_ == 0)
{
lean_object* v___x_5_; 
v___x_5_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5_, 0, v_e_1_);
return v___x_5_;
}
else
{
lean_object* v___x_6_; lean_object* v_mctx_7_; lean_object* v___x_8_; lean_object* v_fst_9_; lean_object* v_snd_10_; lean_object* v___x_11_; lean_object* v_cache_12_; lean_object* v_zetaDeltaFVarIds_13_; lean_object* v_postponed_14_; lean_object* v_diag_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_24_; 
v___x_6_ = lean_st_ref_get(v___y_2_);
v_mctx_7_ = lean_ctor_get(v___x_6_, 0);
lean_inc_ref(v_mctx_7_);
lean_dec(v___x_6_);
v___x_8_ = l_Lean_instantiateMVarsCore(v_mctx_7_, v_e_1_);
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
lean_object* v___x_21_; lean_object* v___x_22_; 
v___x_21_ = lean_st_ref_put(v___y_2_, v___x_20_);
v___x_22_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_22_, 0, v_fst_9_);
return v___x_22_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
v_res_29_ = l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg(v_e_26_, v___y_27_);
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg(v_e_30_, v___y_32_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___boxed(lean_object* v_e_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0(v_e_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
lean_dec(v___y_41_);
lean_dec_ref(v___y_40_);
lean_dec(v___y_39_);
lean_dec_ref(v___y_38_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__2(lean_object* v_opts_44_, lean_object* v_opt_45_){
_start:
{
lean_object* v_name_46_; lean_object* v_defValue_47_; lean_object* v_map_48_; lean_object* v___x_49_; 
v_name_46_ = lean_ctor_get(v_opt_45_, 0);
v_defValue_47_ = lean_ctor_get(v_opt_45_, 1);
v_map_48_ = lean_ctor_get(v_opts_44_, 0);
v___x_49_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_48_, v_name_46_);
if (lean_obj_tag(v___x_49_) == 0)
{
lean_inc(v_defValue_47_);
return v_defValue_47_;
}
else
{
lean_object* v_val_50_; 
v_val_50_ = lean_ctor_get(v___x_49_, 0);
lean_inc(v_val_50_);
lean_dec_ref_known(v___x_49_, 1);
if (lean_obj_tag(v_val_50_) == 3)
{
lean_object* v_v_51_; 
v_v_51_ = lean_ctor_get(v_val_50_, 0);
lean_inc(v_v_51_);
lean_dec_ref_known(v_val_50_, 1);
return v_v_51_;
}
else
{
lean_dec(v_val_50_);
lean_inc(v_defValue_47_);
return v_defValue_47_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__2___boxed(lean_object* v_opts_52_, lean_object* v_opt_53_){
_start:
{
lean_object* v_res_54_; 
v_res_54_ = l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__2(v_opts_52_, v_opt_53_);
lean_dec_ref(v_opt_53_);
lean_dec_ref(v_opts_52_);
return v_res_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5_spec__9(lean_object* v_msgData_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_){
_start:
{
lean_object* v___x_61_; lean_object* v_env_62_; uint8_t v___x_63_; lean_object* v_env_64_; lean_object* v___x_65_; lean_object* v_toCold_66_; lean_object* v_mctx_67_; lean_object* v_lctx_68_; lean_object* v_options_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_61_ = lean_st_ref_get(v___y_59_);
v_env_62_ = lean_ctor_get(v___x_61_, 0);
lean_inc_ref(v_env_62_);
lean_dec(v___x_61_);
v___x_63_ = 0;
v_env_64_ = l_Lean_Environment_setRecordingDeps(v_env_62_, v___x_63_);
v___x_65_ = lean_st_ref_get(v___y_57_);
v_toCold_66_ = lean_ctor_get(v___y_58_, 0);
v_mctx_67_ = lean_ctor_get(v___x_65_, 0);
lean_inc_ref(v_mctx_67_);
lean_dec(v___x_65_);
v_lctx_68_ = lean_ctor_get(v___y_56_, 2);
v_options_69_ = lean_ctor_get(v_toCold_66_, 2);
lean_inc_ref(v_options_69_);
lean_inc_ref(v_lctx_68_);
v___x_70_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_70_, 0, v_env_64_);
lean_ctor_set(v___x_70_, 1, v_mctx_67_);
lean_ctor_set(v___x_70_, 2, v_lctx_68_);
lean_ctor_set(v___x_70_, 3, v_options_69_);
v___x_71_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_71_, 0, v___x_70_);
lean_ctor_set(v___x_71_, 1, v_msgData_55_);
v___x_72_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_72_, 0, v___x_71_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5_spec__9___boxed(lean_object* v_msgData_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_){
_start:
{
lean_object* v_res_79_; 
v_res_79_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5_spec__9(v_msgData_73_, v___y_74_, v___y_75_, v___y_76_, v___y_77_);
lean_dec(v___y_77_);
lean_dec_ref(v___y_76_);
lean_dec(v___y_75_);
lean_dec_ref(v___y_74_);
return v_res_79_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5___redArg(lean_object* v_msg_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_){
_start:
{
lean_object* v_ref_86_; lean_object* v___x_87_; lean_object* v_a_88_; lean_object* v___x_90_; uint8_t v_isShared_91_; uint8_t v_isSharedCheck_96_; 
v_ref_86_ = lean_ctor_get(v___y_83_, 2);
v___x_87_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5_spec__9(v_msg_80_, v___y_81_, v___y_82_, v___y_83_, v___y_84_);
v_a_88_ = lean_ctor_get(v___x_87_, 0);
v_isSharedCheck_96_ = !lean_is_exclusive(v___x_87_);
if (v_isSharedCheck_96_ == 0)
{
v___x_90_ = v___x_87_;
v_isShared_91_ = v_isSharedCheck_96_;
goto v_resetjp_89_;
}
else
{
lean_inc(v_a_88_);
lean_dec(v___x_87_);
v___x_90_ = lean_box(0);
v_isShared_91_ = v_isSharedCheck_96_;
goto v_resetjp_89_;
}
v_resetjp_89_:
{
lean_object* v___x_92_; lean_object* v___x_94_; 
lean_inc(v_ref_86_);
v___x_92_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_92_, 0, v_ref_86_);
lean_ctor_set(v___x_92_, 1, v_a_88_);
if (v_isShared_91_ == 0)
{
lean_ctor_set_tag(v___x_90_, 1);
lean_ctor_set(v___x_90_, 0, v___x_92_);
v___x_94_ = v___x_90_;
goto v_reusejp_93_;
}
else
{
lean_object* v_reuseFailAlloc_95_; 
v_reuseFailAlloc_95_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_95_, 0, v___x_92_);
v___x_94_ = v_reuseFailAlloc_95_;
goto v_reusejp_93_;
}
v_reusejp_93_:
{
return v___x_94_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5___redArg___boxed(lean_object* v_msg_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_){
_start:
{
lean_object* v_res_103_; 
v_res_103_ = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5___redArg(v_msg_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_);
lean_dec(v___y_101_);
lean_dec_ref(v___y_100_);
lean_dec(v___y_99_);
lean_dec_ref(v___y_98_);
return v_res_103_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; 
v___x_104_ = lean_box(0);
v___x_105_ = l_Lean_Elab_abortCommandExceptionId;
v___x_106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_106_, 0, v___x_105_);
lean_ctor_set(v___x_106_, 1, v___x_104_);
return v___x_106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7___redArg(){
_start:
{
lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_108_ = lean_obj_once(&l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7___redArg___closed__0, &l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7___redArg___closed__0);
v___x_109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_109_, 0, v___x_108_);
return v___x_109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7___redArg___boxed(lean_object* v___y_110_){
_start:
{
lean_object* v_res_111_; 
v_res_111_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7___redArg();
return v_res_111_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__6(lean_object* v_opts_112_, lean_object* v_opt_113_){
_start:
{
lean_object* v_name_114_; lean_object* v_defValue_115_; lean_object* v_map_116_; lean_object* v___x_117_; 
v_name_114_ = lean_ctor_get(v_opt_113_, 0);
v_defValue_115_ = lean_ctor_get(v_opt_113_, 1);
v_map_116_ = lean_ctor_get(v_opts_112_, 0);
v___x_117_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_116_, v_name_114_);
if (lean_obj_tag(v___x_117_) == 0)
{
uint8_t v___x_118_; 
v___x_118_ = lean_unbox(v_defValue_115_);
return v___x_118_;
}
else
{
lean_object* v_val_119_; 
v_val_119_ = lean_ctor_get(v___x_117_, 0);
lean_inc(v_val_119_);
lean_dec_ref_known(v___x_117_, 1);
if (lean_obj_tag(v_val_119_) == 1)
{
uint8_t v_v_120_; 
v_v_120_ = lean_ctor_get_uint8(v_val_119_, 0);
lean_dec_ref_known(v_val_119_, 0);
return v_v_120_;
}
else
{
uint8_t v___x_121_; 
lean_dec(v_val_119_);
v___x_121_ = lean_unbox(v_defValue_115_);
return v___x_121_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__6___boxed(lean_object* v_opts_122_, lean_object* v_opt_123_){
_start:
{
uint8_t v_res_124_; lean_object* v_r_125_; 
v_res_124_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__6(v_opts_122_, v_opt_123_);
lean_dec_ref(v_opt_123_);
lean_dec_ref(v_opts_122_);
v_r_125_ = lean_box(v_res_124_);
return v_r_125_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_127_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__0));
v___x_128_ = l_Lean_stringToMessageData(v___x_127_);
return v___x_128_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_130_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__2));
v___x_131_ = l_Lean_stringToMessageData(v___x_130_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg(lean_object* v_constName_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_){
_start:
{
lean_object* v___x_138_; lean_object* v___x_139_; uint8_t v___x_140_; 
v___x_138_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_135_);
v___x_139_ = l_Lean_meta_restrict;
v___x_140_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__6(v___x_138_, v___x_139_);
lean_dec_ref(v___x_138_);
if (v___x_140_ == 0)
{
lean_object* v___x_141_; 
lean_dec(v_constName_132_);
v___x_141_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7___redArg();
return v___x_141_;
}
else
{
lean_object* v___x_142_; uint8_t v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v_a_149_; lean_object* v___x_151_; uint8_t v_isShared_152_; uint8_t v_isSharedCheck_156_; 
v___x_142_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__1, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__1_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__1);
v___x_143_ = 0;
v___x_144_ = l_Lean_MessageData_ofConstName(v_constName_132_, v___x_143_);
v___x_145_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_145_, 0, v___x_142_);
lean_ctor_set(v___x_145_, 1, v___x_144_);
v___x_146_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__3, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__3_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___closed__3);
v___x_147_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_147_, 0, v___x_145_);
lean_ctor_set(v___x_147_, 1, v___x_146_);
v___x_148_ = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5___redArg(v___x_147_, v___y_133_, v___y_134_, v___y_135_, v___y_136_);
v_a_149_ = lean_ctor_get(v___x_148_, 0);
v_isSharedCheck_156_ = !lean_is_exclusive(v___x_148_);
if (v_isSharedCheck_156_ == 0)
{
v___x_151_ = v___x_148_;
v_isShared_152_ = v_isSharedCheck_156_;
goto v_resetjp_150_;
}
else
{
lean_inc(v_a_149_);
lean_dec(v___x_148_);
v___x_151_ = lean_box(0);
v_isShared_152_ = v_isSharedCheck_156_;
goto v_resetjp_150_;
}
v_resetjp_150_:
{
lean_object* v___x_154_; 
if (v_isShared_152_ == 0)
{
v___x_154_ = v___x_151_;
goto v_reusejp_153_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v_a_149_);
v___x_154_ = v_reuseFailAlloc_155_;
goto v_reusejp_153_;
}
v_reusejp_153_:
{
return v___x_154_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg___boxed(lean_object* v_constName_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_){
_start:
{
lean_object* v_res_163_; 
v_res_163_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg(v_constName_157_, v___y_158_, v___y_159_, v___y_160_, v___y_161_);
lean_dec(v___y_161_);
lean_dec_ref(v___y_160_);
lean_dec(v___y_159_);
lean_dec_ref(v___y_158_);
return v_res_163_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__4___redArg(lean_object* v_x_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_){
_start:
{
if (lean_obj_tag(v_x_164_) == 0)
{
lean_object* v_a_170_; lean_object* v___x_171_; lean_object* v___x_172_; 
v_a_170_ = lean_ctor_get(v_x_164_, 0);
lean_inc(v_a_170_);
lean_dec_ref_known(v_x_164_, 1);
v___x_171_ = l_Lean_stringToMessageData(v_a_170_);
v___x_172_ = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5___redArg(v___x_171_, v___y_165_, v___y_166_, v___y_167_, v___y_168_);
return v___x_172_;
}
else
{
lean_object* v_a_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_180_; 
v_a_173_ = lean_ctor_get(v_x_164_, 0);
v_isSharedCheck_180_ = !lean_is_exclusive(v_x_164_);
if (v_isSharedCheck_180_ == 0)
{
v___x_175_ = v_x_164_;
v_isShared_176_ = v_isSharedCheck_180_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_a_173_);
lean_dec(v_x_164_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_180_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
lean_object* v___x_178_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set_tag(v___x_175_, 0);
v___x_178_ = v___x_175_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v_a_173_);
v___x_178_ = v_reuseFailAlloc_179_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
return v___x_178_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__4___redArg___boxed(lean_object* v_x_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_){
_start:
{
lean_object* v_res_187_; 
v_res_187_ = l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__4___redArg(v_x_181_, v___y_182_, v___y_183_, v___y_184_, v___y_185_);
lean_dec(v___y_185_);
lean_dec_ref(v___y_184_);
lean_dec(v___y_183_);
lean_dec_ref(v___y_182_);
return v_res_187_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3___redArg(lean_object* v_constName_188_, uint8_t v_checkMeta_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_){
_start:
{
lean_object* v___x_195_; lean_object* v_env_196_; uint8_t v___x_197_; 
v___x_195_ = lean_st_ref_get(v___y_193_);
v_env_196_ = lean_ctor_get(v___x_195_, 0);
lean_inc_ref(v_env_196_);
lean_dec(v___x_195_);
lean_inc(v_constName_188_);
v___x_197_ = lean_has_compile_error(v_env_196_, v_constName_188_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; lean_object* v_env_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_198_ = lean_st_ref_get(v___y_193_);
v_env_199_ = lean_ctor_get(v___x_198_, 0);
lean_inc_ref(v_env_199_);
lean_dec(v___x_198_);
v___x_200_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_192_);
v___x_201_ = l_Lean_Environment_evalConst___redArg(v_env_199_, v___x_200_, v_constName_188_, v_checkMeta_189_);
lean_dec(v_constName_188_);
lean_dec_ref(v___x_200_);
lean_dec_ref(v_env_199_);
v___x_202_ = l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__4___redArg(v___x_201_, v___y_190_, v___y_191_, v___y_192_, v___y_193_);
return v___x_202_;
}
else
{
lean_object* v___x_203_; 
lean_inc(v_constName_188_);
v___x_203_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg(v_constName_188_, v___y_190_, v___y_191_, v___y_192_, v___y_193_);
if (lean_obj_tag(v___x_203_) == 0)
{
lean_object* v___x_204_; lean_object* v_env_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; 
lean_dec_ref_known(v___x_203_, 1);
v___x_204_ = lean_st_ref_get(v___y_193_);
v_env_205_ = lean_ctor_get(v___x_204_, 0);
lean_inc_ref(v_env_205_);
lean_dec(v___x_204_);
v___x_206_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_192_);
v___x_207_ = l_Lean_Environment_evalConst___redArg(v_env_205_, v___x_206_, v_constName_188_, v_checkMeta_189_);
lean_dec(v_constName_188_);
lean_dec_ref(v___x_206_);
lean_dec_ref(v_env_205_);
v___x_208_ = l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__4___redArg(v___x_207_, v___y_190_, v___y_191_, v___y_192_, v___y_193_);
return v___x_208_;
}
else
{
lean_object* v_a_209_; lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_216_; 
lean_dec(v_constName_188_);
v_a_209_ = lean_ctor_get(v___x_203_, 0);
v_isSharedCheck_216_ = !lean_is_exclusive(v___x_203_);
if (v_isSharedCheck_216_ == 0)
{
v___x_211_ = v___x_203_;
v_isShared_212_ = v_isSharedCheck_216_;
goto v_resetjp_210_;
}
else
{
lean_inc(v_a_209_);
lean_dec(v___x_203_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_216_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
lean_object* v___x_214_; 
if (v_isShared_212_ == 0)
{
v___x_214_ = v___x_211_;
goto v_reusejp_213_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v_a_209_);
v___x_214_ = v_reuseFailAlloc_215_;
goto v_reusejp_213_;
}
v_reusejp_213_:
{
return v___x_214_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3___redArg___boxed(lean_object* v_constName_217_, lean_object* v_checkMeta_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_){
_start:
{
uint8_t v_checkMeta_boxed_224_; lean_object* v_res_225_; 
v_checkMeta_boxed_224_ = lean_unbox(v_checkMeta_218_);
v_res_225_ = l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3___redArg(v_constName_217_, v_checkMeta_boxed_224_, v___y_219_, v___y_220_, v___y_221_, v___y_222_);
lean_dec(v___y_222_);
lean_dec_ref(v___y_221_);
lean_dec(v___y_220_);
lean_dec_ref(v___y_219_);
return v_res_225_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_evalExprCore_spec__6(lean_object* v___x_226_, lean_object* v___x_227_, lean_object* v_as_228_, size_t v_i_229_, size_t v_stop_230_){
_start:
{
uint8_t v___x_235_; 
v___x_235_ = lean_usize_dec_eq(v_i_229_, v_stop_230_);
if (v___x_235_ == 0)
{
lean_object* v___x_236_; uint8_t v___x_237_; 
v___x_236_ = lean_array_uget_borrowed(v_as_228_, v_i_229_);
v___x_237_ = l_Lean_Environment_isImportedConst(v___x_226_, v___x_236_);
if (v___x_237_ == 0)
{
lean_object* v___x_238_; uint8_t v___x_239_; 
v___x_238_ = lean_unsigned_to_nat(0u);
v___x_239_ = lean_nat_dec_lt(v___x_238_, v___x_227_);
if (v___x_239_ == 0)
{
goto v___jp_231_;
}
else
{
return v___x_239_;
}
}
else
{
goto v___jp_231_;
}
}
else
{
uint8_t v___x_240_; 
v___x_240_ = 0;
return v___x_240_;
}
v___jp_231_:
{
size_t v___x_232_; size_t v___x_233_; 
v___x_232_ = ((size_t)1ULL);
v___x_233_ = lean_usize_add(v_i_229_, v___x_232_);
v_i_229_ = v___x_233_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_evalExprCore_spec__6___boxed(lean_object* v___x_241_, lean_object* v___x_242_, lean_object* v_as_243_, lean_object* v_i_244_, lean_object* v_stop_245_){
_start:
{
size_t v_i_boxed_246_; size_t v_stop_boxed_247_; uint8_t v_res_248_; lean_object* v_r_249_; 
v_i_boxed_246_ = lean_unbox_usize(v_i_244_);
lean_dec(v_i_244_);
v_stop_boxed_247_ = lean_unbox_usize(v_stop_245_);
lean_dec(v_stop_245_);
v_res_248_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_evalExprCore_spec__6(v___x_241_, v___x_242_, v_as_243_, v_i_boxed_246_, v_stop_boxed_247_);
lean_dec_ref(v_as_243_);
lean_dec(v___x_242_);
lean_dec_ref(v___x_241_);
v_r_249_ = lean_box(v_res_248_);
return v_r_249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4_spec__7(lean_object* v_o_253_, lean_object* v_k_254_, uint8_t v_v_255_){
_start:
{
lean_object* v_map_256_; uint8_t v_hasTrace_257_; lean_object* v___x_259_; uint8_t v_isShared_260_; uint8_t v_isSharedCheck_271_; 
v_map_256_ = lean_ctor_get(v_o_253_, 0);
v_hasTrace_257_ = lean_ctor_get_uint8(v_o_253_, sizeof(void*)*1);
v_isSharedCheck_271_ = !lean_is_exclusive(v_o_253_);
if (v_isSharedCheck_271_ == 0)
{
v___x_259_ = v_o_253_;
v_isShared_260_ = v_isSharedCheck_271_;
goto v_resetjp_258_;
}
else
{
lean_inc(v_map_256_);
lean_dec(v_o_253_);
v___x_259_ = lean_box(0);
v_isShared_260_ = v_isSharedCheck_271_;
goto v_resetjp_258_;
}
v_resetjp_258_:
{
lean_object* v___x_261_; lean_object* v___x_262_; 
v___x_261_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_261_, 0, v_v_255_);
lean_inc(v_k_254_);
v___x_262_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_254_, v___x_261_, v_map_256_);
if (v_hasTrace_257_ == 0)
{
lean_object* v___x_263_; uint8_t v___x_264_; lean_object* v___x_266_; 
v___x_263_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4_spec__7___closed__1));
v___x_264_ = l_Lean_Name_isPrefixOf(v___x_263_, v_k_254_);
lean_dec(v_k_254_);
if (v_isShared_260_ == 0)
{
lean_ctor_set(v___x_259_, 0, v___x_262_);
v___x_266_ = v___x_259_;
goto v_reusejp_265_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v___x_262_);
v___x_266_ = v_reuseFailAlloc_267_;
goto v_reusejp_265_;
}
v_reusejp_265_:
{
lean_ctor_set_uint8(v___x_266_, sizeof(void*)*1, v___x_264_);
return v___x_266_;
}
}
else
{
lean_object* v___x_269_; 
lean_dec(v_k_254_);
if (v_isShared_260_ == 0)
{
lean_ctor_set(v___x_259_, 0, v___x_262_);
v___x_269_ = v___x_259_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_270_; 
v_reuseFailAlloc_270_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_270_, 0, v___x_262_);
lean_ctor_set_uint8(v_reuseFailAlloc_270_, sizeof(void*)*1, v_hasTrace_257_);
v___x_269_ = v_reuseFailAlloc_270_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
return v___x_269_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4_spec__7___boxed(lean_object* v_o_272_, lean_object* v_k_273_, lean_object* v_v_274_){
_start:
{
uint8_t v_v_boxed_275_; lean_object* v_res_276_; 
v_v_boxed_275_ = lean_unbox(v_v_274_);
v_res_276_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4_spec__7(v_o_272_, v_k_273_, v_v_boxed_275_);
return v_res_276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4(lean_object* v_opts_277_, lean_object* v_opt_278_, uint8_t v_val_279_){
_start:
{
lean_object* v_name_280_; lean_object* v___x_281_; 
v_name_280_ = lean_ctor_get(v_opt_278_, 0);
lean_inc(v_name_280_);
lean_dec_ref(v_opt_278_);
v___x_281_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4_spec__7(v_opts_277_, v_name_280_, v_val_279_);
return v___x_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4___boxed(lean_object* v_opts_282_, lean_object* v_opt_283_, lean_object* v_val_284_){
_start:
{
uint8_t v_val_boxed_285_; lean_object* v_res_286_; 
v_val_boxed_285_ = lean_unbox(v_val_284_);
v_res_286_ = l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4(v_opts_282_, v_opt_283_, v_val_boxed_285_);
return v_res_286_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_287_; 
v___x_287_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_287_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_288_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0);
v___x_289_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_289_, 0, v___x_288_);
return v___x_289_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg(){
_start:
{
lean_object* v___x_291_; 
v___x_291_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__1);
return v___x_291_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___boxed(lean_object* v___dummy_292_){
_start:
{
lean_object* v_res_293_; 
v_res_293_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg();
return v_res_293_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_294_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0);
v___x_295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_295_, 0, v___x_294_);
return v___x_295_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_296_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0);
v___x_297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_297_, 0, v___x_296_);
lean_ctor_set(v___x_297_, 1, v___x_296_);
return v___x_297_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_298_; 
v___x_298_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg();
return v___x_298_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_299_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0);
v___x_300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_300_, 0, v___x_299_);
lean_ctor_set(v___x_300_, 1, v___x_299_);
return v___x_300_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__7(void){
_start:
{
lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; 
v___x_305_ = lean_box(0);
v___x_306_ = lean_unsigned_to_nat(16u);
v___x_307_ = lean_mk_array(v___x_306_, v___x_305_);
return v___x_307_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__8(void){
_start:
{
lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_308_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__7, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__7_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__7);
v___x_309_ = lean_unsigned_to_nat(0u);
v___x_310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_310_, 0, v___x_309_);
lean_ctor_set(v___x_310_, 1, v___x_308_);
return v___x_310_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__10(void){
_start:
{
lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_313_ = ((lean_object*)(l_Lean_Meta_evalExprCore___redArg___lam__0___closed__9));
v___x_314_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__8, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__8_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__8);
v___x_315_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_315_, 0, v___x_314_);
lean_ctor_set(v___x_315_, 1, v___x_314_);
lean_ctor_set(v___x_315_, 2, v___x_313_);
return v___x_315_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__12(void){
_start:
{
lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_317_ = ((lean_object*)(l_Lean_Meta_evalExprCore___redArg___lam__0___closed__11));
v___x_318_ = l_Lean_stringToMessageData(v___x_317_);
return v___x_318_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__13(void){
_start:
{
lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_319_ = lean_unsigned_to_nat(0u);
v___x_320_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0);
v___x_321_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_321_, 0, v___x_320_);
lean_ctor_set(v___x_321_, 1, v___x_320_);
lean_ctor_set(v___x_321_, 2, v___x_319_);
return v___x_321_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14(void){
_start:
{
lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_322_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__13, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__13_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__13);
v___x_323_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3);
v___x_324_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0);
v___x_325_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2);
v___x_326_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_326_, 0, v___x_325_);
lean_ctor_set(v___x_326_, 1, v___x_324_);
lean_ctor_set(v___x_326_, 2, v___x_323_);
lean_ctor_set(v___x_326_, 3, v___x_324_);
lean_ctor_set(v___x_326_, 4, v___x_324_);
lean_ctor_set(v___x_326_, 5, v___x_324_);
lean_ctor_set(v___x_326_, 6, v___x_322_);
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0(uint8_t v_checkMeta_327_, lean_object* v_checkType_328_, uint8_t v_safety_329_, lean_object* v_value_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_){
_start:
{
uint8_t v___y_337_; uint16_t v___y_338_; lean_object* v___y_339_; lean_object* v___y_340_; lean_object* v___y_341_; lean_object* v___y_342_; lean_object* v___y_343_; lean_object* v___y_344_; uint8_t v___y_345_; lean_object* v___y_346_; lean_object* v___y_347_; uint8_t v___y_392_; lean_object* v___y_393_; uint8_t v___y_394_; lean_object* v___y_395_; lean_object* v___y_396_; lean_object* v___y_397_; uint8_t v___y_398_; uint16_t v___y_399_; lean_object* v___y_400_; lean_object* v___y_401_; lean_object* v___y_402_; lean_object* v___y_403_; lean_object* v___y_404_; lean_object* v___y_426_; uint8_t v___y_427_; lean_object* v___y_428_; lean_object* v___y_429_; lean_object* v___y_430_; uint8_t v___y_431_; uint16_t v___y_432_; lean_object* v___y_433_; uint8_t v___y_434_; lean_object* v___y_435_; lean_object* v___y_436_; lean_object* v___y_437_; lean_object* v___y_438_; uint8_t v___y_439_; lean_object* v___y_441_; uint8_t v___y_442_; lean_object* v___y_443_; lean_object* v___y_444_; lean_object* v___y_445_; lean_object* v___y_446_; lean_object* v___y_447_; lean_object* v___y_448_; uint8_t v___y_449_; lean_object* v___y_450_; lean_object* v___y_451_; lean_object* v___y_461_; uint8_t v___y_462_; lean_object* v___y_463_; lean_object* v___y_464_; lean_object* v___y_465_; uint16_t v___y_466_; lean_object* v___y_467_; lean_object* v___y_468_; lean_object* v___y_469_; uint8_t v___y_470_; lean_object* v___y_471_; lean_object* v___y_472_; lean_object* v___y_510_; uint8_t v___y_511_; lean_object* v___y_512_; lean_object* v___y_513_; lean_object* v___y_514_; lean_object* v___y_515_; lean_object* v___y_516_; uint8_t v___y_517_; uint8_t v___y_518_; lean_object* v___y_519_; lean_object* v___y_520_; uint16_t v___y_521_; lean_object* v___y_522_; uint8_t v___y_544_; lean_object* v___y_545_; uint8_t v___y_546_; lean_object* v___y_547_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v___y_550_; lean_object* v___y_551_; uint8_t v___y_552_; lean_object* v___y_553_; lean_object* v___y_554_; uint16_t v___y_555_; lean_object* v___y_556_; uint8_t v___y_557_; lean_object* v___y_559_; uint8_t v___y_560_; lean_object* v___y_561_; lean_object* v___y_562_; lean_object* v___y_563_; lean_object* v___y_564_; lean_object* v___y_565_; lean_object* v___y_566_; lean_object* v___y_567_; uint8_t v___y_568_; lean_object* v___y_569_; lean_object* v___y_579_; lean_object* v___y_580_; uint16_t v___y_581_; uint8_t v___y_582_; lean_object* v___y_583_; lean_object* v___y_584_; lean_object* v___y_585_; lean_object* v___y_586_; uint8_t v___y_587_; lean_object* v___y_588_; lean_object* v___y_589_; lean_object* v___y_628_; uint8_t v___y_629_; uint8_t v___y_630_; lean_object* v___y_631_; lean_object* v___y_632_; lean_object* v___y_633_; uint8_t v___y_634_; lean_object* v___y_635_; lean_object* v___y_636_; uint16_t v___y_637_; lean_object* v___y_638_; lean_object* v___y_639_; lean_object* v___y_661_; uint8_t v___y_662_; uint8_t v___y_663_; lean_object* v___y_664_; lean_object* v___y_665_; lean_object* v___y_666_; uint8_t v___y_667_; lean_object* v___y_668_; lean_object* v___y_669_; uint16_t v___y_670_; lean_object* v___y_671_; lean_object* v___y_672_; uint8_t v___y_673_; lean_object* v___y_675_; uint8_t v___y_676_; lean_object* v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___y_680_; lean_object* v___y_681_; uint8_t v___y_682_; lean_object* v___y_683_; lean_object* v___y_684_; lean_object* v___y_694_; lean_object* v___y_695_; lean_object* v___y_696_; lean_object* v___y_697_; lean_object* v___y_698_; lean_object* v___y_699_; lean_object* v___y_700_; lean_object* v___y_701_; lean_object* v___y_702_; lean_object* v_nextMacroScope_833_; lean_object* v_ngen_834_; lean_object* v_auxDeclNGen_835_; lean_object* v_traceState_836_; lean_object* v_recordedDeps_837_; lean_object* v_messages_838_; lean_object* v_infoState_839_; lean_object* v_snapshotTasks_840_; lean_object* v___y_841_; lean_object* v___x_860_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; uint8_t v___x_877_; 
v___x_860_ = lean_st_ref_get(v___y_334_);
lean_inc_ref(v_value_330_);
v___x_874_ = l_Lean_Expr_getUsedConstants(v_value_330_);
v___x_875_ = lean_unsigned_to_nat(0u);
v___x_876_ = lean_array_get_size(v___x_874_);
v___x_877_ = lean_nat_dec_lt(v___x_875_, v___x_876_);
if (v___x_877_ == 0)
{
lean_dec_ref(v___x_874_);
lean_dec(v___x_860_);
goto v___jp_861_;
}
else
{
if (v___x_877_ == 0)
{
lean_dec_ref(v___x_874_);
lean_dec(v___x_860_);
goto v___jp_861_;
}
else
{
lean_object* v_env_878_; size_t v___x_879_; size_t v___x_880_; uint8_t v___x_881_; 
v_env_878_ = lean_ctor_get(v___x_860_, 0);
lean_inc_ref(v_env_878_);
lean_dec(v___x_860_);
v___x_879_ = ((size_t)0ULL);
v___x_880_ = lean_usize_of_nat(v___x_876_);
v___x_881_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_evalExprCore_spec__6(v_env_878_, v___x_876_, v___x_874_, v___x_879_, v___x_880_);
lean_dec_ref(v___x_874_);
lean_dec_ref(v_env_878_);
if (v___x_881_ == 0)
{
goto v___jp_861_;
}
else
{
goto v___jp_789_;
}
}
}
v___jp_336_:
{
lean_object* v_toCold_348_; lean_object* v_currRecDepth_349_; lean_object* v_ref_350_; uint8_t v_suppressElabErrors_351_; uint8_t v_checkDeprecated_352_; uint8_t v_isRecordingDeps_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_390_; 
v_toCold_348_ = lean_ctor_get(v___y_346_, 0);
v_currRecDepth_349_ = lean_ctor_get(v___y_346_, 1);
v_ref_350_ = lean_ctor_get(v___y_346_, 2);
v_suppressElabErrors_351_ = lean_ctor_get_uint8(v___y_346_, sizeof(void*)*3 + 2);
v_checkDeprecated_352_ = lean_ctor_get_uint8(v___y_346_, sizeof(void*)*3 + 3);
v_isRecordingDeps_353_ = lean_ctor_get_uint8(v___y_346_, sizeof(void*)*3 + 4);
v_isSharedCheck_390_ = !lean_is_exclusive(v___y_346_);
if (v_isSharedCheck_390_ == 0)
{
v___x_355_ = v___y_346_;
v_isShared_356_ = v_isSharedCheck_390_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_ref_350_);
lean_inc(v_currRecDepth_349_);
lean_inc(v_toCold_348_);
lean_dec(v___y_346_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_390_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v_fileName_357_; lean_object* v_fileMap_358_; lean_object* v_currNamespace_359_; lean_object* v_openDecls_360_; lean_object* v_initHeartbeats_361_; lean_object* v_maxHeartbeats_362_; lean_object* v_quotContext_363_; lean_object* v_currMacroScope_364_; lean_object* v_cancelTk_x3f_365_; lean_object* v_inheritedTraceOptions_366_; lean_object* v___x_368_; uint8_t v_isShared_369_; uint8_t v_isSharedCheck_387_; 
v_fileName_357_ = lean_ctor_get(v_toCold_348_, 0);
v_fileMap_358_ = lean_ctor_get(v_toCold_348_, 1);
v_currNamespace_359_ = lean_ctor_get(v_toCold_348_, 4);
v_openDecls_360_ = lean_ctor_get(v_toCold_348_, 5);
v_initHeartbeats_361_ = lean_ctor_get(v_toCold_348_, 6);
v_maxHeartbeats_362_ = lean_ctor_get(v_toCold_348_, 7);
v_quotContext_363_ = lean_ctor_get(v_toCold_348_, 8);
v_currMacroScope_364_ = lean_ctor_get(v_toCold_348_, 9);
v_cancelTk_x3f_365_ = lean_ctor_get(v_toCold_348_, 10);
v_inheritedTraceOptions_366_ = lean_ctor_get(v_toCold_348_, 11);
v_isSharedCheck_387_ = !lean_is_exclusive(v_toCold_348_);
if (v_isSharedCheck_387_ == 0)
{
lean_object* v_unused_388_; lean_object* v_unused_389_; 
v_unused_388_ = lean_ctor_get(v_toCold_348_, 3);
lean_dec(v_unused_388_);
v_unused_389_ = lean_ctor_get(v_toCold_348_, 2);
lean_dec(v_unused_389_);
v___x_368_ = v_toCold_348_;
v_isShared_369_ = v_isSharedCheck_387_;
goto v_resetjp_367_;
}
else
{
lean_inc(v_inheritedTraceOptions_366_);
lean_inc(v_cancelTk_x3f_365_);
lean_inc(v_currMacroScope_364_);
lean_inc(v_quotContext_363_);
lean_inc(v_maxHeartbeats_362_);
lean_inc(v_initHeartbeats_361_);
lean_inc(v_openDecls_360_);
lean_inc(v_currNamespace_359_);
lean_inc(v_fileMap_358_);
lean_inc(v_fileName_357_);
lean_dec(v_toCold_348_);
v___x_368_ = lean_box(0);
v_isShared_369_ = v_isSharedCheck_387_;
goto v_resetjp_367_;
}
v_resetjp_367_:
{
lean_object* v___x_370_; lean_object* v___x_372_; 
v___x_370_ = l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__2(v___y_342_, v___y_340_);
if (v_isShared_369_ == 0)
{
lean_ctor_set(v___x_368_, 3, v___x_370_);
lean_ctor_set(v___x_368_, 2, v___y_342_);
v___x_372_ = v___x_368_;
goto v_reusejp_371_;
}
else
{
lean_object* v_reuseFailAlloc_386_; 
v_reuseFailAlloc_386_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_386_, 0, v_fileName_357_);
lean_ctor_set(v_reuseFailAlloc_386_, 1, v_fileMap_358_);
lean_ctor_set(v_reuseFailAlloc_386_, 2, v___y_342_);
lean_ctor_set(v_reuseFailAlloc_386_, 3, v___x_370_);
lean_ctor_set(v_reuseFailAlloc_386_, 4, v_currNamespace_359_);
lean_ctor_set(v_reuseFailAlloc_386_, 5, v_openDecls_360_);
lean_ctor_set(v_reuseFailAlloc_386_, 6, v_initHeartbeats_361_);
lean_ctor_set(v_reuseFailAlloc_386_, 7, v_maxHeartbeats_362_);
lean_ctor_set(v_reuseFailAlloc_386_, 8, v_quotContext_363_);
lean_ctor_set(v_reuseFailAlloc_386_, 9, v_currMacroScope_364_);
lean_ctor_set(v_reuseFailAlloc_386_, 10, v_cancelTk_x3f_365_);
lean_ctor_set(v_reuseFailAlloc_386_, 11, v_inheritedTraceOptions_366_);
v___x_372_ = v_reuseFailAlloc_386_;
goto v_reusejp_371_;
}
v_reusejp_371_:
{
lean_object* v___x_374_; 
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 0, v___x_372_);
v___x_374_ = v___x_355_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v___x_372_);
lean_ctor_set(v_reuseFailAlloc_385_, 1, v_currRecDepth_349_);
lean_ctor_set(v_reuseFailAlloc_385_, 2, v_ref_350_);
lean_ctor_set_uint8(v_reuseFailAlloc_385_, sizeof(void*)*3 + 2, v_suppressElabErrors_351_);
lean_ctor_set_uint8(v_reuseFailAlloc_385_, sizeof(void*)*3 + 3, v_checkDeprecated_352_);
lean_ctor_set_uint8(v_reuseFailAlloc_385_, sizeof(void*)*3 + 4, v_isRecordingDeps_353_);
v___x_374_ = v_reuseFailAlloc_385_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
lean_object* v___x_375_; 
lean_ctor_set_uint16(v___x_374_, sizeof(void*)*3, v___y_338_);
v___x_375_ = l_Lean_addAndCompile(v___y_344_, v___y_337_, v___y_345_, v___x_374_, v___y_347_);
if (lean_obj_tag(v___x_375_) == 0)
{
lean_object* v___x_376_; 
lean_dec_ref_known(v___x_375_, 1);
v___x_376_ = l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3___redArg(v___y_341_, v_checkMeta_327_, v___y_339_, v___y_343_, v___x_374_, v___y_347_);
lean_dec(v___y_347_);
lean_dec_ref(v___x_374_);
lean_dec(v___y_343_);
lean_dec_ref(v___y_339_);
return v___x_376_;
}
else
{
lean_object* v_a_377_; lean_object* v___x_379_; uint8_t v_isShared_380_; uint8_t v_isSharedCheck_384_; 
lean_dec_ref(v___x_374_);
lean_dec(v___y_347_);
lean_dec(v___y_343_);
lean_dec(v___y_341_);
lean_dec_ref(v___y_339_);
v_a_377_ = lean_ctor_get(v___x_375_, 0);
v_isSharedCheck_384_ = !lean_is_exclusive(v___x_375_);
if (v_isSharedCheck_384_ == 0)
{
v___x_379_ = v___x_375_;
v_isShared_380_ = v_isSharedCheck_384_;
goto v_resetjp_378_;
}
else
{
lean_inc(v_a_377_);
lean_dec(v___x_375_);
v___x_379_ = lean_box(0);
v_isShared_380_ = v_isSharedCheck_384_;
goto v_resetjp_378_;
}
v_resetjp_378_:
{
lean_object* v___x_382_; 
if (v_isShared_380_ == 0)
{
v___x_382_ = v___x_379_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v_a_377_);
v___x_382_ = v_reuseFailAlloc_383_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
return v___x_382_;
}
}
}
}
}
}
}
}
v___jp_391_:
{
lean_object* v___x_405_; lean_object* v_env_406_; lean_object* v_nextMacroScope_407_; lean_object* v_ngen_408_; lean_object* v_auxDeclNGen_409_; lean_object* v_traceState_410_; lean_object* v_recordedDeps_411_; lean_object* v_messages_412_; lean_object* v_infoState_413_; lean_object* v_snapshotTasks_414_; lean_object* v___x_416_; uint8_t v_isShared_417_; uint8_t v_isSharedCheck_423_; 
v___x_405_ = lean_st_ref_take(v___y_402_);
v_env_406_ = lean_ctor_get(v___x_405_, 0);
v_nextMacroScope_407_ = lean_ctor_get(v___x_405_, 1);
v_ngen_408_ = lean_ctor_get(v___x_405_, 2);
v_auxDeclNGen_409_ = lean_ctor_get(v___x_405_, 3);
v_traceState_410_ = lean_ctor_get(v___x_405_, 4);
v_recordedDeps_411_ = lean_ctor_get(v___x_405_, 6);
v_messages_412_ = lean_ctor_get(v___x_405_, 7);
v_infoState_413_ = lean_ctor_get(v___x_405_, 8);
v_snapshotTasks_414_ = lean_ctor_get(v___x_405_, 9);
v_isSharedCheck_423_ = !lean_is_exclusive(v___x_405_);
if (v_isSharedCheck_423_ == 0)
{
lean_object* v_unused_424_; 
v_unused_424_ = lean_ctor_get(v___x_405_, 5);
lean_dec(v_unused_424_);
v___x_416_ = v___x_405_;
v_isShared_417_ = v_isSharedCheck_423_;
goto v_resetjp_415_;
}
else
{
lean_inc(v_snapshotTasks_414_);
lean_inc(v_infoState_413_);
lean_inc(v_messages_412_);
lean_inc(v_recordedDeps_411_);
lean_inc(v_traceState_410_);
lean_inc(v_auxDeclNGen_409_);
lean_inc(v_ngen_408_);
lean_inc(v_nextMacroScope_407_);
lean_inc(v_env_406_);
lean_dec(v___x_405_);
v___x_416_ = lean_box(0);
v_isShared_417_ = v_isSharedCheck_423_;
goto v_resetjp_415_;
}
v_resetjp_415_:
{
lean_object* v___x_418_; lean_object* v___x_420_; 
v___x_418_ = l_Lean_Kernel_enableDiag(v_env_406_, v___y_392_);
lean_inc_ref(v___y_393_);
if (v_isShared_417_ == 0)
{
lean_ctor_set(v___x_416_, 5, v___y_393_);
lean_ctor_set(v___x_416_, 0, v___x_418_);
v___x_420_ = v___x_416_;
goto v_reusejp_419_;
}
else
{
lean_object* v_reuseFailAlloc_422_; 
v_reuseFailAlloc_422_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_422_, 0, v___x_418_);
lean_ctor_set(v_reuseFailAlloc_422_, 1, v_nextMacroScope_407_);
lean_ctor_set(v_reuseFailAlloc_422_, 2, v_ngen_408_);
lean_ctor_set(v_reuseFailAlloc_422_, 3, v_auxDeclNGen_409_);
lean_ctor_set(v_reuseFailAlloc_422_, 4, v_traceState_410_);
lean_ctor_set(v_reuseFailAlloc_422_, 5, v___y_393_);
lean_ctor_set(v_reuseFailAlloc_422_, 6, v_recordedDeps_411_);
lean_ctor_set(v_reuseFailAlloc_422_, 7, v_messages_412_);
lean_ctor_set(v_reuseFailAlloc_422_, 8, v_infoState_413_);
lean_ctor_set(v_reuseFailAlloc_422_, 9, v_snapshotTasks_414_);
v___x_420_ = v_reuseFailAlloc_422_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
lean_object* v___x_421_; 
v___x_421_ = lean_st_ref_put(v___y_402_, v___x_420_);
v___y_337_ = v___y_394_;
v___y_338_ = v___y_399_;
v___y_339_ = v___y_395_;
v___y_340_ = v___y_400_;
v___y_341_ = v___y_396_;
v___y_342_ = v___y_401_;
v___y_343_ = v___y_403_;
v___y_344_ = v___y_397_;
v___y_345_ = v___y_398_;
v___y_346_ = v___y_404_;
v___y_347_ = v___y_402_;
goto v___jp_336_;
}
}
}
v___jp_425_:
{
if (v___y_439_ == 0)
{
if (v___y_434_ == 0)
{
v___y_337_ = v___y_427_;
v___y_338_ = v___y_432_;
v___y_339_ = v___y_428_;
v___y_340_ = v___y_433_;
v___y_341_ = v___y_429_;
v___y_342_ = v___y_435_;
v___y_343_ = v___y_437_;
v___y_344_ = v___y_430_;
v___y_345_ = v___y_431_;
v___y_346_ = v___y_438_;
v___y_347_ = v___y_436_;
goto v___jp_336_;
}
else
{
v___y_392_ = v___y_439_;
v___y_393_ = v___y_426_;
v___y_394_ = v___y_427_;
v___y_395_ = v___y_428_;
v___y_396_ = v___y_429_;
v___y_397_ = v___y_430_;
v___y_398_ = v___y_431_;
v___y_399_ = v___y_432_;
v___y_400_ = v___y_433_;
v___y_401_ = v___y_435_;
v___y_402_ = v___y_436_;
v___y_403_ = v___y_437_;
v___y_404_ = v___y_438_;
goto v___jp_391_;
}
}
else
{
if (v___y_434_ == 0)
{
v___y_392_ = v___y_439_;
v___y_393_ = v___y_426_;
v___y_394_ = v___y_427_;
v___y_395_ = v___y_428_;
v___y_396_ = v___y_429_;
v___y_397_ = v___y_430_;
v___y_398_ = v___y_431_;
v___y_399_ = v___y_432_;
v___y_400_ = v___y_433_;
v___y_401_ = v___y_435_;
v___y_402_ = v___y_436_;
v___y_403_ = v___y_437_;
v___y_404_ = v___y_438_;
goto v___jp_391_;
}
else
{
v___y_337_ = v___y_427_;
v___y_338_ = v___y_432_;
v___y_339_ = v___y_428_;
v___y_340_ = v___y_433_;
v___y_341_ = v___y_429_;
v___y_342_ = v___y_435_;
v___y_343_ = v___y_437_;
v___y_344_ = v___y_430_;
v___y_345_ = v___y_431_;
v___y_346_ = v___y_438_;
v___y_347_ = v___y_436_;
goto v___jp_336_;
}
}
}
v___jp_440_:
{
uint16_t v___x_452_; lean_object* v___x_453_; lean_object* v_env_454_; uint8_t v___x_455_; uint16_t v___x_456_; uint16_t v___x_457_; uint16_t v___x_458_; uint8_t v___x_459_; 
v___x_452_ = l_Lean_OptionFlags_ofOptions(v___y_451_);
v___x_453_ = lean_st_ref_get(v___y_446_);
v_env_454_ = lean_ctor_get(v___x_453_, 0);
lean_inc_ref(v_env_454_);
lean_dec(v___x_453_);
v___x_455_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_454_);
lean_dec_ref(v_env_454_);
v___x_456_ = 512;
v___x_457_ = lean_uint16_land(v___x_452_, v___x_456_);
v___x_458_ = 0;
v___x_459_ = lean_uint16_dec_eq(v___x_457_, v___x_458_);
if (v___x_459_ == 0)
{
v___y_426_ = v___y_441_;
v___y_427_ = v___y_442_;
v___y_428_ = v___y_443_;
v___y_429_ = v___y_445_;
v___y_430_ = v___y_448_;
v___y_431_ = v___y_449_;
v___y_432_ = v___x_452_;
v___y_433_ = v___y_444_;
v___y_434_ = v___x_455_;
v___y_435_ = v___y_451_;
v___y_436_ = v___y_446_;
v___y_437_ = v___y_447_;
v___y_438_ = v___y_450_;
v___y_439_ = v___y_442_;
goto v___jp_425_;
}
else
{
v___y_426_ = v___y_441_;
v___y_427_ = v___y_442_;
v___y_428_ = v___y_443_;
v___y_429_ = v___y_445_;
v___y_430_ = v___y_448_;
v___y_431_ = v___y_449_;
v___y_432_ = v___x_452_;
v___y_433_ = v___y_444_;
v___y_434_ = v___x_455_;
v___y_435_ = v___y_451_;
v___y_436_ = v___y_446_;
v___y_437_ = v___y_447_;
v___y_438_ = v___y_450_;
v___y_439_ = v___y_449_;
goto v___jp_425_;
}
}
v___jp_460_:
{
lean_object* v_toCold_473_; lean_object* v_currRecDepth_474_; lean_object* v_ref_475_; uint8_t v_suppressElabErrors_476_; uint8_t v_checkDeprecated_477_; uint8_t v_isRecordingDeps_478_; lean_object* v___x_480_; uint8_t v_isShared_481_; uint8_t v_isSharedCheck_508_; 
v_toCold_473_ = lean_ctor_get(v___y_471_, 0);
v_currRecDepth_474_ = lean_ctor_get(v___y_471_, 1);
v_ref_475_ = lean_ctor_get(v___y_471_, 2);
v_suppressElabErrors_476_ = lean_ctor_get_uint8(v___y_471_, sizeof(void*)*3 + 2);
v_checkDeprecated_477_ = lean_ctor_get_uint8(v___y_471_, sizeof(void*)*3 + 3);
v_isRecordingDeps_478_ = lean_ctor_get_uint8(v___y_471_, sizeof(void*)*3 + 4);
v_isSharedCheck_508_ = !lean_is_exclusive(v___y_471_);
if (v_isSharedCheck_508_ == 0)
{
v___x_480_ = v___y_471_;
v_isShared_481_ = v_isSharedCheck_508_;
goto v_resetjp_479_;
}
else
{
lean_inc(v_ref_475_);
lean_inc(v_currRecDepth_474_);
lean_inc(v_toCold_473_);
lean_dec(v___y_471_);
v___x_480_ = lean_box(0);
v_isShared_481_ = v_isSharedCheck_508_;
goto v_resetjp_479_;
}
v_resetjp_479_:
{
lean_object* v_fileName_482_; lean_object* v_fileMap_483_; lean_object* v_currNamespace_484_; lean_object* v_openDecls_485_; lean_object* v_initHeartbeats_486_; lean_object* v_maxHeartbeats_487_; lean_object* v_quotContext_488_; lean_object* v_currMacroScope_489_; lean_object* v_cancelTk_x3f_490_; lean_object* v_inheritedTraceOptions_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_505_; 
v_fileName_482_ = lean_ctor_get(v_toCold_473_, 0);
v_fileMap_483_ = lean_ctor_get(v_toCold_473_, 1);
v_currNamespace_484_ = lean_ctor_get(v_toCold_473_, 4);
v_openDecls_485_ = lean_ctor_get(v_toCold_473_, 5);
v_initHeartbeats_486_ = lean_ctor_get(v_toCold_473_, 6);
v_maxHeartbeats_487_ = lean_ctor_get(v_toCold_473_, 7);
v_quotContext_488_ = lean_ctor_get(v_toCold_473_, 8);
v_currMacroScope_489_ = lean_ctor_get(v_toCold_473_, 9);
v_cancelTk_x3f_490_ = lean_ctor_get(v_toCold_473_, 10);
v_inheritedTraceOptions_491_ = lean_ctor_get(v_toCold_473_, 11);
v_isSharedCheck_505_ = !lean_is_exclusive(v_toCold_473_);
if (v_isSharedCheck_505_ == 0)
{
lean_object* v_unused_506_; lean_object* v_unused_507_; 
v_unused_506_ = lean_ctor_get(v_toCold_473_, 3);
lean_dec(v_unused_506_);
v_unused_507_ = lean_ctor_get(v_toCold_473_, 2);
lean_dec(v_unused_507_);
v___x_493_ = v_toCold_473_;
v_isShared_494_ = v_isSharedCheck_505_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_inheritedTraceOptions_491_);
lean_inc(v_cancelTk_x3f_490_);
lean_inc(v_currMacroScope_489_);
lean_inc(v_quotContext_488_);
lean_inc(v_maxHeartbeats_487_);
lean_inc(v_initHeartbeats_486_);
lean_inc(v_openDecls_485_);
lean_inc(v_currNamespace_484_);
lean_inc(v_fileMap_483_);
lean_inc(v_fileName_482_);
lean_dec(v_toCold_473_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_505_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_495_; lean_object* v___x_497_; 
v___x_495_ = l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__2(v___y_467_, v___y_464_);
lean_inc_ref(v___y_467_);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 3, v___x_495_);
lean_ctor_set(v___x_493_, 2, v___y_467_);
v___x_497_ = v___x_493_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v_fileName_482_);
lean_ctor_set(v_reuseFailAlloc_504_, 1, v_fileMap_483_);
lean_ctor_set(v_reuseFailAlloc_504_, 2, v___y_467_);
lean_ctor_set(v_reuseFailAlloc_504_, 3, v___x_495_);
lean_ctor_set(v_reuseFailAlloc_504_, 4, v_currNamespace_484_);
lean_ctor_set(v_reuseFailAlloc_504_, 5, v_openDecls_485_);
lean_ctor_set(v_reuseFailAlloc_504_, 6, v_initHeartbeats_486_);
lean_ctor_set(v_reuseFailAlloc_504_, 7, v_maxHeartbeats_487_);
lean_ctor_set(v_reuseFailAlloc_504_, 8, v_quotContext_488_);
lean_ctor_set(v_reuseFailAlloc_504_, 9, v_currMacroScope_489_);
lean_ctor_set(v_reuseFailAlloc_504_, 10, v_cancelTk_x3f_490_);
lean_ctor_set(v_reuseFailAlloc_504_, 11, v_inheritedTraceOptions_491_);
v___x_497_ = v_reuseFailAlloc_504_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
lean_object* v___x_499_; 
if (v_isShared_481_ == 0)
{
lean_ctor_set(v___x_480_, 0, v___x_497_);
v___x_499_ = v___x_480_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v___x_497_);
lean_ctor_set(v_reuseFailAlloc_503_, 1, v_currRecDepth_474_);
lean_ctor_set(v_reuseFailAlloc_503_, 2, v_ref_475_);
lean_ctor_set_uint8(v_reuseFailAlloc_503_, sizeof(void*)*3 + 2, v_suppressElabErrors_476_);
lean_ctor_set_uint8(v_reuseFailAlloc_503_, sizeof(void*)*3 + 3, v_checkDeprecated_477_);
lean_ctor_set_uint8(v_reuseFailAlloc_503_, sizeof(void*)*3 + 4, v_isRecordingDeps_478_);
v___x_499_ = v_reuseFailAlloc_503_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
lean_ctor_set_uint16(v___x_499_, sizeof(void*)*3, v___y_466_);
if (v_isRecordingDeps_478_ == 0)
{
lean_object* v___x_500_; lean_object* v___x_501_; 
v___x_500_ = l_Lean_Compiler_compiler_relaxedMetaCheck;
v___x_501_ = l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4(v___y_467_, v___x_500_, v___y_462_);
v___y_441_ = v___y_461_;
v___y_442_ = v___y_462_;
v___y_443_ = v___y_463_;
v___y_444_ = v___y_464_;
v___y_445_ = v___y_465_;
v___y_446_ = v___y_472_;
v___y_447_ = v___y_468_;
v___y_448_ = v___y_469_;
v___y_449_ = v___y_470_;
v___y_450_ = v___x_499_;
v___y_451_ = v___x_501_;
goto v___jp_440_;
}
else
{
lean_object* v___x_502_; 
v___x_502_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v___y_467_);
v___y_441_ = v___y_461_;
v___y_442_ = v___y_462_;
v___y_443_ = v___y_463_;
v___y_444_ = v___y_464_;
v___y_445_ = v___y_465_;
v___y_446_ = v___y_472_;
v___y_447_ = v___y_468_;
v___y_448_ = v___y_469_;
v___y_449_ = v___y_470_;
v___y_450_ = v___x_499_;
v___y_451_ = v___x_502_;
goto v___jp_440_;
}
}
}
}
}
}
v___jp_509_:
{
lean_object* v___x_523_; lean_object* v_env_524_; lean_object* v_nextMacroScope_525_; lean_object* v_ngen_526_; lean_object* v_auxDeclNGen_527_; lean_object* v_traceState_528_; lean_object* v_recordedDeps_529_; lean_object* v_messages_530_; lean_object* v_infoState_531_; lean_object* v_snapshotTasks_532_; lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_541_; 
v___x_523_ = lean_st_ref_take(v___y_519_);
v_env_524_ = lean_ctor_get(v___x_523_, 0);
v_nextMacroScope_525_ = lean_ctor_get(v___x_523_, 1);
v_ngen_526_ = lean_ctor_get(v___x_523_, 2);
v_auxDeclNGen_527_ = lean_ctor_get(v___x_523_, 3);
v_traceState_528_ = lean_ctor_get(v___x_523_, 4);
v_recordedDeps_529_ = lean_ctor_get(v___x_523_, 6);
v_messages_530_ = lean_ctor_get(v___x_523_, 7);
v_infoState_531_ = lean_ctor_get(v___x_523_, 8);
v_snapshotTasks_532_ = lean_ctor_get(v___x_523_, 9);
v_isSharedCheck_541_ = !lean_is_exclusive(v___x_523_);
if (v_isSharedCheck_541_ == 0)
{
lean_object* v_unused_542_; 
v_unused_542_ = lean_ctor_get(v___x_523_, 5);
lean_dec(v_unused_542_);
v___x_534_ = v___x_523_;
v_isShared_535_ = v_isSharedCheck_541_;
goto v_resetjp_533_;
}
else
{
lean_inc(v_snapshotTasks_532_);
lean_inc(v_infoState_531_);
lean_inc(v_messages_530_);
lean_inc(v_recordedDeps_529_);
lean_inc(v_traceState_528_);
lean_inc(v_auxDeclNGen_527_);
lean_inc(v_ngen_526_);
lean_inc(v_nextMacroScope_525_);
lean_inc(v_env_524_);
lean_dec(v___x_523_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_541_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
lean_object* v___x_536_; lean_object* v___x_538_; 
v___x_536_ = l_Lean_Kernel_enableDiag(v_env_524_, v___y_518_);
lean_inc_ref(v___y_510_);
if (v_isShared_535_ == 0)
{
lean_ctor_set(v___x_534_, 5, v___y_510_);
lean_ctor_set(v___x_534_, 0, v___x_536_);
v___x_538_ = v___x_534_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v___x_536_);
lean_ctor_set(v_reuseFailAlloc_540_, 1, v_nextMacroScope_525_);
lean_ctor_set(v_reuseFailAlloc_540_, 2, v_ngen_526_);
lean_ctor_set(v_reuseFailAlloc_540_, 3, v_auxDeclNGen_527_);
lean_ctor_set(v_reuseFailAlloc_540_, 4, v_traceState_528_);
lean_ctor_set(v_reuseFailAlloc_540_, 5, v___y_510_);
lean_ctor_set(v_reuseFailAlloc_540_, 6, v_recordedDeps_529_);
lean_ctor_set(v_reuseFailAlloc_540_, 7, v_messages_530_);
lean_ctor_set(v_reuseFailAlloc_540_, 8, v_infoState_531_);
lean_ctor_set(v_reuseFailAlloc_540_, 9, v_snapshotTasks_532_);
v___x_538_ = v_reuseFailAlloc_540_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
lean_object* v___x_539_; 
v___x_539_ = lean_st_ref_put(v___y_519_, v___x_538_);
v___y_461_ = v___y_510_;
v___y_462_ = v___y_511_;
v___y_463_ = v___y_512_;
v___y_464_ = v___y_520_;
v___y_465_ = v___y_513_;
v___y_466_ = v___y_521_;
v___y_467_ = v___y_514_;
v___y_468_ = v___y_522_;
v___y_469_ = v___y_516_;
v___y_470_ = v___y_517_;
v___y_471_ = v___y_515_;
v___y_472_ = v___y_519_;
goto v___jp_460_;
}
}
}
v___jp_543_:
{
if (v___y_557_ == 0)
{
if (v___y_544_ == 0)
{
v___y_461_ = v___y_545_;
v___y_462_ = v___y_546_;
v___y_463_ = v___y_547_;
v___y_464_ = v___y_554_;
v___y_465_ = v___y_548_;
v___y_466_ = v___y_555_;
v___y_467_ = v___y_549_;
v___y_468_ = v___y_556_;
v___y_469_ = v___y_551_;
v___y_470_ = v___y_552_;
v___y_471_ = v___y_550_;
v___y_472_ = v___y_553_;
goto v___jp_460_;
}
else
{
v___y_510_ = v___y_545_;
v___y_511_ = v___y_546_;
v___y_512_ = v___y_547_;
v___y_513_ = v___y_548_;
v___y_514_ = v___y_549_;
v___y_515_ = v___y_550_;
v___y_516_ = v___y_551_;
v___y_517_ = v___y_552_;
v___y_518_ = v___y_557_;
v___y_519_ = v___y_553_;
v___y_520_ = v___y_554_;
v___y_521_ = v___y_555_;
v___y_522_ = v___y_556_;
goto v___jp_509_;
}
}
else
{
if (v___y_544_ == 0)
{
v___y_510_ = v___y_545_;
v___y_511_ = v___y_546_;
v___y_512_ = v___y_547_;
v___y_513_ = v___y_548_;
v___y_514_ = v___y_549_;
v___y_515_ = v___y_550_;
v___y_516_ = v___y_551_;
v___y_517_ = v___y_552_;
v___y_518_ = v___y_557_;
v___y_519_ = v___y_553_;
v___y_520_ = v___y_554_;
v___y_521_ = v___y_555_;
v___y_522_ = v___y_556_;
goto v___jp_509_;
}
else
{
v___y_461_ = v___y_545_;
v___y_462_ = v___y_546_;
v___y_463_ = v___y_547_;
v___y_464_ = v___y_554_;
v___y_465_ = v___y_548_;
v___y_466_ = v___y_555_;
v___y_467_ = v___y_549_;
v___y_468_ = v___y_556_;
v___y_469_ = v___y_551_;
v___y_470_ = v___y_552_;
v___y_471_ = v___y_550_;
v___y_472_ = v___y_553_;
goto v___jp_460_;
}
}
}
v___jp_558_:
{
uint16_t v___x_570_; lean_object* v___x_571_; lean_object* v_env_572_; uint8_t v___x_573_; uint16_t v___x_574_; uint16_t v___x_575_; uint16_t v___x_576_; uint8_t v___x_577_; 
v___x_570_ = l_Lean_OptionFlags_ofOptions(v___y_569_);
v___x_571_ = lean_st_ref_get(v___y_562_);
v_env_572_ = lean_ctor_get(v___x_571_, 0);
lean_inc_ref(v_env_572_);
lean_dec(v___x_571_);
v___x_573_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_572_);
lean_dec_ref(v_env_572_);
v___x_574_ = 512;
v___x_575_ = lean_uint16_land(v___x_570_, v___x_574_);
v___x_576_ = 0;
v___x_577_ = lean_uint16_dec_eq(v___x_575_, v___x_576_);
if (v___x_577_ == 0)
{
v___y_544_ = v___x_573_;
v___y_545_ = v___y_559_;
v___y_546_ = v___y_560_;
v___y_547_ = v___y_561_;
v___y_548_ = v___y_564_;
v___y_549_ = v___y_569_;
v___y_550_ = v___y_566_;
v___y_551_ = v___y_567_;
v___y_552_ = v___y_568_;
v___y_553_ = v___y_562_;
v___y_554_ = v___y_563_;
v___y_555_ = v___x_570_;
v___y_556_ = v___y_565_;
v___y_557_ = v___y_560_;
goto v___jp_543_;
}
else
{
v___y_544_ = v___x_573_;
v___y_545_ = v___y_559_;
v___y_546_ = v___y_560_;
v___y_547_ = v___y_561_;
v___y_548_ = v___y_564_;
v___y_549_ = v___y_569_;
v___y_550_ = v___y_566_;
v___y_551_ = v___y_567_;
v___y_552_ = v___y_568_;
v___y_553_ = v___y_562_;
v___y_554_ = v___y_563_;
v___y_555_ = v___x_570_;
v___y_556_ = v___y_565_;
v___y_557_ = v___y_568_;
goto v___jp_543_;
}
}
v___jp_578_:
{
lean_object* v_toCold_590_; lean_object* v_currRecDepth_591_; lean_object* v_ref_592_; uint8_t v_suppressElabErrors_593_; uint8_t v_checkDeprecated_594_; uint8_t v_isRecordingDeps_595_; lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_626_; 
v_toCold_590_ = lean_ctor_get(v___y_588_, 0);
v_currRecDepth_591_ = lean_ctor_get(v___y_588_, 1);
v_ref_592_ = lean_ctor_get(v___y_588_, 2);
v_suppressElabErrors_593_ = lean_ctor_get_uint8(v___y_588_, sizeof(void*)*3 + 2);
v_checkDeprecated_594_ = lean_ctor_get_uint8(v___y_588_, sizeof(void*)*3 + 3);
v_isRecordingDeps_595_ = lean_ctor_get_uint8(v___y_588_, sizeof(void*)*3 + 4);
v_isSharedCheck_626_ = !lean_is_exclusive(v___y_588_);
if (v_isSharedCheck_626_ == 0)
{
v___x_597_ = v___y_588_;
v_isShared_598_ = v_isSharedCheck_626_;
goto v_resetjp_596_;
}
else
{
lean_inc(v_ref_592_);
lean_inc(v_currRecDepth_591_);
lean_inc(v_toCold_590_);
lean_dec(v___y_588_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_626_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
lean_object* v_fileName_599_; lean_object* v_fileMap_600_; lean_object* v_currNamespace_601_; lean_object* v_openDecls_602_; lean_object* v_initHeartbeats_603_; lean_object* v_maxHeartbeats_604_; lean_object* v_quotContext_605_; lean_object* v_currMacroScope_606_; lean_object* v_cancelTk_x3f_607_; lean_object* v_inheritedTraceOptions_608_; lean_object* v___x_610_; uint8_t v_isShared_611_; uint8_t v_isSharedCheck_623_; 
v_fileName_599_ = lean_ctor_get(v_toCold_590_, 0);
v_fileMap_600_ = lean_ctor_get(v_toCold_590_, 1);
v_currNamespace_601_ = lean_ctor_get(v_toCold_590_, 4);
v_openDecls_602_ = lean_ctor_get(v_toCold_590_, 5);
v_initHeartbeats_603_ = lean_ctor_get(v_toCold_590_, 6);
v_maxHeartbeats_604_ = lean_ctor_get(v_toCold_590_, 7);
v_quotContext_605_ = lean_ctor_get(v_toCold_590_, 8);
v_currMacroScope_606_ = lean_ctor_get(v_toCold_590_, 9);
v_cancelTk_x3f_607_ = lean_ctor_get(v_toCold_590_, 10);
v_inheritedTraceOptions_608_ = lean_ctor_get(v_toCold_590_, 11);
v_isSharedCheck_623_ = !lean_is_exclusive(v_toCold_590_);
if (v_isSharedCheck_623_ == 0)
{
lean_object* v_unused_624_; lean_object* v_unused_625_; 
v_unused_624_ = lean_ctor_get(v_toCold_590_, 3);
lean_dec(v_unused_624_);
v_unused_625_ = lean_ctor_get(v_toCold_590_, 2);
lean_dec(v_unused_625_);
v___x_610_ = v_toCold_590_;
v_isShared_611_ = v_isSharedCheck_623_;
goto v_resetjp_609_;
}
else
{
lean_inc(v_inheritedTraceOptions_608_);
lean_inc(v_cancelTk_x3f_607_);
lean_inc(v_currMacroScope_606_);
lean_inc(v_quotContext_605_);
lean_inc(v_maxHeartbeats_604_);
lean_inc(v_initHeartbeats_603_);
lean_inc(v_openDecls_602_);
lean_inc(v_currNamespace_601_);
lean_inc(v_fileMap_600_);
lean_inc(v_fileName_599_);
lean_dec(v_toCold_590_);
v___x_610_ = lean_box(0);
v_isShared_611_ = v_isSharedCheck_623_;
goto v_resetjp_609_;
}
v_resetjp_609_:
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_615_; 
v___x_612_ = l_Lean_maxRecDepth;
v___x_613_ = l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__2(v___y_580_, v___x_612_);
lean_inc_ref(v___y_580_);
if (v_isShared_611_ == 0)
{
lean_ctor_set(v___x_610_, 3, v___x_613_);
lean_ctor_set(v___x_610_, 2, v___y_580_);
v___x_615_ = v___x_610_;
goto v_reusejp_614_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_fileName_599_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v_fileMap_600_);
lean_ctor_set(v_reuseFailAlloc_622_, 2, v___y_580_);
lean_ctor_set(v_reuseFailAlloc_622_, 3, v___x_613_);
lean_ctor_set(v_reuseFailAlloc_622_, 4, v_currNamespace_601_);
lean_ctor_set(v_reuseFailAlloc_622_, 5, v_openDecls_602_);
lean_ctor_set(v_reuseFailAlloc_622_, 6, v_initHeartbeats_603_);
lean_ctor_set(v_reuseFailAlloc_622_, 7, v_maxHeartbeats_604_);
lean_ctor_set(v_reuseFailAlloc_622_, 8, v_quotContext_605_);
lean_ctor_set(v_reuseFailAlloc_622_, 9, v_currMacroScope_606_);
lean_ctor_set(v_reuseFailAlloc_622_, 10, v_cancelTk_x3f_607_);
lean_ctor_set(v_reuseFailAlloc_622_, 11, v_inheritedTraceOptions_608_);
v___x_615_ = v_reuseFailAlloc_622_;
goto v_reusejp_614_;
}
v_reusejp_614_:
{
lean_object* v___x_617_; 
if (v_isShared_598_ == 0)
{
lean_ctor_set(v___x_597_, 0, v___x_615_);
v___x_617_ = v___x_597_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v___x_615_);
lean_ctor_set(v_reuseFailAlloc_621_, 1, v_currRecDepth_591_);
lean_ctor_set(v_reuseFailAlloc_621_, 2, v_ref_592_);
lean_ctor_set_uint8(v_reuseFailAlloc_621_, sizeof(void*)*3 + 2, v_suppressElabErrors_593_);
lean_ctor_set_uint8(v_reuseFailAlloc_621_, sizeof(void*)*3 + 3, v_checkDeprecated_594_);
lean_ctor_set_uint8(v_reuseFailAlloc_621_, sizeof(void*)*3 + 4, v_isRecordingDeps_595_);
v___x_617_ = v_reuseFailAlloc_621_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
lean_ctor_set_uint16(v___x_617_, sizeof(void*)*3, v___y_581_);
if (v_isRecordingDeps_595_ == 0)
{
lean_object* v___x_618_; lean_object* v___x_619_; 
v___x_618_ = l_Lean_Compiler_compiler_postponeCompile;
v___x_619_ = l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4(v___y_580_, v___x_618_, v_isRecordingDeps_595_);
v___y_559_ = v___y_579_;
v___y_560_ = v___y_582_;
v___y_561_ = v___y_583_;
v___y_562_ = v___y_589_;
v___y_563_ = v___x_612_;
v___y_564_ = v___y_584_;
v___y_565_ = v___y_585_;
v___y_566_ = v___x_617_;
v___y_567_ = v___y_586_;
v___y_568_ = v___y_587_;
v___y_569_ = v___x_619_;
goto v___jp_558_;
}
else
{
lean_object* v___x_620_; 
v___x_620_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v___y_580_);
v___y_559_ = v___y_579_;
v___y_560_ = v___y_582_;
v___y_561_ = v___y_583_;
v___y_562_ = v___y_589_;
v___y_563_ = v___x_612_;
v___y_564_ = v___y_584_;
v___y_565_ = v___y_585_;
v___y_566_ = v___x_617_;
v___y_567_ = v___y_586_;
v___y_568_ = v___y_587_;
v___y_569_ = v___x_620_;
goto v___jp_558_;
}
}
}
}
}
}
v___jp_627_:
{
lean_object* v___x_640_; lean_object* v_env_641_; lean_object* v_nextMacroScope_642_; lean_object* v_ngen_643_; lean_object* v_auxDeclNGen_644_; lean_object* v_traceState_645_; lean_object* v_recordedDeps_646_; lean_object* v_messages_647_; lean_object* v_infoState_648_; lean_object* v_snapshotTasks_649_; lean_object* v___x_651_; uint8_t v_isShared_652_; uint8_t v_isSharedCheck_658_; 
v___x_640_ = lean_st_ref_take(v___y_638_);
v_env_641_ = lean_ctor_get(v___x_640_, 0);
v_nextMacroScope_642_ = lean_ctor_get(v___x_640_, 1);
v_ngen_643_ = lean_ctor_get(v___x_640_, 2);
v_auxDeclNGen_644_ = lean_ctor_get(v___x_640_, 3);
v_traceState_645_ = lean_ctor_get(v___x_640_, 4);
v_recordedDeps_646_ = lean_ctor_get(v___x_640_, 6);
v_messages_647_ = lean_ctor_get(v___x_640_, 7);
v_infoState_648_ = lean_ctor_get(v___x_640_, 8);
v_snapshotTasks_649_ = lean_ctor_get(v___x_640_, 9);
v_isSharedCheck_658_ = !lean_is_exclusive(v___x_640_);
if (v_isSharedCheck_658_ == 0)
{
lean_object* v_unused_659_; 
v_unused_659_ = lean_ctor_get(v___x_640_, 5);
lean_dec(v_unused_659_);
v___x_651_ = v___x_640_;
v_isShared_652_ = v_isSharedCheck_658_;
goto v_resetjp_650_;
}
else
{
lean_inc(v_snapshotTasks_649_);
lean_inc(v_infoState_648_);
lean_inc(v_messages_647_);
lean_inc(v_recordedDeps_646_);
lean_inc(v_traceState_645_);
lean_inc(v_auxDeclNGen_644_);
lean_inc(v_ngen_643_);
lean_inc(v_nextMacroScope_642_);
lean_inc(v_env_641_);
lean_dec(v___x_640_);
v___x_651_ = lean_box(0);
v_isShared_652_ = v_isSharedCheck_658_;
goto v_resetjp_650_;
}
v_resetjp_650_:
{
lean_object* v___x_653_; lean_object* v___x_655_; 
v___x_653_ = l_Lean_Kernel_enableDiag(v_env_641_, v___y_630_);
lean_inc_ref(v___y_628_);
if (v_isShared_652_ == 0)
{
lean_ctor_set(v___x_651_, 5, v___y_628_);
lean_ctor_set(v___x_651_, 0, v___x_653_);
v___x_655_ = v___x_651_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v___x_653_);
lean_ctor_set(v_reuseFailAlloc_657_, 1, v_nextMacroScope_642_);
lean_ctor_set(v_reuseFailAlloc_657_, 2, v_ngen_643_);
lean_ctor_set(v_reuseFailAlloc_657_, 3, v_auxDeclNGen_644_);
lean_ctor_set(v_reuseFailAlloc_657_, 4, v_traceState_645_);
lean_ctor_set(v_reuseFailAlloc_657_, 5, v___y_628_);
lean_ctor_set(v_reuseFailAlloc_657_, 6, v_recordedDeps_646_);
lean_ctor_set(v_reuseFailAlloc_657_, 7, v_messages_647_);
lean_ctor_set(v_reuseFailAlloc_657_, 8, v_infoState_648_);
lean_ctor_set(v_reuseFailAlloc_657_, 9, v_snapshotTasks_649_);
v___x_655_ = v_reuseFailAlloc_657_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
lean_object* v___x_656_; 
v___x_656_ = lean_st_ref_put(v___y_638_, v___x_655_);
v___y_579_ = v___y_628_;
v___y_580_ = v___y_636_;
v___y_581_ = v___y_637_;
v___y_582_ = v___y_629_;
v___y_583_ = v___y_631_;
v___y_584_ = v___y_632_;
v___y_585_ = v___y_639_;
v___y_586_ = v___y_633_;
v___y_587_ = v___y_634_;
v___y_588_ = v___y_635_;
v___y_589_ = v___y_638_;
goto v___jp_578_;
}
}
}
v___jp_660_:
{
if (v___y_673_ == 0)
{
if (v___y_662_ == 0)
{
v___y_579_ = v___y_661_;
v___y_580_ = v___y_669_;
v___y_581_ = v___y_670_;
v___y_582_ = v___y_663_;
v___y_583_ = v___y_664_;
v___y_584_ = v___y_665_;
v___y_585_ = v___y_672_;
v___y_586_ = v___y_666_;
v___y_587_ = v___y_667_;
v___y_588_ = v___y_668_;
v___y_589_ = v___y_671_;
goto v___jp_578_;
}
else
{
v___y_628_ = v___y_661_;
v___y_629_ = v___y_663_;
v___y_630_ = v___y_673_;
v___y_631_ = v___y_664_;
v___y_632_ = v___y_665_;
v___y_633_ = v___y_666_;
v___y_634_ = v___y_667_;
v___y_635_ = v___y_668_;
v___y_636_ = v___y_669_;
v___y_637_ = v___y_670_;
v___y_638_ = v___y_671_;
v___y_639_ = v___y_672_;
goto v___jp_627_;
}
}
else
{
if (v___y_662_ == 0)
{
v___y_628_ = v___y_661_;
v___y_629_ = v___y_663_;
v___y_630_ = v___y_673_;
v___y_631_ = v___y_664_;
v___y_632_ = v___y_665_;
v___y_633_ = v___y_666_;
v___y_634_ = v___y_667_;
v___y_635_ = v___y_668_;
v___y_636_ = v___y_669_;
v___y_637_ = v___y_670_;
v___y_638_ = v___y_671_;
v___y_639_ = v___y_672_;
goto v___jp_627_;
}
else
{
v___y_579_ = v___y_661_;
v___y_580_ = v___y_669_;
v___y_581_ = v___y_670_;
v___y_582_ = v___y_663_;
v___y_583_ = v___y_664_;
v___y_584_ = v___y_665_;
v___y_585_ = v___y_672_;
v___y_586_ = v___y_666_;
v___y_587_ = v___y_667_;
v___y_588_ = v___y_668_;
v___y_589_ = v___y_671_;
goto v___jp_578_;
}
}
}
v___jp_674_:
{
uint16_t v___x_685_; lean_object* v___x_686_; lean_object* v_env_687_; uint8_t v___x_688_; uint16_t v___x_689_; uint16_t v___x_690_; uint16_t v___x_691_; uint8_t v___x_692_; 
v___x_685_ = l_Lean_OptionFlags_ofOptions(v___y_684_);
v___x_686_ = lean_st_ref_get(v___y_677_);
v_env_687_ = lean_ctor_get(v___x_686_, 0);
lean_inc_ref(v_env_687_);
lean_dec(v___x_686_);
v___x_688_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_687_);
lean_dec_ref(v_env_687_);
v___x_689_ = 512;
v___x_690_ = lean_uint16_land(v___x_685_, v___x_689_);
v___x_691_ = 0;
v___x_692_ = lean_uint16_dec_eq(v___x_690_, v___x_691_);
if (v___x_692_ == 0)
{
v___y_661_ = v___y_675_;
v___y_662_ = v___x_688_;
v___y_663_ = v___y_676_;
v___y_664_ = v___y_678_;
v___y_665_ = v___y_679_;
v___y_666_ = v___y_681_;
v___y_667_ = v___y_682_;
v___y_668_ = v___y_683_;
v___y_669_ = v___y_684_;
v___y_670_ = v___x_685_;
v___y_671_ = v___y_677_;
v___y_672_ = v___y_680_;
v___y_673_ = v___y_676_;
goto v___jp_660_;
}
else
{
v___y_661_ = v___y_675_;
v___y_662_ = v___x_688_;
v___y_663_ = v___y_676_;
v___y_664_ = v___y_678_;
v___y_665_ = v___y_679_;
v___y_666_ = v___y_681_;
v___y_667_ = v___y_682_;
v___y_668_ = v___y_683_;
v___y_669_ = v___y_684_;
v___y_670_ = v___x_685_;
v___y_671_ = v___y_677_;
v___y_672_ = v___y_680_;
v___y_673_ = v___y_682_;
goto v___jp_660_;
}
}
v___jp_693_:
{
lean_object* v___x_703_; 
lean_inc(v___y_702_);
lean_inc_ref(v___y_701_);
lean_inc(v___y_700_);
lean_inc_ref(v___y_699_);
lean_inc_ref(v___y_694_);
v___x_703_ = lean_infer_type(v___y_694_, v___y_699_, v___y_700_, v___y_701_, v___y_702_);
if (lean_obj_tag(v___x_703_) == 0)
{
lean_object* v_a_704_; lean_object* v___x_705_; 
v_a_704_ = lean_ctor_get(v___x_703_, 0);
lean_inc_n(v_a_704_, 2);
lean_dec_ref_known(v___x_703_, 1);
lean_inc(v___y_702_);
lean_inc_ref(v___y_701_);
lean_inc(v___y_700_);
lean_inc_ref(v___y_699_);
v___x_705_ = lean_apply_6(v_checkType_328_, v_a_704_, v___y_699_, v___y_700_, v___y_701_, v___y_702_, lean_box(0));
if (lean_obj_tag(v___x_705_) == 0)
{
lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v_env_713_; lean_object* v_nextMacroScope_714_; lean_object* v_ngen_715_; lean_object* v_auxDeclNGen_716_; lean_object* v_traceState_717_; lean_object* v_recordedDeps_718_; lean_object* v_messages_719_; lean_object* v_infoState_720_; lean_object* v_snapshotTasks_721_; lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_771_; 
lean_dec_ref_known(v___x_705_, 1);
v___x_706_ = lean_array_to_list(v___y_696_);
lean_inc_n(v___y_697_, 2);
v___x_707_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_707_, 0, v___y_697_);
lean_ctor_set(v___x_707_, 1, v___x_706_);
lean_ctor_set(v___x_707_, 2, v_a_704_);
v___x_708_ = lean_box(0);
lean_inc(v___y_698_);
v___x_709_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_709_, 0, v___y_697_);
lean_ctor_set(v___x_709_, 1, v___y_698_);
v___x_710_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_710_, 0, v___x_707_);
lean_ctor_set(v___x_710_, 1, v___y_694_);
lean_ctor_set(v___x_710_, 2, v___x_708_);
lean_ctor_set(v___x_710_, 3, v___x_709_);
lean_ctor_set_uint8(v___x_710_, sizeof(void*)*4, v_safety_329_);
v___x_711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_711_, 0, v___x_710_);
v___x_712_ = lean_st_ref_take(v___y_702_);
v_env_713_ = lean_ctor_get(v___x_712_, 0);
v_nextMacroScope_714_ = lean_ctor_get(v___x_712_, 1);
v_ngen_715_ = lean_ctor_get(v___x_712_, 2);
v_auxDeclNGen_716_ = lean_ctor_get(v___x_712_, 3);
v_traceState_717_ = lean_ctor_get(v___x_712_, 4);
v_recordedDeps_718_ = lean_ctor_get(v___x_712_, 6);
v_messages_719_ = lean_ctor_get(v___x_712_, 7);
v_infoState_720_ = lean_ctor_get(v___x_712_, 8);
v_snapshotTasks_721_ = lean_ctor_get(v___x_712_, 9);
v_isSharedCheck_771_ = !lean_is_exclusive(v___x_712_);
if (v_isSharedCheck_771_ == 0)
{
lean_object* v_unused_772_; 
v_unused_772_ = lean_ctor_get(v___x_712_, 5);
lean_dec(v_unused_772_);
v___x_723_ = v___x_712_;
v_isShared_724_ = v_isSharedCheck_771_;
goto v_resetjp_722_;
}
else
{
lean_inc(v_snapshotTasks_721_);
lean_inc(v_infoState_720_);
lean_inc(v_messages_719_);
lean_inc(v_recordedDeps_718_);
lean_inc(v_traceState_717_);
lean_inc(v_auxDeclNGen_716_);
lean_inc(v_ngen_715_);
lean_inc(v_nextMacroScope_714_);
lean_inc(v_env_713_);
lean_dec(v___x_712_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_771_;
goto v_resetjp_722_;
}
v_resetjp_722_:
{
lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_729_; 
lean_inc(v___y_697_);
v___x_725_ = l_Lean_markMeta(v_env_713_, v___y_697_);
v___x_726_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0);
v___x_727_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1);
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 5, v___x_727_);
lean_ctor_set(v___x_723_, 0, v___x_725_);
v___x_729_ = v___x_723_;
goto v_reusejp_728_;
}
else
{
lean_object* v_reuseFailAlloc_770_; 
v_reuseFailAlloc_770_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_770_, 0, v___x_725_);
lean_ctor_set(v_reuseFailAlloc_770_, 1, v_nextMacroScope_714_);
lean_ctor_set(v_reuseFailAlloc_770_, 2, v_ngen_715_);
lean_ctor_set(v_reuseFailAlloc_770_, 3, v_auxDeclNGen_716_);
lean_ctor_set(v_reuseFailAlloc_770_, 4, v_traceState_717_);
lean_ctor_set(v_reuseFailAlloc_770_, 5, v___x_727_);
lean_ctor_set(v_reuseFailAlloc_770_, 6, v_recordedDeps_718_);
lean_ctor_set(v_reuseFailAlloc_770_, 7, v_messages_719_);
lean_ctor_set(v_reuseFailAlloc_770_, 8, v_infoState_720_);
lean_ctor_set(v_reuseFailAlloc_770_, 9, v_snapshotTasks_721_);
v___x_729_ = v_reuseFailAlloc_770_;
goto v_reusejp_728_;
}
v_reusejp_728_:
{
lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v_mctx_732_; lean_object* v_zetaDeltaFVarIds_733_; lean_object* v_postponed_734_; lean_object* v_diag_735_; lean_object* v___x_737_; uint8_t v_isShared_738_; uint8_t v_isSharedCheck_768_; 
v___x_730_ = lean_st_ref_put(v___y_702_, v___x_729_);
v___x_731_ = lean_st_ref_take(v___y_700_);
v_mctx_732_ = lean_ctor_get(v___x_731_, 0);
v_zetaDeltaFVarIds_733_ = lean_ctor_get(v___x_731_, 2);
v_postponed_734_ = lean_ctor_get(v___x_731_, 3);
v_diag_735_ = lean_ctor_get(v___x_731_, 4);
v_isSharedCheck_768_ = !lean_is_exclusive(v___x_731_);
if (v_isSharedCheck_768_ == 0)
{
lean_object* v_unused_769_; 
v_unused_769_ = lean_ctor_get(v___x_731_, 1);
lean_dec(v_unused_769_);
v___x_737_ = v___x_731_;
v_isShared_738_ = v_isSharedCheck_768_;
goto v_resetjp_736_;
}
else
{
lean_inc(v_diag_735_);
lean_inc(v_postponed_734_);
lean_inc(v_zetaDeltaFVarIds_733_);
lean_inc(v_mctx_732_);
lean_dec(v___x_731_);
v___x_737_ = lean_box(0);
v_isShared_738_ = v_isSharedCheck_768_;
goto v_resetjp_736_;
}
v_resetjp_736_:
{
lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_744_; 
v___x_739_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2);
v___x_740_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3);
v___x_741_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_741_, 0, v___x_726_);
lean_ctor_set(v___x_741_, 1, v___x_726_);
lean_ctor_set(v___x_741_, 2, v___y_695_);
v___x_742_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_742_, 0, v___x_739_);
lean_ctor_set(v___x_742_, 1, v___x_726_);
lean_ctor_set(v___x_742_, 2, v___x_740_);
lean_ctor_set(v___x_742_, 3, v___x_726_);
lean_ctor_set(v___x_742_, 4, v___x_726_);
lean_ctor_set(v___x_742_, 5, v___x_726_);
lean_ctor_set(v___x_742_, 6, v___x_741_);
if (v_isShared_738_ == 0)
{
lean_ctor_set(v___x_737_, 1, v___x_742_);
v___x_744_ = v___x_737_;
goto v_reusejp_743_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v_mctx_732_);
lean_ctor_set(v_reuseFailAlloc_767_, 1, v___x_742_);
lean_ctor_set(v_reuseFailAlloc_767_, 2, v_zetaDeltaFVarIds_733_);
lean_ctor_set(v_reuseFailAlloc_767_, 3, v_postponed_734_);
lean_ctor_set(v_reuseFailAlloc_767_, 4, v_diag_735_);
v___x_744_ = v_reuseFailAlloc_767_;
goto v_reusejp_743_;
}
v_reusejp_743_:
{
lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v_env_747_; lean_object* v_checked_748_; lean_object* v___x_749_; lean_object* v___x_750_; 
v___x_745_ = lean_st_ref_put(v___y_700_, v___x_744_);
v___x_746_ = lean_st_ref_get(v___y_702_);
v_env_747_ = lean_ctor_get(v___x_746_, 0);
lean_inc_ref(v_env_747_);
lean_dec(v___x_746_);
v_checked_748_ = lean_ctor_get(v_env_747_, 2);
lean_inc_ref(v_checked_748_);
lean_dec_ref(v_env_747_);
v___x_749_ = ((lean_object*)(l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4));
v___x_750_ = l_Lean_traceBlock___redArg(v___x_749_, v_checked_748_, v___y_701_, v___y_702_);
if (lean_obj_tag(v___x_750_) == 0)
{
lean_object* v_toCold_751_; uint8_t v_isRecordingDeps_752_; lean_object* v_options_753_; uint8_t v___x_754_; uint8_t v___x_755_; 
lean_dec_ref_known(v___x_750_, 1);
v_toCold_751_ = lean_ctor_get(v___y_701_, 0);
v_isRecordingDeps_752_ = lean_ctor_get_uint8(v___y_701_, sizeof(void*)*3 + 4);
v_options_753_ = lean_ctor_get(v_toCold_751_, 2);
v___x_754_ = 1;
v___x_755_ = 0;
if (v_isRecordingDeps_752_ == 0)
{
lean_object* v___x_756_; lean_object* v___x_757_; 
v___x_756_ = l_Lean_Elab_async;
lean_inc_ref(v_options_753_);
v___x_757_ = l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__4(v_options_753_, v___x_756_, v_isRecordingDeps_752_);
v___y_675_ = v___x_727_;
v___y_676_ = v___x_754_;
v___y_677_ = v___y_702_;
v___y_678_ = v___y_699_;
v___y_679_ = v___y_697_;
v___y_680_ = v___y_700_;
v___y_681_ = v___x_711_;
v___y_682_ = v___x_755_;
v___y_683_ = v___y_701_;
v___y_684_ = v___x_757_;
goto v___jp_674_;
}
else
{
lean_object* v___x_758_; 
lean_inc_ref(v_options_753_);
v___x_758_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_753_);
v___y_675_ = v___x_727_;
v___y_676_ = v___x_754_;
v___y_677_ = v___y_702_;
v___y_678_ = v___y_699_;
v___y_679_ = v___y_697_;
v___y_680_ = v___y_700_;
v___y_681_ = v___x_711_;
v___y_682_ = v___x_755_;
v___y_683_ = v___y_701_;
v___y_684_ = v___x_758_;
goto v___jp_674_;
}
}
else
{
lean_object* v_a_759_; lean_object* v___x_761_; uint8_t v_isShared_762_; uint8_t v_isSharedCheck_766_; 
lean_dec_ref_known(v___x_711_, 1);
lean_dec(v___y_702_);
lean_dec_ref(v___y_701_);
lean_dec(v___y_700_);
lean_dec_ref(v___y_699_);
lean_dec(v___y_697_);
v_a_759_ = lean_ctor_get(v___x_750_, 0);
v_isSharedCheck_766_ = !lean_is_exclusive(v___x_750_);
if (v_isSharedCheck_766_ == 0)
{
v___x_761_ = v___x_750_;
v_isShared_762_ = v_isSharedCheck_766_;
goto v_resetjp_760_;
}
else
{
lean_inc(v_a_759_);
lean_dec(v___x_750_);
v___x_761_ = lean_box(0);
v_isShared_762_ = v_isSharedCheck_766_;
goto v_resetjp_760_;
}
v_resetjp_760_:
{
lean_object* v___x_764_; 
if (v_isShared_762_ == 0)
{
v___x_764_ = v___x_761_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v_a_759_);
v___x_764_ = v_reuseFailAlloc_765_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
return v___x_764_;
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
lean_object* v_a_773_; lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_780_; 
lean_dec(v_a_704_);
lean_dec(v___y_702_);
lean_dec_ref(v___y_701_);
lean_dec(v___y_700_);
lean_dec_ref(v___y_699_);
lean_dec(v___y_697_);
lean_dec_ref(v___y_696_);
lean_dec(v___y_695_);
lean_dec_ref(v___y_694_);
v_a_773_ = lean_ctor_get(v___x_705_, 0);
v_isSharedCheck_780_ = !lean_is_exclusive(v___x_705_);
if (v_isSharedCheck_780_ == 0)
{
v___x_775_ = v___x_705_;
v_isShared_776_ = v_isSharedCheck_780_;
goto v_resetjp_774_;
}
else
{
lean_inc(v_a_773_);
lean_dec(v___x_705_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_780_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
lean_object* v___x_778_; 
if (v_isShared_776_ == 0)
{
v___x_778_ = v___x_775_;
goto v_reusejp_777_;
}
else
{
lean_object* v_reuseFailAlloc_779_; 
v_reuseFailAlloc_779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_779_, 0, v_a_773_);
v___x_778_ = v_reuseFailAlloc_779_;
goto v_reusejp_777_;
}
v_reusejp_777_:
{
return v___x_778_;
}
}
}
}
else
{
lean_object* v_a_781_; lean_object* v___x_783_; uint8_t v_isShared_784_; uint8_t v_isSharedCheck_788_; 
lean_dec(v___y_702_);
lean_dec_ref(v___y_701_);
lean_dec(v___y_700_);
lean_dec_ref(v___y_699_);
lean_dec(v___y_697_);
lean_dec_ref(v___y_696_);
lean_dec(v___y_695_);
lean_dec_ref(v___y_694_);
lean_dec_ref(v_checkType_328_);
v_a_781_ = lean_ctor_get(v___x_703_, 0);
v_isSharedCheck_788_ = !lean_is_exclusive(v___x_703_);
if (v_isSharedCheck_788_ == 0)
{
v___x_783_ = v___x_703_;
v_isShared_784_ = v_isSharedCheck_788_;
goto v_resetjp_782_;
}
else
{
lean_inc(v_a_781_);
lean_dec(v___x_703_);
v___x_783_ = lean_box(0);
v_isShared_784_ = v_isSharedCheck_788_;
goto v_resetjp_782_;
}
v_resetjp_782_:
{
lean_object* v___x_786_; 
if (v_isShared_784_ == 0)
{
v___x_786_ = v___x_783_;
goto v_reusejp_785_;
}
else
{
lean_object* v_reuseFailAlloc_787_; 
v_reuseFailAlloc_787_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_787_, 0, v_a_781_);
v___x_786_ = v_reuseFailAlloc_787_;
goto v_reusejp_785_;
}
v_reusejp_785_:
{
return v___x_786_;
}
}
}
}
v___jp_789_:
{
lean_object* v___x_790_; lean_object* v_env_791_; lean_object* v___x_792_; lean_object* v___x_793_; 
v___x_790_ = lean_st_ref_get(v___y_334_);
v_env_791_ = lean_ctor_get(v___x_790_, 0);
lean_inc_ref(v_env_791_);
lean_dec(v___x_790_);
v___x_792_ = ((lean_object*)(l_Lean_Meta_evalExprCore___redArg___lam__0___closed__6));
v___x_793_ = l_Lean_Core_mkFreshUserName(v___x_792_, v___y_333_, v___y_334_);
if (lean_obj_tag(v___x_793_) == 0)
{
lean_object* v_a_794_; lean_object* v___x_795_; lean_object* v___x_796_; 
v_a_794_ = lean_ctor_get(v___x_793_, 0);
lean_inc(v_a_794_);
lean_dec_ref_known(v___x_793_, 1);
v___x_795_ = l_Lean_mkPrivateName(v_env_791_, v_a_794_);
lean_dec_ref(v_env_791_);
v___x_796_ = l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg(v_value_330_, v___y_332_);
if (lean_obj_tag(v___x_796_) == 0)
{
lean_object* v_a_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v_params_801_; lean_object* v___x_802_; uint8_t v___x_803_; 
v_a_797_ = lean_ctor_get(v___x_796_, 0);
lean_inc_n(v_a_797_, 2);
lean_dec_ref_known(v___x_796_, 1);
v___x_798_ = lean_unsigned_to_nat(0u);
v___x_799_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__10, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__10_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__10);
v___x_800_ = l_Lean_collectLevelParams(v___x_799_, v_a_797_);
v_params_801_ = lean_ctor_get(v___x_800_, 2);
lean_inc_ref(v_params_801_);
lean_dec_ref(v___x_800_);
v___x_802_ = lean_box(0);
v___x_803_ = l_Lean_Expr_hasMVar(v_a_797_);
if (v___x_803_ == 0)
{
v___y_694_ = v_a_797_;
v___y_695_ = v___x_798_;
v___y_696_ = v_params_801_;
v___y_697_ = v___x_795_;
v___y_698_ = v___x_802_;
v___y_699_ = v___y_331_;
v___y_700_ = v___y_332_;
v___y_701_ = v___y_333_;
v___y_702_ = v___y_334_;
goto v___jp_693_;
}
else
{
lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; 
v___x_804_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__12, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__12_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__12);
lean_inc(v_a_797_);
v___x_805_ = l_Lean_indentExpr(v_a_797_);
v___x_806_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_806_, 0, v___x_804_);
lean_ctor_set(v___x_806_, 1, v___x_805_);
v___x_807_ = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5___redArg(v___x_806_, v___y_331_, v___y_332_, v___y_333_, v___y_334_);
if (lean_obj_tag(v___x_807_) == 0)
{
lean_dec_ref_known(v___x_807_, 1);
v___y_694_ = v_a_797_;
v___y_695_ = v___x_798_;
v___y_696_ = v_params_801_;
v___y_697_ = v___x_795_;
v___y_698_ = v___x_802_;
v___y_699_ = v___y_331_;
v___y_700_ = v___y_332_;
v___y_701_ = v___y_333_;
v___y_702_ = v___y_334_;
goto v___jp_693_;
}
else
{
lean_object* v_a_808_; lean_object* v___x_810_; uint8_t v_isShared_811_; uint8_t v_isSharedCheck_815_; 
lean_dec_ref(v_params_801_);
lean_dec(v_a_797_);
lean_dec(v___x_795_);
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
lean_dec(v___y_332_);
lean_dec_ref(v___y_331_);
lean_dec_ref(v_checkType_328_);
v_a_808_ = lean_ctor_get(v___x_807_, 0);
v_isSharedCheck_815_ = !lean_is_exclusive(v___x_807_);
if (v_isSharedCheck_815_ == 0)
{
v___x_810_ = v___x_807_;
v_isShared_811_ = v_isSharedCheck_815_;
goto v_resetjp_809_;
}
else
{
lean_inc(v_a_808_);
lean_dec(v___x_807_);
v___x_810_ = lean_box(0);
v_isShared_811_ = v_isSharedCheck_815_;
goto v_resetjp_809_;
}
v_resetjp_809_:
{
lean_object* v___x_813_; 
if (v_isShared_811_ == 0)
{
v___x_813_ = v___x_810_;
goto v_reusejp_812_;
}
else
{
lean_object* v_reuseFailAlloc_814_; 
v_reuseFailAlloc_814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_814_, 0, v_a_808_);
v___x_813_ = v_reuseFailAlloc_814_;
goto v_reusejp_812_;
}
v_reusejp_812_:
{
return v___x_813_;
}
}
}
}
}
else
{
lean_object* v_a_816_; lean_object* v___x_818_; uint8_t v_isShared_819_; uint8_t v_isSharedCheck_823_; 
lean_dec(v___x_795_);
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
lean_dec(v___y_332_);
lean_dec_ref(v___y_331_);
lean_dec_ref(v_checkType_328_);
v_a_816_ = lean_ctor_get(v___x_796_, 0);
v_isSharedCheck_823_ = !lean_is_exclusive(v___x_796_);
if (v_isSharedCheck_823_ == 0)
{
v___x_818_ = v___x_796_;
v_isShared_819_ = v_isSharedCheck_823_;
goto v_resetjp_817_;
}
else
{
lean_inc(v_a_816_);
lean_dec(v___x_796_);
v___x_818_ = lean_box(0);
v_isShared_819_ = v_isSharedCheck_823_;
goto v_resetjp_817_;
}
v_resetjp_817_:
{
lean_object* v___x_821_; 
if (v_isShared_819_ == 0)
{
v___x_821_ = v___x_818_;
goto v_reusejp_820_;
}
else
{
lean_object* v_reuseFailAlloc_822_; 
v_reuseFailAlloc_822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_822_, 0, v_a_816_);
v___x_821_ = v_reuseFailAlloc_822_;
goto v_reusejp_820_;
}
v_reusejp_820_:
{
return v___x_821_;
}
}
}
}
else
{
lean_object* v_a_824_; lean_object* v___x_826_; uint8_t v_isShared_827_; uint8_t v_isSharedCheck_831_; 
lean_dec_ref(v_env_791_);
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
lean_dec(v___y_332_);
lean_dec_ref(v___y_331_);
lean_dec_ref(v_value_330_);
lean_dec_ref(v_checkType_328_);
v_a_824_ = lean_ctor_get(v___x_793_, 0);
v_isSharedCheck_831_ = !lean_is_exclusive(v___x_793_);
if (v_isSharedCheck_831_ == 0)
{
v___x_826_ = v___x_793_;
v_isShared_827_ = v_isSharedCheck_831_;
goto v_resetjp_825_;
}
else
{
lean_inc(v_a_824_);
lean_dec(v___x_793_);
v___x_826_ = lean_box(0);
v_isShared_827_ = v_isSharedCheck_831_;
goto v_resetjp_825_;
}
v_resetjp_825_:
{
lean_object* v___x_829_; 
if (v_isShared_827_ == 0)
{
v___x_829_ = v___x_826_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v_a_824_);
v___x_829_ = v_reuseFailAlloc_830_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
return v___x_829_;
}
}
}
}
v___jp_832_:
{
lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v_mctx_846_; lean_object* v_zetaDeltaFVarIds_847_; lean_object* v_postponed_848_; lean_object* v_diag_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_858_; 
v___x_842_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1);
v___x_843_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_843_, 0, v___y_841_);
lean_ctor_set(v___x_843_, 1, v_nextMacroScope_833_);
lean_ctor_set(v___x_843_, 2, v_ngen_834_);
lean_ctor_set(v___x_843_, 3, v_auxDeclNGen_835_);
lean_ctor_set(v___x_843_, 4, v_traceState_836_);
lean_ctor_set(v___x_843_, 5, v___x_842_);
lean_ctor_set(v___x_843_, 6, v_recordedDeps_837_);
lean_ctor_set(v___x_843_, 7, v_messages_838_);
lean_ctor_set(v___x_843_, 8, v_infoState_839_);
lean_ctor_set(v___x_843_, 9, v_snapshotTasks_840_);
v___x_844_ = lean_st_ref_put(v___y_334_, v___x_843_);
v___x_845_ = lean_st_ref_take(v___y_332_);
v_mctx_846_ = lean_ctor_get(v___x_845_, 0);
v_zetaDeltaFVarIds_847_ = lean_ctor_get(v___x_845_, 2);
v_postponed_848_ = lean_ctor_get(v___x_845_, 3);
v_diag_849_ = lean_ctor_get(v___x_845_, 4);
v_isSharedCheck_858_ = !lean_is_exclusive(v___x_845_);
if (v_isSharedCheck_858_ == 0)
{
lean_object* v_unused_859_; 
v_unused_859_ = lean_ctor_get(v___x_845_, 1);
lean_dec(v_unused_859_);
v___x_851_ = v___x_845_;
v_isShared_852_ = v_isSharedCheck_858_;
goto v_resetjp_850_;
}
else
{
lean_inc(v_diag_849_);
lean_inc(v_postponed_848_);
lean_inc(v_zetaDeltaFVarIds_847_);
lean_inc(v_mctx_846_);
lean_dec(v___x_845_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_858_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
lean_object* v___x_853_; lean_object* v___x_855_; 
v___x_853_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 1, v___x_853_);
v___x_855_ = v___x_851_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v_mctx_846_);
lean_ctor_set(v_reuseFailAlloc_857_, 1, v___x_853_);
lean_ctor_set(v_reuseFailAlloc_857_, 2, v_zetaDeltaFVarIds_847_);
lean_ctor_set(v_reuseFailAlloc_857_, 3, v_postponed_848_);
lean_ctor_set(v_reuseFailAlloc_857_, 4, v_diag_849_);
v___x_855_ = v_reuseFailAlloc_857_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
lean_object* v___x_856_; 
v___x_856_ = lean_st_ref_put(v___y_332_, v___x_855_);
goto v___jp_789_;
}
}
}
v___jp_861_:
{
lean_object* v___x_862_; lean_object* v_env_863_; lean_object* v_nextMacroScope_864_; lean_object* v_ngen_865_; lean_object* v_auxDeclNGen_866_; lean_object* v_traceState_867_; lean_object* v_recordedDeps_868_; lean_object* v_messages_869_; lean_object* v_infoState_870_; lean_object* v_snapshotTasks_871_; lean_object* v___x_872_; 
v___x_862_ = lean_st_ref_take(v___y_334_);
v_env_863_ = lean_ctor_get(v___x_862_, 0);
lean_inc_ref_n(v_env_863_, 2);
v_nextMacroScope_864_ = lean_ctor_get(v___x_862_, 1);
lean_inc(v_nextMacroScope_864_);
v_ngen_865_ = lean_ctor_get(v___x_862_, 2);
lean_inc_ref(v_ngen_865_);
v_auxDeclNGen_866_ = lean_ctor_get(v___x_862_, 3);
lean_inc_ref(v_auxDeclNGen_866_);
v_traceState_867_ = lean_ctor_get(v___x_862_, 4);
lean_inc_ref(v_traceState_867_);
v_recordedDeps_868_ = lean_ctor_get(v___x_862_, 6);
lean_inc_ref(v_recordedDeps_868_);
v_messages_869_ = lean_ctor_get(v___x_862_, 7);
lean_inc_ref(v_messages_869_);
v_infoState_870_ = lean_ctor_get(v___x_862_, 8);
lean_inc_ref(v_infoState_870_);
v_snapshotTasks_871_ = lean_ctor_get(v___x_862_, 9);
lean_inc_ref(v_snapshotTasks_871_);
lean_dec(v___x_862_);
v___x_872_ = l_Lean_Environment_importEnv_x3f(v_env_863_);
if (lean_obj_tag(v___x_872_) == 0)
{
v_nextMacroScope_833_ = v_nextMacroScope_864_;
v_ngen_834_ = v_ngen_865_;
v_auxDeclNGen_835_ = v_auxDeclNGen_866_;
v_traceState_836_ = v_traceState_867_;
v_recordedDeps_837_ = v_recordedDeps_868_;
v_messages_838_ = v_messages_869_;
v_infoState_839_ = v_infoState_870_;
v_snapshotTasks_840_ = v_snapshotTasks_871_;
v___y_841_ = v_env_863_;
goto v___jp_832_;
}
else
{
lean_object* v_val_873_; 
lean_dec_ref(v_env_863_);
v_val_873_ = lean_ctor_get(v___x_872_, 0);
lean_inc(v_val_873_);
lean_dec_ref_known(v___x_872_, 1);
v_nextMacroScope_833_ = v_nextMacroScope_864_;
v_ngen_834_ = v_ngen_865_;
v_auxDeclNGen_835_ = v_auxDeclNGen_866_;
v_traceState_836_ = v_traceState_867_;
v_recordedDeps_837_ = v_recordedDeps_868_;
v_messages_838_ = v_messages_869_;
v_infoState_839_ = v_infoState_870_;
v_snapshotTasks_840_ = v_snapshotTasks_871_;
v___y_841_ = v_val_873_;
goto v___jp_832_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___boxed(lean_object* v_checkMeta_882_, lean_object* v_checkType_883_, lean_object* v_safety_884_, lean_object* v_value_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_){
_start:
{
uint8_t v_checkMeta_boxed_891_; uint8_t v_safety_boxed_892_; lean_object* v_res_893_; 
v_checkMeta_boxed_891_ = lean_unbox(v_checkMeta_882_);
v_safety_boxed_892_ = lean_unbox(v_safety_884_);
v_res_893_ = l_Lean_Meta_evalExprCore___redArg___lam__0(v_checkMeta_boxed_891_, v_checkType_883_, v_safety_boxed_892_, v_value_885_, v___y_886_, v___y_887_, v___y_888_, v___y_889_);
return v_res_893_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7_spec__12___redArg(lean_object* v_env_894_, lean_object* v___y_895_, lean_object* v___y_896_){
_start:
{
lean_object* v___x_898_; lean_object* v_nextMacroScope_899_; lean_object* v_ngen_900_; lean_object* v_auxDeclNGen_901_; lean_object* v_traceState_902_; lean_object* v_recordedDeps_903_; lean_object* v_messages_904_; lean_object* v_infoState_905_; lean_object* v_snapshotTasks_906_; lean_object* v___x_908_; uint8_t v_isShared_909_; uint8_t v_isSharedCheck_932_; 
v___x_898_ = lean_st_ref_take(v___y_896_);
v_nextMacroScope_899_ = lean_ctor_get(v___x_898_, 1);
v_ngen_900_ = lean_ctor_get(v___x_898_, 2);
v_auxDeclNGen_901_ = lean_ctor_get(v___x_898_, 3);
v_traceState_902_ = lean_ctor_get(v___x_898_, 4);
v_recordedDeps_903_ = lean_ctor_get(v___x_898_, 6);
v_messages_904_ = lean_ctor_get(v___x_898_, 7);
v_infoState_905_ = lean_ctor_get(v___x_898_, 8);
v_snapshotTasks_906_ = lean_ctor_get(v___x_898_, 9);
v_isSharedCheck_932_ = !lean_is_exclusive(v___x_898_);
if (v_isSharedCheck_932_ == 0)
{
lean_object* v_unused_933_; lean_object* v_unused_934_; 
v_unused_933_ = lean_ctor_get(v___x_898_, 5);
lean_dec(v_unused_933_);
v_unused_934_ = lean_ctor_get(v___x_898_, 0);
lean_dec(v_unused_934_);
v___x_908_ = v___x_898_;
v_isShared_909_ = v_isSharedCheck_932_;
goto v_resetjp_907_;
}
else
{
lean_inc(v_snapshotTasks_906_);
lean_inc(v_infoState_905_);
lean_inc(v_messages_904_);
lean_inc(v_recordedDeps_903_);
lean_inc(v_traceState_902_);
lean_inc(v_auxDeclNGen_901_);
lean_inc(v_ngen_900_);
lean_inc(v_nextMacroScope_899_);
lean_dec(v___x_898_);
v___x_908_ = lean_box(0);
v_isShared_909_ = v_isSharedCheck_932_;
goto v_resetjp_907_;
}
v_resetjp_907_:
{
lean_object* v___x_910_; lean_object* v___x_912_; 
v___x_910_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1);
if (v_isShared_909_ == 0)
{
lean_ctor_set(v___x_908_, 5, v___x_910_);
lean_ctor_set(v___x_908_, 0, v_env_894_);
v___x_912_ = v___x_908_;
goto v_reusejp_911_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v_env_894_);
lean_ctor_set(v_reuseFailAlloc_931_, 1, v_nextMacroScope_899_);
lean_ctor_set(v_reuseFailAlloc_931_, 2, v_ngen_900_);
lean_ctor_set(v_reuseFailAlloc_931_, 3, v_auxDeclNGen_901_);
lean_ctor_set(v_reuseFailAlloc_931_, 4, v_traceState_902_);
lean_ctor_set(v_reuseFailAlloc_931_, 5, v___x_910_);
lean_ctor_set(v_reuseFailAlloc_931_, 6, v_recordedDeps_903_);
lean_ctor_set(v_reuseFailAlloc_931_, 7, v_messages_904_);
lean_ctor_set(v_reuseFailAlloc_931_, 8, v_infoState_905_);
lean_ctor_set(v_reuseFailAlloc_931_, 9, v_snapshotTasks_906_);
v___x_912_ = v_reuseFailAlloc_931_;
goto v_reusejp_911_;
}
v_reusejp_911_:
{
lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v_mctx_915_; lean_object* v_zetaDeltaFVarIds_916_; lean_object* v_postponed_917_; lean_object* v_diag_918_; lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_929_; 
v___x_913_ = lean_st_ref_put(v___y_896_, v___x_912_);
v___x_914_ = lean_st_ref_take(v___y_895_);
v_mctx_915_ = lean_ctor_get(v___x_914_, 0);
v_zetaDeltaFVarIds_916_ = lean_ctor_get(v___x_914_, 2);
v_postponed_917_ = lean_ctor_get(v___x_914_, 3);
v_diag_918_ = lean_ctor_get(v___x_914_, 4);
v_isSharedCheck_929_ = !lean_is_exclusive(v___x_914_);
if (v_isSharedCheck_929_ == 0)
{
lean_object* v_unused_930_; 
v_unused_930_ = lean_ctor_get(v___x_914_, 1);
lean_dec(v_unused_930_);
v___x_920_ = v___x_914_;
v_isShared_921_ = v_isSharedCheck_929_;
goto v_resetjp_919_;
}
else
{
lean_inc(v_diag_918_);
lean_inc(v_postponed_917_);
lean_inc(v_zetaDeltaFVarIds_916_);
lean_inc(v_mctx_915_);
lean_dec(v___x_914_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_929_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_925_; 
v___x_922_ = lean_box(0);
v___x_923_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14);
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 1, v___x_923_);
v___x_925_ = v___x_920_;
goto v_reusejp_924_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v_mctx_915_);
lean_ctor_set(v_reuseFailAlloc_928_, 1, v___x_923_);
lean_ctor_set(v_reuseFailAlloc_928_, 2, v_zetaDeltaFVarIds_916_);
lean_ctor_set(v_reuseFailAlloc_928_, 3, v_postponed_917_);
lean_ctor_set(v_reuseFailAlloc_928_, 4, v_diag_918_);
v___x_925_ = v_reuseFailAlloc_928_;
goto v_reusejp_924_;
}
v_reusejp_924_:
{
lean_object* v___x_926_; lean_object* v___x_927_; 
v___x_926_ = lean_st_ref_put(v___y_895_, v___x_925_);
v___x_927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_927_, 0, v___x_922_);
return v___x_927_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7_spec__12___redArg___boxed(lean_object* v_env_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_){
_start:
{
lean_object* v_res_939_; 
v_res_939_ = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7_spec__12___redArg(v_env_935_, v___y_936_, v___y_937_);
lean_dec(v___y_937_);
lean_dec(v___y_936_);
return v_res_939_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7___redArg(lean_object* v_env_940_, lean_object* v_x_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_){
_start:
{
lean_object* v___x_947_; lean_object* v_env_948_; lean_object* v_a_950_; lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_947_ = lean_st_ref_get(v___y_945_);
v_env_948_ = lean_ctor_get(v___x_947_, 0);
lean_inc_ref(v_env_948_);
lean_dec(v___x_947_);
v___x_960_ = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7_spec__12___redArg(v_env_940_, v___y_943_, v___y_945_);
lean_dec_ref(v___x_960_);
lean_inc(v___y_945_);
lean_inc_ref(v___y_944_);
lean_inc(v___y_943_);
lean_inc_ref(v___y_942_);
v___x_961_ = lean_apply_5(v_x_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_, lean_box(0));
if (lean_obj_tag(v___x_961_) == 0)
{
lean_object* v_a_962_; lean_object* v___x_963_; lean_object* v___x_965_; uint8_t v_isShared_966_; uint8_t v_isSharedCheck_970_; 
v_a_962_ = lean_ctor_get(v___x_961_, 0);
lean_inc(v_a_962_);
lean_dec_ref_known(v___x_961_, 1);
v___x_963_ = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7_spec__12___redArg(v_env_948_, v___y_943_, v___y_945_);
v_isSharedCheck_970_ = !lean_is_exclusive(v___x_963_);
if (v_isSharedCheck_970_ == 0)
{
lean_object* v_unused_971_; 
v_unused_971_ = lean_ctor_get(v___x_963_, 0);
lean_dec(v_unused_971_);
v___x_965_ = v___x_963_;
v_isShared_966_ = v_isSharedCheck_970_;
goto v_resetjp_964_;
}
else
{
lean_dec(v___x_963_);
v___x_965_ = lean_box(0);
v_isShared_966_ = v_isSharedCheck_970_;
goto v_resetjp_964_;
}
v_resetjp_964_:
{
lean_object* v___x_968_; 
if (v_isShared_966_ == 0)
{
lean_ctor_set(v___x_965_, 0, v_a_962_);
v___x_968_ = v___x_965_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v_a_962_);
v___x_968_ = v_reuseFailAlloc_969_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
return v___x_968_;
}
}
}
else
{
lean_object* v_a_972_; 
v_a_972_ = lean_ctor_get(v___x_961_, 0);
lean_inc(v_a_972_);
lean_dec_ref_known(v___x_961_, 1);
v_a_950_ = v_a_972_;
goto v___jp_949_;
}
v___jp_949_:
{
lean_object* v___x_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_958_; 
v___x_951_ = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7_spec__12___redArg(v_env_948_, v___y_943_, v___y_945_);
v_isSharedCheck_958_ = !lean_is_exclusive(v___x_951_);
if (v_isSharedCheck_958_ == 0)
{
lean_object* v_unused_959_; 
v_unused_959_ = lean_ctor_get(v___x_951_, 0);
lean_dec(v_unused_959_);
v___x_953_ = v___x_951_;
v_isShared_954_ = v_isSharedCheck_958_;
goto v_resetjp_952_;
}
else
{
lean_dec(v___x_951_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_958_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
lean_object* v___x_956_; 
if (v_isShared_954_ == 0)
{
lean_ctor_set_tag(v___x_953_, 1);
lean_ctor_set(v___x_953_, 0, v_a_950_);
v___x_956_ = v___x_953_;
goto v_reusejp_955_;
}
else
{
lean_object* v_reuseFailAlloc_957_; 
v_reuseFailAlloc_957_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_957_, 0, v_a_950_);
v___x_956_ = v_reuseFailAlloc_957_;
goto v_reusejp_955_;
}
v_reusejp_955_:
{
return v___x_956_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7___redArg___boxed(lean_object* v_env_973_, lean_object* v_x_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_){
_start:
{
lean_object* v_res_980_; 
v_res_980_ = l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7___redArg(v_env_973_, v_x_974_, v___y_975_, v___y_976_, v___y_977_, v___y_978_);
lean_dec(v___y_978_);
lean_dec_ref(v___y_977_);
lean_dec(v___y_976_);
lean_dec_ref(v___y_975_);
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg(lean_object* v_value_981_, lean_object* v_checkType_982_, uint8_t v_safety_983_, uint8_t v_checkMeta_984_, lean_object* v_a_985_, lean_object* v_a_986_, lean_object* v_a_987_, lean_object* v_a_988_){
_start:
{
lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___f_992_; lean_object* v___x_993_; lean_object* v_env_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
v___x_990_ = lean_box(v_checkMeta_984_);
v___x_991_ = lean_box(v_safety_983_);
v___f_992_ = lean_alloc_closure((void*)(l_Lean_Meta_evalExprCore___redArg___lam__0___boxed), 9, 4);
lean_closure_set(v___f_992_, 0, v___x_990_);
lean_closure_set(v___f_992_, 1, v_checkType_982_);
lean_closure_set(v___f_992_, 2, v___x_991_);
lean_closure_set(v___f_992_, 3, v_value_981_);
v___x_993_ = lean_st_ref_get(v_a_988_);
v_env_994_ = lean_ctor_get(v___x_993_, 0);
lean_inc_ref(v_env_994_);
lean_dec(v___x_993_);
v___x_995_ = l_Lean_Environment_unlockAsync(v_env_994_);
v___x_996_ = l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7___redArg(v___x_995_, v___f_992_, v_a_985_, v_a_986_, v_a_987_, v_a_988_);
return v___x_996_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg___boxed(lean_object* v_value_997_, lean_object* v_checkType_998_, lean_object* v_safety_999_, lean_object* v_checkMeta_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_){
_start:
{
uint8_t v_safety_boxed_1006_; uint8_t v_checkMeta_boxed_1007_; lean_object* v_res_1008_; 
v_safety_boxed_1006_ = lean_unbox(v_safety_999_);
v_checkMeta_boxed_1007_ = lean_unbox(v_checkMeta_1000_);
v_res_1008_ = l_Lean_Meta_evalExprCore___redArg(v_value_997_, v_checkType_998_, v_safety_boxed_1006_, v_checkMeta_boxed_1007_, v_a_1001_, v_a_1002_, v_a_1003_, v_a_1004_);
lean_dec(v_a_1004_);
lean_dec_ref(v_a_1003_);
lean_dec(v_a_1002_);
lean_dec_ref(v_a_1001_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore(lean_object* v_00_u03b1_1009_, lean_object* v_value_1010_, lean_object* v_checkType_1011_, uint8_t v_safety_1012_, uint8_t v_checkMeta_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_){
_start:
{
lean_object* v___x_1019_; 
v___x_1019_ = l_Lean_Meta_evalExprCore___redArg(v_value_1010_, v_checkType_1011_, v_safety_1012_, v_checkMeta_1013_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_);
return v___x_1019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___boxed(lean_object* v_00_u03b1_1020_, lean_object* v_value_1021_, lean_object* v_checkType_1022_, lean_object* v_safety_1023_, lean_object* v_checkMeta_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_){
_start:
{
uint8_t v_safety_boxed_1030_; uint8_t v_checkMeta_boxed_1031_; lean_object* v_res_1032_; 
v_safety_boxed_1030_ = lean_unbox(v_safety_1023_);
v_checkMeta_boxed_1031_ = lean_unbox(v_checkMeta_1024_);
v_res_1032_ = l_Lean_Meta_evalExprCore(v_00_u03b1_1020_, v_value_1021_, v_checkType_1022_, v_safety_boxed_1030_, v_checkMeta_boxed_1031_, v_a_1025_, v_a_1026_, v_a_1027_, v_a_1028_);
lean_dec(v_a_1028_);
lean_dec_ref(v_a_1027_);
lean_dec(v_a_1026_);
lean_dec_ref(v_a_1025_);
return v_res_1032_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1(lean_object* v_00_u03b2_1033_){
_start:
{
lean_object* v___x_1034_; 
v___x_1034_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2);
return v___x_1034_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1___redArg(){
_start:
{
lean_object* v___x_1036_; 
v___x_1036_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2);
return v___x_1036_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1___redArg___boxed(lean_object* v___dummy_1037_){
_start:
{
lean_object* v_res_1038_; 
v_res_1038_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1___redArg();
return v_res_1038_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1(lean_object* v_00_u03b2_1039_){
_start:
{
lean_object* v___x_1040_; 
v___x_1040_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2);
return v___x_1040_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3(lean_object* v_00_u03b1_1041_, lean_object* v_constName_1042_, uint8_t v_checkMeta_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_){
_start:
{
lean_object* v___x_1049_; 
v___x_1049_ = l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3___redArg(v_constName_1042_, v_checkMeta_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_);
return v___x_1049_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3___boxed(lean_object* v_00_u03b1_1050_, lean_object* v_constName_1051_, lean_object* v_checkMeta_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
uint8_t v_checkMeta_boxed_1058_; lean_object* v_res_1059_; 
v_checkMeta_boxed_1058_ = lean_unbox(v_checkMeta_1052_);
v_res_1059_ = l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3(v_00_u03b1_1050_, v_constName_1051_, v_checkMeta_boxed_1058_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_);
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
lean_dec(v___y_1054_);
lean_dec_ref(v___y_1053_);
return v_res_1059_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5(lean_object* v_00_u03b1_1060_, lean_object* v_msg_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_){
_start:
{
lean_object* v___x_1067_; 
v___x_1067_ = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5___redArg(v_msg_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_);
return v___x_1067_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5___boxed(lean_object* v_00_u03b1_1068_, lean_object* v_msg_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_){
_start:
{
lean_object* v_res_1075_; 
v_res_1075_ = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5(v_00_u03b1_1068_, v_msg_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
lean_dec(v___y_1073_);
lean_dec_ref(v___y_1072_);
lean_dec(v___y_1071_);
lean_dec_ref(v___y_1070_);
return v_res_1075_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7(lean_object* v_00_u03b1_1076_, lean_object* v_env_1077_, lean_object* v_x_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_){
_start:
{
lean_object* v___x_1084_; 
v___x_1084_ = l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7___redArg(v_env_1077_, v_x_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_);
return v___x_1084_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7___boxed(lean_object* v_00_u03b1_1085_, lean_object* v_env_1086_, lean_object* v_x_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_){
_start:
{
lean_object* v_res_1093_; 
v_res_1093_ = l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7(v_00_u03b1_1085_, v_env_1086_, v_x_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_);
lean_dec(v___y_1091_);
lean_dec_ref(v___y_1090_);
lean_dec(v___y_1089_);
lean_dec_ref(v___y_1088_);
return v_res_1093_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__4(lean_object* v_00_u03b1_1094_, lean_object* v_x_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_){
_start:
{
lean_object* v___x_1101_; 
v___x_1101_ = l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__4___redArg(v_x_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_);
return v___x_1101_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__4___boxed(lean_object* v_00_u03b1_1102_, lean_object* v_x_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_){
_start:
{
lean_object* v_res_1109_; 
v_res_1109_ = l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__4(v_00_u03b1_1102_, v_x_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_);
lean_dec(v___y_1107_);
lean_dec_ref(v___y_1106_);
lean_dec(v___y_1105_);
lean_dec_ref(v___y_1104_);
return v_res_1109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7(lean_object* v_00_u03b1_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_){
_start:
{
lean_object* v___x_1116_; 
v___x_1116_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7___redArg();
return v___x_1116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7___boxed(lean_object* v_00_u03b1_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_){
_start:
{
lean_object* v_res_1123_; 
v_res_1123_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5_spec__7(v_00_u03b1_1117_, v___y_1118_, v___y_1119_, v___y_1120_, v___y_1121_);
lean_dec(v___y_1121_);
lean_dec_ref(v___y_1120_);
lean_dec(v___y_1119_);
lean_dec_ref(v___y_1118_);
return v_res_1123_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5(lean_object* v_00_u03b1_1124_, lean_object* v_constName_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_){
_start:
{
lean_object* v___x_1131_; 
v___x_1131_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___redArg(v_constName_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_);
return v___x_1131_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1132_, lean_object* v_constName_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_){
_start:
{
lean_object* v_res_1139_; 
v_res_1139_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__3_spec__5(v_00_u03b1_1132_, v_constName_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
lean_dec(v___y_1137_);
lean_dec_ref(v___y_1136_);
lean_dec(v___y_1135_);
lean_dec_ref(v___y_1134_);
return v_res_1139_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7_spec__12(lean_object* v_env_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_){
_start:
{
lean_object* v___x_1146_; 
v___x_1146_ = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7_spec__12___redArg(v_env_1140_, v___y_1142_, v___y_1144_);
return v___x_1146_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7_spec__12___boxed(lean_object* v_env_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_){
_start:
{
lean_object* v_res_1153_; 
v_res_1153_ = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__7_spec__12(v_env_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_);
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
return v_res_1153_;
}
}
static lean_object* _init_l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1155_ = ((lean_object*)(l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__0));
v___x_1156_ = l_Lean_stringToMessageData(v___x_1155_);
return v___x_1156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___redArg___lam__0(lean_object* v_typeName_1157_, lean_object* v_type_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_){
_start:
{
lean_object* v___x_1164_; 
v___x_1164_ = l_Lean_Meta_whnfD(v_type_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_);
if (lean_obj_tag(v___x_1164_) == 0)
{
lean_object* v_a_1165_; lean_object* v___x_1167_; uint8_t v_isShared_1168_; uint8_t v_isSharedCheck_1178_; 
v_a_1165_ = lean_ctor_get(v___x_1164_, 0);
v_isSharedCheck_1178_ = !lean_is_exclusive(v___x_1164_);
if (v_isSharedCheck_1178_ == 0)
{
v___x_1167_ = v___x_1164_;
v_isShared_1168_ = v_isSharedCheck_1178_;
goto v_resetjp_1166_;
}
else
{
lean_inc(v_a_1165_);
lean_dec(v___x_1164_);
v___x_1167_ = lean_box(0);
v_isShared_1168_ = v_isSharedCheck_1178_;
goto v_resetjp_1166_;
}
v_resetjp_1166_:
{
uint8_t v___x_1169_; 
v___x_1169_ = l_Lean_Expr_isConstOf(v_a_1165_, v_typeName_1157_);
if (v___x_1169_ == 0)
{
lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; 
lean_del_object(v___x_1167_);
v___x_1170_ = lean_obj_once(&l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__1, &l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__1);
v___x_1171_ = l_Lean_indentExpr(v_a_1165_);
v___x_1172_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1170_);
lean_ctor_set(v___x_1172_, 1, v___x_1171_);
v___x_1173_ = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5___redArg(v___x_1172_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_);
return v___x_1173_;
}
else
{
lean_object* v___x_1174_; lean_object* v___x_1176_; 
lean_dec(v_a_1165_);
v___x_1174_ = lean_box(0);
if (v_isShared_1168_ == 0)
{
lean_ctor_set(v___x_1167_, 0, v___x_1174_);
v___x_1176_ = v___x_1167_;
goto v_reusejp_1175_;
}
else
{
lean_object* v_reuseFailAlloc_1177_; 
v_reuseFailAlloc_1177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1177_, 0, v___x_1174_);
v___x_1176_ = v_reuseFailAlloc_1177_;
goto v_reusejp_1175_;
}
v_reusejp_1175_:
{
return v___x_1176_;
}
}
}
}
else
{
lean_object* v_a_1179_; lean_object* v___x_1181_; uint8_t v_isShared_1182_; uint8_t v_isSharedCheck_1186_; 
v_a_1179_ = lean_ctor_get(v___x_1164_, 0);
v_isSharedCheck_1186_ = !lean_is_exclusive(v___x_1164_);
if (v_isSharedCheck_1186_ == 0)
{
v___x_1181_ = v___x_1164_;
v_isShared_1182_ = v_isSharedCheck_1186_;
goto v_resetjp_1180_;
}
else
{
lean_inc(v_a_1179_);
lean_dec(v___x_1164_);
v___x_1181_ = lean_box(0);
v_isShared_1182_ = v_isSharedCheck_1186_;
goto v_resetjp_1180_;
}
v_resetjp_1180_:
{
lean_object* v___x_1184_; 
if (v_isShared_1182_ == 0)
{
v___x_1184_ = v___x_1181_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1185_; 
v_reuseFailAlloc_1185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1185_, 0, v_a_1179_);
v___x_1184_ = v_reuseFailAlloc_1185_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
return v___x_1184_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___redArg___lam__0___boxed(lean_object* v_typeName_1187_, lean_object* v_type_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
lean_object* v_res_1194_; 
v_res_1194_ = l_Lean_Meta_evalExpr_x27___redArg___lam__0(v_typeName_1187_, v_type_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_);
lean_dec(v___y_1192_);
lean_dec_ref(v___y_1191_);
lean_dec(v___y_1190_);
lean_dec_ref(v___y_1189_);
lean_dec(v_typeName_1187_);
return v_res_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___redArg(lean_object* v_typeName_1195_, lean_object* v_value_1196_, uint8_t v_safety_1197_, uint8_t v_checkMeta_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_){
_start:
{
lean_object* v___f_1204_; lean_object* v___x_1205_; 
v___f_1204_ = lean_alloc_closure((void*)(l_Lean_Meta_evalExpr_x27___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1204_, 0, v_typeName_1195_);
v___x_1205_ = l_Lean_Meta_evalExprCore___redArg(v_value_1196_, v___f_1204_, v_safety_1197_, v_checkMeta_1198_, v_a_1199_, v_a_1200_, v_a_1201_, v_a_1202_);
return v___x_1205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___redArg___boxed(lean_object* v_typeName_1206_, lean_object* v_value_1207_, lean_object* v_safety_1208_, lean_object* v_checkMeta_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_){
_start:
{
uint8_t v_safety_boxed_1215_; uint8_t v_checkMeta_boxed_1216_; lean_object* v_res_1217_; 
v_safety_boxed_1215_ = lean_unbox(v_safety_1208_);
v_checkMeta_boxed_1216_ = lean_unbox(v_checkMeta_1209_);
v_res_1217_ = l_Lean_Meta_evalExpr_x27___redArg(v_typeName_1206_, v_value_1207_, v_safety_boxed_1215_, v_checkMeta_boxed_1216_, v_a_1210_, v_a_1211_, v_a_1212_, v_a_1213_);
lean_dec(v_a_1213_);
lean_dec_ref(v_a_1212_);
lean_dec(v_a_1211_);
lean_dec_ref(v_a_1210_);
return v_res_1217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27(lean_object* v_00_u03b1_1218_, lean_object* v_typeName_1219_, lean_object* v_value_1220_, uint8_t v_safety_1221_, uint8_t v_checkMeta_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_){
_start:
{
lean_object* v___x_1228_; 
v___x_1228_ = l_Lean_Meta_evalExpr_x27___redArg(v_typeName_1219_, v_value_1220_, v_safety_1221_, v_checkMeta_1222_, v_a_1223_, v_a_1224_, v_a_1225_, v_a_1226_);
return v___x_1228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___boxed(lean_object* v_00_u03b1_1229_, lean_object* v_typeName_1230_, lean_object* v_value_1231_, lean_object* v_safety_1232_, lean_object* v_checkMeta_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_){
_start:
{
uint8_t v_safety_boxed_1239_; uint8_t v_checkMeta_boxed_1240_; lean_object* v_res_1241_; 
v_safety_boxed_1239_ = lean_unbox(v_safety_1232_);
v_checkMeta_boxed_1240_ = lean_unbox(v_checkMeta_1233_);
v_res_1241_ = l_Lean_Meta_evalExpr_x27(v_00_u03b1_1229_, v_typeName_1230_, v_value_1231_, v_safety_boxed_1239_, v_checkMeta_boxed_1240_, v_a_1234_, v_a_1235_, v_a_1236_, v_a_1237_);
lean_dec(v_a_1237_);
lean_dec_ref(v_a_1236_);
lean_dec(v_a_1235_);
lean_dec_ref(v_a_1234_);
return v_res_1241_;
}
}
static lean_object* _init_l_Lean_Meta_evalExpr___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1245_; lean_object* v___x_1246_; 
v___x_1245_ = ((lean_object*)(l_Lean_Meta_evalExpr___redArg___lam__0___closed__1));
v___x_1246_ = l_Lean_stringToMessageData(v___x_1245_);
return v___x_1246_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___redArg___lam__0(lean_object* v_expectedType_1247_, lean_object* v_type_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_){
_start:
{
lean_object* v___x_1254_; 
lean_inc_ref(v_expectedType_1247_);
lean_inc_ref(v_type_1248_);
v___x_1254_ = l_Lean_Meta_isExprDefEq(v_type_1248_, v_expectedType_1247_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_);
if (lean_obj_tag(v___x_1254_) == 0)
{
lean_object* v_a_1255_; lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1279_; 
v_a_1255_ = lean_ctor_get(v___x_1254_, 0);
v_isSharedCheck_1279_ = !lean_is_exclusive(v___x_1254_);
if (v_isSharedCheck_1279_ == 0)
{
v___x_1257_ = v___x_1254_;
v_isShared_1258_ = v_isSharedCheck_1279_;
goto v_resetjp_1256_;
}
else
{
lean_inc(v_a_1255_);
lean_dec(v___x_1254_);
v___x_1257_ = lean_box(0);
v_isShared_1258_ = v_isSharedCheck_1279_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
uint8_t v___x_1259_; 
v___x_1259_ = lean_unbox(v_a_1255_);
lean_dec(v_a_1255_);
if (v___x_1259_ == 0)
{
lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; 
lean_del_object(v___x_1257_);
v___x_1260_ = lean_box(0);
v___x_1261_ = ((lean_object*)(l_Lean_Meta_evalExpr___redArg___lam__0___closed__0));
v___x_1262_ = l_Lean_Meta_mkHasTypeButIsExpectedMsg___redArg(v_type_1248_, v_expectedType_1247_, v___x_1260_, v___x_1261_, v___y_1249_);
if (lean_obj_tag(v___x_1262_) == 0)
{
lean_object* v_a_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; 
v_a_1263_ = lean_ctor_get(v___x_1262_, 0);
lean_inc(v_a_1263_);
lean_dec_ref_known(v___x_1262_, 1);
v___x_1264_ = lean_obj_once(&l_Lean_Meta_evalExpr___redArg___lam__0___closed__2, &l_Lean_Meta_evalExpr___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExpr___redArg___lam__0___closed__2);
v___x_1265_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1265_, 0, v___x_1264_);
lean_ctor_set(v___x_1265_, 1, v_a_1263_);
v___x_1266_ = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__5___redArg(v___x_1265_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_);
return v___x_1266_;
}
else
{
lean_object* v_a_1267_; lean_object* v___x_1269_; uint8_t v_isShared_1270_; uint8_t v_isSharedCheck_1274_; 
v_a_1267_ = lean_ctor_get(v___x_1262_, 0);
v_isSharedCheck_1274_ = !lean_is_exclusive(v___x_1262_);
if (v_isSharedCheck_1274_ == 0)
{
v___x_1269_ = v___x_1262_;
v_isShared_1270_ = v_isSharedCheck_1274_;
goto v_resetjp_1268_;
}
else
{
lean_inc(v_a_1267_);
lean_dec(v___x_1262_);
v___x_1269_ = lean_box(0);
v_isShared_1270_ = v_isSharedCheck_1274_;
goto v_resetjp_1268_;
}
v_resetjp_1268_:
{
lean_object* v___x_1272_; 
if (v_isShared_1270_ == 0)
{
v___x_1272_ = v___x_1269_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v_a_1267_);
v___x_1272_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
return v___x_1272_;
}
}
}
}
else
{
lean_object* v___x_1275_; lean_object* v___x_1277_; 
lean_dec_ref(v_type_1248_);
lean_dec_ref(v_expectedType_1247_);
v___x_1275_ = lean_box(0);
if (v_isShared_1258_ == 0)
{
lean_ctor_set(v___x_1257_, 0, v___x_1275_);
v___x_1277_ = v___x_1257_;
goto v_reusejp_1276_;
}
else
{
lean_object* v_reuseFailAlloc_1278_; 
v_reuseFailAlloc_1278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1278_, 0, v___x_1275_);
v___x_1277_ = v_reuseFailAlloc_1278_;
goto v_reusejp_1276_;
}
v_reusejp_1276_:
{
return v___x_1277_;
}
}
}
}
else
{
lean_object* v_a_1280_; lean_object* v___x_1282_; uint8_t v_isShared_1283_; uint8_t v_isSharedCheck_1287_; 
lean_dec_ref(v_type_1248_);
lean_dec_ref(v_expectedType_1247_);
v_a_1280_ = lean_ctor_get(v___x_1254_, 0);
v_isSharedCheck_1287_ = !lean_is_exclusive(v___x_1254_);
if (v_isSharedCheck_1287_ == 0)
{
v___x_1282_ = v___x_1254_;
v_isShared_1283_ = v_isSharedCheck_1287_;
goto v_resetjp_1281_;
}
else
{
lean_inc(v_a_1280_);
lean_dec(v___x_1254_);
v___x_1282_ = lean_box(0);
v_isShared_1283_ = v_isSharedCheck_1287_;
goto v_resetjp_1281_;
}
v_resetjp_1281_:
{
lean_object* v___x_1285_; 
if (v_isShared_1283_ == 0)
{
v___x_1285_ = v___x_1282_;
goto v_reusejp_1284_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v_a_1280_);
v___x_1285_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1284_;
}
v_reusejp_1284_:
{
return v___x_1285_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___redArg___lam__0___boxed(lean_object* v_expectedType_1288_, lean_object* v_type_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_){
_start:
{
lean_object* v_res_1295_; 
v_res_1295_ = l_Lean_Meta_evalExpr___redArg___lam__0(v_expectedType_1288_, v_type_1289_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_);
lean_dec(v___y_1293_);
lean_dec_ref(v___y_1292_);
lean_dec(v___y_1291_);
lean_dec_ref(v___y_1290_);
return v_res_1295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___redArg(lean_object* v_expectedType_1296_, lean_object* v_value_1297_, uint8_t v_safety_1298_, uint8_t v_checkMeta_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_){
_start:
{
lean_object* v___f_1305_; lean_object* v___x_1306_; 
v___f_1305_ = lean_alloc_closure((void*)(l_Lean_Meta_evalExpr___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1305_, 0, v_expectedType_1296_);
v___x_1306_ = l_Lean_Meta_evalExprCore___redArg(v_value_1297_, v___f_1305_, v_safety_1298_, v_checkMeta_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_);
return v___x_1306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___redArg___boxed(lean_object* v_expectedType_1307_, lean_object* v_value_1308_, lean_object* v_safety_1309_, lean_object* v_checkMeta_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_){
_start:
{
uint8_t v_safety_boxed_1316_; uint8_t v_checkMeta_boxed_1317_; lean_object* v_res_1318_; 
v_safety_boxed_1316_ = lean_unbox(v_safety_1309_);
v_checkMeta_boxed_1317_ = lean_unbox(v_checkMeta_1310_);
v_res_1318_ = l_Lean_Meta_evalExpr___redArg(v_expectedType_1307_, v_value_1308_, v_safety_boxed_1316_, v_checkMeta_boxed_1317_, v_a_1311_, v_a_1312_, v_a_1313_, v_a_1314_);
lean_dec(v_a_1314_);
lean_dec_ref(v_a_1313_);
lean_dec(v_a_1312_);
lean_dec_ref(v_a_1311_);
return v_res_1318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr(lean_object* v_00_u03b1_1319_, lean_object* v_expectedType_1320_, lean_object* v_value_1321_, uint8_t v_safety_1322_, uint8_t v_checkMeta_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_){
_start:
{
lean_object* v___x_1329_; 
v___x_1329_ = l_Lean_Meta_evalExpr___redArg(v_expectedType_1320_, v_value_1321_, v_safety_1322_, v_checkMeta_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_);
return v___x_1329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___boxed(lean_object* v_00_u03b1_1330_, lean_object* v_expectedType_1331_, lean_object* v_value_1332_, lean_object* v_safety_1333_, lean_object* v_checkMeta_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_){
_start:
{
uint8_t v_safety_boxed_1340_; uint8_t v_checkMeta_boxed_1341_; lean_object* v_res_1342_; 
v_safety_boxed_1340_ = lean_unbox(v_safety_1333_);
v_checkMeta_boxed_1341_ = lean_unbox(v_checkMeta_1334_);
v_res_1342_ = l_Lean_Meta_evalExpr(v_00_u03b1_1330_, v_expectedType_1331_, v_value_1332_, v_safety_boxed_1340_, v_checkMeta_boxed_1341_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_);
lean_dec(v_a_1338_);
lean_dec_ref(v_a_1337_);
lean_dec(v_a_1336_);
lean_dec_ref(v_a_1335_);
return v_res_1342_;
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
