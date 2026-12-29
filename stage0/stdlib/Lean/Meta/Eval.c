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
lean_object* l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkHasTypeButIsExpectedMsg___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__7___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg___boxed(lean_object*);
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Cannot evaluate `"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__0 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__1;
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "`: code generation is disabled by `meta.restrict`"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__2 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_44_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_45_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0);
v___x_46_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_46_, 0, v___x_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg(){
_start:
{
lean_object* v___x_48_; 
v___x_48_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__1);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___boxed(lean_object* v___dummy_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg();
return v_res_50_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0(void){
_start:
{
lean_object* v___x_51_; 
v___x_51_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg();
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2(lean_object* v_00_u03b2_52_){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__3(lean_object* v_opts_54_, lean_object* v_opt_55_){
_start:
{
lean_object* v_name_56_; lean_object* v_defValue_57_; lean_object* v_map_58_; lean_object* v___x_59_; 
v_name_56_ = lean_ctor_get(v_opt_55_, 0);
v_defValue_57_ = lean_ctor_get(v_opt_55_, 1);
v_map_58_ = lean_ctor_get(v_opts_54_, 0);
v___x_59_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_58_, v_name_56_);
if (!lean_is_scalar(v___x_59_))
{
lean_object* v_val_60_; 
v_val_60_ = lean_ctor_get(v___x_59_, 0);
lean_inc(v_val_60_);
lean_dec_ref_known(v___x_59_, 1);
if (lean_obj_tag(v_val_60_) == 3)
{
lean_object* v_v_61_; 
v_v_61_ = lean_ctor_get(v_val_60_, 0);
lean_inc(v_v_61_);
lean_dec_ref_known(v_val_60_, 1);
return v_v_61_;
}
else
{
lean_dec(v_val_60_);
lean_inc(v_defValue_57_);
return v_defValue_57_;
}
}
else
{
lean_inc(v_defValue_57_);
return v_defValue_57_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__3___boxed(lean_object* v_opts_62_, lean_object* v_opt_63_){
_start:
{
lean_object* v_res_64_; 
v_res_64_ = l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__3(v_opts_62_, v_opt_63_);
lean_dec_ref(v_opt_63_);
lean_dec_ref(v_opts_62_);
return v_res_64_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6_spec__10(lean_object* v_msgData_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_){
_start:
{
lean_object* v___x_71_; lean_object* v_env_72_; uint8_t v___x_73_; lean_object* v_env_74_; lean_object* v___x_75_; lean_object* v_toCold_76_; lean_object* v_mctx_77_; lean_object* v_lctx_78_; lean_object* v_options_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_71_ = lean_st_ref_get(v___y_69_);
v_env_72_ = lean_ctor_get(v___x_71_, 0);
lean_inc_ref(v_env_72_);
lean_dec(v___x_71_);
v___x_73_ = 0;
v_env_74_ = l_Lean_Environment_setRecordingDeps(v_env_72_, v___x_73_);
v___x_75_ = lean_st_ref_get(v___y_67_);
v_toCold_76_ = lean_ctor_get(v___y_68_, 0);
v_mctx_77_ = lean_ctor_get(v___x_75_, 0);
lean_inc_ref(v_mctx_77_);
lean_dec(v___x_75_);
v_lctx_78_ = lean_ctor_get(v___y_66_, 2);
v_options_79_ = lean_ctor_get(v_toCold_76_, 2);
lean_inc_ref(v_options_79_);
lean_inc_ref(v_lctx_78_);
v___x_80_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_80_, 0, v_env_74_);
lean_ctor_set(v___x_80_, 1, v_mctx_77_);
lean_ctor_set(v___x_80_, 2, v_lctx_78_);
lean_ctor_set(v___x_80_, 3, v_options_79_);
v___x_81_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_81_, 0, v___x_80_);
lean_ctor_set(v___x_81_, 1, v_msgData_65_);
v___x_82_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_82_, 0, v___x_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6_spec__10___boxed(lean_object* v_msgData_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_){
_start:
{
lean_object* v_res_89_; 
v_res_89_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6_spec__10(v_msgData_83_, v___y_84_, v___y_85_, v___y_86_, v___y_87_);
lean_dec(v___y_87_);
lean_dec_ref(v___y_86_);
lean_dec(v___y_85_);
lean_dec_ref(v___y_84_);
return v_res_89_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(lean_object* v_msg_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_){
_start:
{
lean_object* v_ref_96_; lean_object* v___x_97_; lean_object* v_a_98_; lean_object* v___x_100_; uint8_t v_isShared_101_; uint8_t v_isSharedCheck_106_; 
v_ref_96_ = lean_ctor_get(v___y_93_, 2);
v___x_97_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6_spec__10(v_msg_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_);
v_a_98_ = lean_ctor_get(v___x_97_, 0);
v_isSharedCheck_106_ = !lean_is_exclusive(v___x_97_);
if (v_isSharedCheck_106_ == 0)
{
v___x_100_ = v___x_97_;
v_isShared_101_ = v_isSharedCheck_106_;
goto v_resetjp_99_;
}
else
{
lean_inc(v_a_98_);
lean_dec(v___x_97_);
v___x_100_ = lean_box(0);
v_isShared_101_ = v_isSharedCheck_106_;
goto v_resetjp_99_;
}
v_resetjp_99_:
{
lean_object* v___x_102_; lean_object* v___x_104_; 
lean_inc(v_ref_96_);
v___x_102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_102_, 0, v_ref_96_);
lean_ctor_set(v___x_102_, 1, v_a_98_);
if (v_isShared_101_ == 0)
{
lean_ctor_set_tag(v___x_100_, 1);
lean_ctor_set(v___x_100_, 0, v___x_102_);
v___x_104_ = v___x_100_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_105_; 
v_reuseFailAlloc_105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_105_, 0, v___x_102_);
v___x_104_ = v_reuseFailAlloc_105_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
return v___x_104_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg___boxed(lean_object* v_msg_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_){
_start:
{
lean_object* v_res_113_; 
v_res_113_ = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(v_msg_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_);
lean_dec(v___y_111_);
lean_dec_ref(v___y_110_);
lean_dec(v___y_109_);
lean_dec_ref(v___y_108_);
return v_res_113_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__7(lean_object* v_opts_114_, lean_object* v_opt_115_){
_start:
{
lean_object* v_name_116_; lean_object* v_defValue_117_; lean_object* v_map_118_; lean_object* v___x_119_; 
v_name_116_ = lean_ctor_get(v_opt_115_, 0);
v_defValue_117_ = lean_ctor_get(v_opt_115_, 1);
v_map_118_ = lean_ctor_get(v_opts_114_, 0);
v___x_119_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_118_, v_name_116_);
if (!lean_is_scalar(v___x_119_))
{
lean_object* v_val_121_; 
v_val_121_ = lean_ctor_get(v___x_119_, 0);
lean_inc(v_val_121_);
lean_dec_ref_known(v___x_119_, 1);
if (lean_obj_tag(v_val_121_) == 1)
{
uint8_t v_v_122_; 
v_v_122_ = lean_ctor_get_uint8(v_val_121_, 0);
lean_dec_ref_known(v_val_121_, 0);
return v_v_122_;
}
else
{
uint8_t v___x_123_; 
lean_dec(v_val_121_);
v___x_123_ = lean_unbox(v_defValue_117_);
return v___x_123_;
}
}
else
{
uint8_t v___x_120_; 
v___x_120_ = lean_unbox(v_defValue_117_);
return v___x_120_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__7___boxed(lean_object* v_opts_124_, lean_object* v_opt_125_){
_start:
{
uint8_t v_res_126_; lean_object* v_r_127_; 
v_res_126_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__7(v_opts_124_, v_opt_125_);
lean_dec_ref(v_opt_125_);
lean_dec_ref(v_opts_124_);
v_r_127_ = lean_box(v_res_126_);
return v_r_127_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_128_ = lean_box(0);
v___x_129_ = l_Lean_Elab_abortCommandExceptionId;
v___x_130_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_130_, 0, v___x_129_);
lean_ctor_set(v___x_130_, 1, v___x_128_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg(){
_start:
{
lean_object* v___x_132_; lean_object* v___x_133_; 
v___x_132_ = lean_obj_once(&l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg___closed__0, &l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg___closed__0);
v___x_133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_133_, 0, v___x_132_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg___boxed(lean_object* v___y_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg();
return v_res_135_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_137_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__0));
v___x_138_ = l_Lean_stringToMessageData(v___x_137_);
return v___x_138_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_140_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__2));
v___x_141_ = l_Lean_stringToMessageData(v___x_140_);
return v___x_141_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg(lean_object* v_constName_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_){
_start:
{
lean_object* v___x_148_; lean_object* v___x_149_; uint8_t v___x_150_; 
v___x_148_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_145_);
v___x_149_ = l_Lean_meta_restrict;
v___x_150_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__7(v___x_148_, v___x_149_);
lean_dec_ref(v___x_148_);
if (v___x_150_ == 0)
{
lean_object* v___x_151_; 
lean_dec(v_constName_142_);
v___x_151_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg();
return v___x_151_;
}
else
{
lean_object* v___x_152_; uint8_t v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v_a_159_; lean_object* v___x_161_; uint8_t v_isShared_162_; uint8_t v_isSharedCheck_166_; 
v___x_152_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__1, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__1_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__1);
v___x_153_ = 0;
v___x_154_ = l_Lean_MessageData_ofConstName(v_constName_142_, v___x_153_);
v___x_155_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_155_, 0, v___x_152_);
lean_ctor_set(v___x_155_, 1, v___x_154_);
v___x_156_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__3, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__3_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___closed__3);
v___x_157_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_157_, 0, v___x_155_);
lean_ctor_set(v___x_157_, 1, v___x_156_);
v___x_158_ = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(v___x_157_, v___y_143_, v___y_144_, v___y_145_, v___y_146_);
v_a_159_ = lean_ctor_get(v___x_158_, 0);
v_isSharedCheck_166_ = !lean_is_exclusive(v___x_158_);
if (v_isSharedCheck_166_ == 0)
{
v___x_161_ = v___x_158_;
v_isShared_162_ = v_isSharedCheck_166_;
goto v_resetjp_160_;
}
else
{
lean_inc(v_a_159_);
lean_dec(v___x_158_);
v___x_161_ = lean_box(0);
v_isShared_162_ = v_isSharedCheck_166_;
goto v_resetjp_160_;
}
v_resetjp_160_:
{
lean_object* v___x_164_; 
if (v_isShared_162_ == 0)
{
v___x_164_ = v___x_161_;
goto v_reusejp_163_;
}
else
{
lean_object* v_reuseFailAlloc_165_; 
v_reuseFailAlloc_165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_165_, 0, v_a_159_);
v___x_164_ = v_reuseFailAlloc_165_;
goto v_reusejp_163_;
}
v_reusejp_163_:
{
return v___x_164_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg___boxed(lean_object* v_constName_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_){
_start:
{
lean_object* v_res_173_; 
v_res_173_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg(v_constName_167_, v___y_168_, v___y_169_, v___y_170_, v___y_171_);
lean_dec(v___y_171_);
lean_dec_ref(v___y_170_);
lean_dec(v___y_169_);
lean_dec_ref(v___y_168_);
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___redArg(lean_object* v_x_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_){
_start:
{
if (lean_ptr_tag(v_x_174_) == 0)
{
lean_object* v_a_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v_a_180_ = lean_ctor_get(v_x_174_, 0);
lean_inc(v_a_180_);
lean_dec_ref_known(v_x_174_, 1);
v___x_181_ = l_Lean_stringToMessageData(v_a_180_);
v___x_182_ = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(v___x_181_, v___y_175_, v___y_176_, v___y_177_, v___y_178_);
return v___x_182_;
}
else
{
lean_object* v_a_183_; lean_object* v___x_185_; uint8_t v_isShared_186_; uint8_t v_isSharedCheck_190_; 
v_a_183_ = lean_ctor_get(v_x_174_, 0);
v_isSharedCheck_190_ = !lean_is_exclusive(v_x_174_);
if (v_isSharedCheck_190_ == 0)
{
v___x_185_ = v_x_174_;
v_isShared_186_ = v_isSharedCheck_190_;
goto v_resetjp_184_;
}
else
{
lean_inc(v_a_183_);
lean_dec(v_x_174_);
v___x_185_ = lean_box(0);
v_isShared_186_ = v_isSharedCheck_190_;
goto v_resetjp_184_;
}
v_resetjp_184_:
{
lean_object* v___x_188_; 
if (v_isShared_186_ == 0)
{
lean_ctor_set_tag(v___x_185_, 0);
v___x_188_ = v___x_185_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v_a_183_);
v___x_188_ = v_reuseFailAlloc_189_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
return v___x_188_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___redArg___boxed(lean_object* v_x_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___redArg(v_x_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_);
lean_dec(v___y_195_);
lean_dec_ref(v___y_194_);
lean_dec(v___y_193_);
lean_dec_ref(v___y_192_);
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___redArg(lean_object* v_constName_198_, uint8_t v_checkMeta_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_){
_start:
{
lean_object* v___x_205_; lean_object* v_env_206_; uint8_t v___x_207_; 
v___x_205_ = lean_st_ref_get(v___y_203_);
v_env_206_ = lean_ctor_get(v___x_205_, 0);
lean_inc_ref(v_env_206_);
lean_dec(v___x_205_);
v___x_207_ = lean_has_compile_error(v_env_206_, v_constName_198_);
lean_dec_ref(v_env_206_);
if (v___x_207_ == 0)
{
lean_object* v___x_208_; lean_object* v_env_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; 
v___x_208_ = lean_st_ref_get(v___y_203_);
v_env_209_ = lean_ctor_get(v___x_208_, 0);
lean_inc_ref(v_env_209_);
lean_dec(v___x_208_);
v___x_210_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_202_);
v___x_211_ = l_Lean_Environment_evalConst___redArg(v_env_209_, v___x_210_, v_constName_198_, v_checkMeta_199_);
lean_dec(v_constName_198_);
lean_dec_ref(v___x_210_);
lean_dec_ref(v_env_209_);
v___x_212_ = l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___redArg(v___x_211_, v___y_200_, v___y_201_, v___y_202_, v___y_203_);
return v___x_212_;
}
else
{
lean_object* v___x_213_; 
lean_inc(v_constName_198_);
v___x_213_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg(v_constName_198_, v___y_200_, v___y_201_, v___y_202_, v___y_203_);
if (lean_ptr_tag(v___x_213_) == 0)
{
lean_object* v___x_214_; lean_object* v_env_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; 
lean_dec_ref_known(v___x_213_, 1);
v___x_214_ = lean_st_ref_get(v___y_203_);
v_env_215_ = lean_ctor_get(v___x_214_, 0);
lean_inc_ref(v_env_215_);
lean_dec(v___x_214_);
v___x_216_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_202_);
v___x_217_ = l_Lean_Environment_evalConst___redArg(v_env_215_, v___x_216_, v_constName_198_, v_checkMeta_199_);
lean_dec(v_constName_198_);
lean_dec_ref(v___x_216_);
lean_dec_ref(v_env_215_);
v___x_218_ = l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___redArg(v___x_217_, v___y_200_, v___y_201_, v___y_202_, v___y_203_);
return v___x_218_;
}
else
{
lean_object* v_a_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_226_; 
lean_dec(v_constName_198_);
v_a_219_ = lean_ctor_get(v___x_213_, 0);
v_isSharedCheck_226_ = !lean_is_exclusive(v___x_213_);
if (v_isSharedCheck_226_ == 0)
{
v___x_221_ = v___x_213_;
v_isShared_222_ = v_isSharedCheck_226_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_a_219_);
lean_dec(v___x_213_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_226_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v___x_224_; 
if (v_isShared_222_ == 0)
{
v___x_224_ = v___x_221_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v_a_219_);
v___x_224_ = v_reuseFailAlloc_225_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
return v___x_224_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___redArg___boxed(lean_object* v_constName_227_, lean_object* v_checkMeta_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_){
_start:
{
uint8_t v_checkMeta_boxed_234_; lean_object* v_res_235_; 
v_checkMeta_boxed_234_ = lean_unbox(v_checkMeta_228_);
v_res_235_ = l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___redArg(v_constName_227_, v_checkMeta_boxed_234_, v___y_229_, v___y_230_, v___y_231_, v___y_232_);
lean_dec(v___y_232_);
lean_dec_ref(v___y_231_);
lean_dec(v___y_230_);
lean_dec_ref(v___y_229_);
return v_res_235_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_236_; lean_object* v___x_237_; 
v___x_236_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0);
v___x_237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_237_, 0, v___x_236_);
return v___x_237_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg(){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___closed__0);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg___boxed(lean_object* v___dummy_240_){
_start:
{
lean_object* v_res_241_; 
v_res_241_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg();
return v_res_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8(lean_object* v_o_245_, lean_object* v_k_246_, uint8_t v_v_247_){
_start:
{
lean_object* v_map_248_; uint8_t v_hasTrace_249_; lean_object* v___x_251_; uint8_t v_isShared_252_; uint8_t v_isSharedCheck_263_; 
v_map_248_ = lean_ctor_get(v_o_245_, 0);
v_hasTrace_249_ = lean_ctor_get_uint8(v_o_245_, sizeof(void*)*1);
v_isSharedCheck_263_ = !lean_is_exclusive(v_o_245_);
if (v_isSharedCheck_263_ == 0)
{
v___x_251_ = v_o_245_;
v_isShared_252_ = v_isSharedCheck_263_;
goto v_resetjp_250_;
}
else
{
lean_inc(v_map_248_);
lean_dec(v_o_245_);
v___x_251_ = lean_box(0);
v_isShared_252_ = v_isSharedCheck_263_;
goto v_resetjp_250_;
}
v_resetjp_250_:
{
lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_253_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_253_, 0, v_v_247_);
lean_inc(v_k_246_);
v___x_254_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_246_, v___x_253_, v_map_248_);
if (v_hasTrace_249_ == 0)
{
lean_object* v___x_255_; uint8_t v___x_256_; lean_object* v___x_258_; 
v___x_255_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8___closed__1));
v___x_256_ = l_Lean_Name_isPrefixOf(v___x_255_, v_k_246_);
lean_dec(v_k_246_);
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 0, v___x_254_);
v___x_258_ = v___x_251_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v___x_254_);
v___x_258_ = v_reuseFailAlloc_259_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
lean_ctor_set_uint8(v___x_258_, sizeof(void*)*1, v___x_256_);
return v___x_258_;
}
}
else
{
lean_object* v___x_261_; 
lean_dec(v_k_246_);
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 0, v___x_254_);
v___x_261_ = v___x_251_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v___x_254_);
lean_ctor_set_uint8(v_reuseFailAlloc_262_, sizeof(void*)*1, v_hasTrace_249_);
v___x_261_ = v_reuseFailAlloc_262_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
return v___x_261_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8___boxed(lean_object* v_o_264_, lean_object* v_k_265_, lean_object* v_v_266_){
_start:
{
uint8_t v_v_boxed_267_; lean_object* v_res_268_; 
v_v_boxed_267_ = lean_unbox(v_v_266_);
v_res_268_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8(v_o_264_, v_k_265_, v_v_boxed_267_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5(lean_object* v_opts_269_, lean_object* v_opt_270_, uint8_t v_val_271_){
_start:
{
lean_object* v_name_272_; lean_object* v___x_273_; 
v_name_272_ = lean_ctor_get(v_opt_270_, 0);
lean_inc(v_name_272_);
lean_dec_ref(v_opt_270_);
v___x_273_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5_spec__8(v_opts_269_, v_name_272_, v_val_271_);
return v___x_273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5___boxed(lean_object* v_opts_274_, lean_object* v_opt_275_, lean_object* v_val_276_){
_start:
{
uint8_t v_val_boxed_277_; lean_object* v_res_278_; 
v_val_boxed_277_ = lean_unbox(v_val_276_);
v_res_278_ = l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5(v_opts_274_, v_opt_275_, v_val_boxed_277_);
return v_res_278_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_evalExprCore_spec__7(lean_object* v___x_279_, lean_object* v___x_280_, lean_object* v_as_281_, size_t v_i_282_, size_t v_stop_283_){
_start:
{
uint8_t v___x_288_; 
v___x_288_ = lean_usize_dec_eq(v_i_282_, v_stop_283_);
if (v___x_288_ == 0)
{
lean_object* v___x_289_; uint8_t v___x_290_; 
v___x_289_ = lean_array_uget_borrowed(v_as_281_, v_i_282_);
v___x_290_ = l_Lean_Environment_isImportedConst(v___x_279_, v___x_289_);
if (v___x_290_ == 0)
{
lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_291_ = lean_unsigned_to_nat(0u);
v___x_292_ = lean_nat_dec_lt(v___x_291_, v___x_280_);
if (v___x_292_ == 0)
{
goto v___jp_284_;
}
else
{
return v___x_292_;
}
}
else
{
goto v___jp_284_;
}
}
else
{
uint8_t v___x_293_; 
v___x_293_ = 0;
return v___x_293_;
}
v___jp_284_:
{
size_t v___x_285_; size_t v___x_286_; 
v___x_285_ = ((size_t)1ULL);
v___x_286_ = lean_usize_add(v_i_282_, v___x_285_);
v_i_282_ = v___x_286_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_evalExprCore_spec__7___boxed(lean_object* v___x_294_, lean_object* v___x_295_, lean_object* v_as_296_, lean_object* v_i_297_, lean_object* v_stop_298_){
_start:
{
size_t v_i_boxed_299_; size_t v_stop_boxed_300_; uint8_t v_res_301_; lean_object* v_r_302_; 
v_i_boxed_299_ = lean_unbox_usize(v_i_297_);
lean_dec(v_i_297_);
v_stop_boxed_300_ = lean_unbox_usize(v_stop_298_);
lean_dec(v_stop_298_);
v_res_301_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_evalExprCore_spec__7(v___x_294_, v___x_295_, v_as_296_, v_i_boxed_299_, v_stop_boxed_300_);
lean_dec_ref(v_as_296_);
lean_dec(v___x_295_);
lean_dec_ref(v___x_294_);
v_r_302_ = lean_box(v_res_301_);
return v_r_302_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_303_; lean_object* v___x_304_; 
v___x_303_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___redArg___closed__0);
v___x_304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_304_, 0, v___x_303_);
return v___x_304_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_305_; lean_object* v___x_306_; 
v___x_305_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0);
v___x_306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_306_, 0, v___x_305_);
lean_ctor_set(v___x_306_, 1, v___x_305_);
return v___x_306_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_307_; 
v___x_307_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1___redArg();
return v___x_307_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_308_; lean_object* v___x_309_; 
v___x_308_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0);
v___x_309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_309_, 0, v___x_308_);
lean_ctor_set(v___x_309_, 1, v___x_308_);
return v___x_309_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4(void){
_start:
{
lean_object* v___x_310_; lean_object* v___x_311_; 
v___x_310_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0);
v___x_311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_311_, 0, v___x_310_);
lean_ctor_set(v___x_311_, 1, v___x_310_);
return v___x_311_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__8(void){
_start:
{
lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_316_ = lean_box(0);
v___x_317_ = lean_unsigned_to_nat(16u);
v___x_318_ = lean_mk_array(v___x_317_, v___x_316_);
return v___x_318_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__9(void){
_start:
{
lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_319_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__8, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__8_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__8);
v___x_320_ = lean_unsigned_to_nat(0u);
v___x_321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_321_, 0, v___x_320_);
lean_ctor_set(v___x_321_, 1, v___x_319_);
return v___x_321_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__11(void){
_start:
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_324_ = ((lean_object*)(l_Lean_Meta_evalExprCore___redArg___lam__0___closed__10));
v___x_325_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__9, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__9_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__9);
v___x_326_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_326_, 0, v___x_325_);
lean_ctor_set(v___x_326_, 1, v___x_325_);
lean_ctor_set(v___x_326_, 2, v___x_324_);
return v___x_326_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__13(void){
_start:
{
lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_328_ = ((lean_object*)(l_Lean_Meta_evalExprCore___redArg___lam__0___closed__12));
v___x_329_ = l_Lean_stringToMessageData(v___x_328_);
return v___x_329_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14(void){
_start:
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_330_ = lean_unsigned_to_nat(0u);
v___x_331_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0);
v___x_332_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_332_, 0, v___x_331_);
lean_ctor_set(v___x_332_, 1, v___x_331_);
lean_ctor_set(v___x_332_, 2, v___x_330_);
return v___x_332_;
}
}
static lean_object* _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__15(void){
_start:
{
lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
v___x_333_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0);
v___x_334_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4);
v___x_335_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__14);
v___x_336_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3);
v___x_337_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0);
v___x_338_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2);
v___x_339_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_339_, 0, v___x_338_);
lean_ctor_set(v___x_339_, 1, v___x_337_);
lean_ctor_set(v___x_339_, 2, v___x_336_);
lean_ctor_set(v___x_339_, 3, v___x_337_);
lean_ctor_set(v___x_339_, 4, v___x_337_);
lean_ctor_set(v___x_339_, 5, v___x_337_);
lean_ctor_set(v___x_339_, 6, v___x_335_);
lean_ctor_set(v___x_339_, 7, v___x_334_);
lean_ctor_set(v___x_339_, 8, v___x_333_);
return v___x_339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0(uint8_t v_checkMeta_340_, lean_object* v_checkType_341_, uint8_t v_safety_342_, lean_object* v_value_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_){
_start:
{
lean_object* v___y_350_; lean_object* v___y_351_; lean_object* v___y_352_; lean_object* v___y_353_; uint8_t v___y_354_; lean_object* v___y_355_; uint16_t v___y_356_; lean_object* v___y_357_; uint8_t v___y_358_; lean_object* v___y_359_; lean_object* v___y_360_; lean_object* v___y_405_; uint8_t v___y_406_; lean_object* v___y_407_; uint8_t v___y_408_; lean_object* v___y_409_; lean_object* v___y_410_; uint16_t v___y_411_; uint8_t v___y_412_; lean_object* v___y_413_; lean_object* v___y_414_; lean_object* v___y_415_; lean_object* v___y_416_; lean_object* v___y_417_; lean_object* v___y_439_; lean_object* v___y_440_; uint8_t v___y_441_; lean_object* v___y_442_; lean_object* v___y_443_; uint16_t v___y_444_; uint8_t v___y_445_; lean_object* v___y_446_; lean_object* v___y_447_; lean_object* v___y_448_; uint8_t v___y_449_; lean_object* v___y_450_; lean_object* v___y_451_; uint8_t v___y_452_; lean_object* v___y_454_; lean_object* v___y_455_; lean_object* v___y_456_; uint8_t v___y_457_; lean_object* v___y_458_; lean_object* v___y_459_; lean_object* v___y_460_; lean_object* v___y_461_; lean_object* v___y_462_; uint8_t v___y_463_; lean_object* v___y_464_; lean_object* v___y_474_; lean_object* v___y_475_; uint16_t v___y_476_; lean_object* v___y_477_; lean_object* v___y_478_; uint8_t v___y_479_; lean_object* v___y_480_; lean_object* v___y_481_; lean_object* v___y_482_; uint8_t v___y_483_; lean_object* v___y_484_; lean_object* v___y_485_; lean_object* v___y_523_; uint16_t v___y_524_; lean_object* v___y_525_; lean_object* v___y_526_; uint8_t v___y_527_; lean_object* v___y_528_; uint8_t v___y_529_; lean_object* v___y_530_; uint8_t v___y_531_; lean_object* v___y_532_; lean_object* v___y_533_; lean_object* v___y_534_; lean_object* v___y_535_; lean_object* v___y_557_; uint16_t v___y_558_; lean_object* v___y_559_; lean_object* v___y_560_; uint8_t v___y_561_; uint8_t v___y_562_; lean_object* v___y_563_; uint8_t v___y_564_; lean_object* v___y_565_; lean_object* v___y_566_; lean_object* v___y_567_; lean_object* v___y_568_; lean_object* v___y_569_; uint8_t v___y_570_; lean_object* v___y_572_; lean_object* v___y_573_; lean_object* v___y_574_; lean_object* v___y_575_; lean_object* v___y_576_; uint8_t v___y_577_; lean_object* v___y_578_; lean_object* v___y_579_; lean_object* v___y_580_; uint8_t v___y_581_; lean_object* v___y_582_; lean_object* v___y_592_; lean_object* v___y_593_; lean_object* v___y_594_; lean_object* v___y_595_; lean_object* v___y_596_; uint8_t v___y_597_; lean_object* v___y_598_; uint16_t v___y_599_; uint8_t v___y_600_; lean_object* v___y_601_; lean_object* v___y_602_; lean_object* v___y_641_; lean_object* v___y_642_; lean_object* v___y_643_; uint8_t v___y_644_; lean_object* v___y_645_; lean_object* v___y_646_; uint8_t v___y_647_; lean_object* v___y_648_; lean_object* v___y_649_; uint8_t v___y_650_; lean_object* v___y_651_; uint16_t v___y_652_; lean_object* v___y_674_; lean_object* v___y_675_; lean_object* v___y_676_; uint8_t v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; uint8_t v___y_680_; lean_object* v___y_681_; lean_object* v___y_682_; lean_object* v___y_683_; uint16_t v___y_684_; uint8_t v___y_685_; uint8_t v___y_686_; lean_object* v___y_688_; lean_object* v___y_689_; lean_object* v___y_690_; lean_object* v___y_691_; uint8_t v___y_692_; lean_object* v___y_693_; lean_object* v___y_694_; lean_object* v___y_695_; uint8_t v___y_696_; lean_object* v___y_697_; lean_object* v___y_707_; lean_object* v___y_708_; lean_object* v___y_709_; lean_object* v___y_710_; lean_object* v___y_711_; lean_object* v___y_712_; lean_object* v___y_713_; lean_object* v___y_714_; lean_object* v___y_715_; lean_object* v_nextMacroScope_848_; lean_object* v_ngen_849_; lean_object* v_auxDeclNGen_850_; lean_object* v_traceState_851_; lean_object* v_recordedDeps_852_; lean_object* v_messages_853_; lean_object* v_infoState_854_; lean_object* v_snapshotTasks_855_; lean_object* v___y_856_; lean_object* v___x_875_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; uint8_t v___x_892_; 
v___x_875_ = lean_st_ref_get(v___y_347_);
lean_inc_ref(v_value_343_);
v___x_889_ = l_Lean_Expr_getUsedConstants(v_value_343_);
v___x_890_ = lean_unsigned_to_nat(0u);
v___x_891_ = lean_array_get_size(v___x_889_);
v___x_892_ = lean_nat_dec_lt(v___x_890_, v___x_891_);
if (v___x_892_ == 0)
{
lean_dec_ref(v___x_889_);
lean_dec(v___x_875_);
goto v___jp_876_;
}
else
{
if (v___x_892_ == 0)
{
lean_dec_ref(v___x_889_);
lean_dec(v___x_875_);
goto v___jp_876_;
}
else
{
lean_object* v_env_893_; size_t v___x_894_; size_t v___x_895_; uint8_t v___x_896_; 
v_env_893_ = lean_ctor_get(v___x_875_, 0);
lean_inc_ref(v_env_893_);
lean_dec(v___x_875_);
v___x_894_ = ((size_t)0ULL);
v___x_895_ = lean_usize_of_nat(v___x_891_);
v___x_896_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_evalExprCore_spec__7(v_env_893_, v___x_891_, v___x_889_, v___x_894_, v___x_895_);
lean_dec_ref(v___x_889_);
lean_dec_ref(v_env_893_);
if (v___x_896_ == 0)
{
goto v___jp_876_;
}
else
{
goto v___jp_804_;
}
}
}
v___jp_349_:
{
lean_object* v_toCold_361_; lean_object* v_currRecDepth_362_; lean_object* v_ref_363_; uint8_t v_suppressElabErrors_364_; uint8_t v_checkDeprecated_365_; uint8_t v_isRecordingDeps_366_; lean_object* v___x_368_; uint8_t v_isShared_369_; uint8_t v_isSharedCheck_403_; 
v_toCold_361_ = lean_ctor_get(v___y_359_, 0);
v_currRecDepth_362_ = lean_ctor_get(v___y_359_, 1);
v_ref_363_ = lean_ctor_get(v___y_359_, 2);
v_suppressElabErrors_364_ = lean_ctor_get_uint8(v___y_359_, sizeof(void*)*3 + 2);
v_checkDeprecated_365_ = lean_ctor_get_uint8(v___y_359_, sizeof(void*)*3 + 3);
v_isRecordingDeps_366_ = lean_ctor_get_uint8(v___y_359_, sizeof(void*)*3 + 4);
v_isSharedCheck_403_ = !lean_is_exclusive(v___y_359_);
if (v_isSharedCheck_403_ == 0)
{
v___x_368_ = v___y_359_;
v_isShared_369_ = v_isSharedCheck_403_;
goto v_resetjp_367_;
}
else
{
lean_inc(v_ref_363_);
lean_inc(v_currRecDepth_362_);
lean_inc(v_toCold_361_);
lean_dec(v___y_359_);
v___x_368_ = lean_box(0);
v_isShared_369_ = v_isSharedCheck_403_;
goto v_resetjp_367_;
}
v_resetjp_367_:
{
lean_object* v_fileName_370_; lean_object* v_fileMap_371_; lean_object* v_currNamespace_372_; lean_object* v_openDecls_373_; lean_object* v_initHeartbeats_374_; lean_object* v_maxHeartbeats_375_; lean_object* v_quotContext_376_; lean_object* v_currMacroScope_377_; lean_object* v_cancelTk_x3f_378_; lean_object* v_inheritedTraceOptions_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_400_; 
v_fileName_370_ = lean_ctor_get(v_toCold_361_, 0);
v_fileMap_371_ = lean_ctor_get(v_toCold_361_, 1);
v_currNamespace_372_ = lean_ctor_get(v_toCold_361_, 4);
v_openDecls_373_ = lean_ctor_get(v_toCold_361_, 5);
v_initHeartbeats_374_ = lean_ctor_get(v_toCold_361_, 6);
v_maxHeartbeats_375_ = lean_ctor_get(v_toCold_361_, 7);
v_quotContext_376_ = lean_ctor_get(v_toCold_361_, 8);
v_currMacroScope_377_ = lean_ctor_get(v_toCold_361_, 9);
v_cancelTk_x3f_378_ = lean_ctor_get(v_toCold_361_, 10);
v_inheritedTraceOptions_379_ = lean_ctor_get(v_toCold_361_, 11);
v_isSharedCheck_400_ = !lean_is_exclusive(v_toCold_361_);
if (v_isSharedCheck_400_ == 0)
{
lean_object* v_unused_401_; lean_object* v_unused_402_; 
v_unused_401_ = lean_ctor_get(v_toCold_361_, 3);
lean_dec(v_unused_401_);
v_unused_402_ = lean_ctor_get(v_toCold_361_, 2);
lean_dec(v_unused_402_);
v___x_381_ = v_toCold_361_;
v_isShared_382_ = v_isSharedCheck_400_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_inheritedTraceOptions_379_);
lean_inc(v_cancelTk_x3f_378_);
lean_inc(v_currMacroScope_377_);
lean_inc(v_quotContext_376_);
lean_inc(v_maxHeartbeats_375_);
lean_inc(v_initHeartbeats_374_);
lean_inc(v_openDecls_373_);
lean_inc(v_currNamespace_372_);
lean_inc(v_fileMap_371_);
lean_inc(v_fileName_370_);
lean_dec(v_toCold_361_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_400_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v___x_383_; lean_object* v___x_385_; 
v___x_383_ = l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__3(v___y_351_, v___y_357_);
if (v_isShared_382_ == 0)
{
lean_ctor_set(v___x_381_, 3, v___x_383_);
lean_ctor_set(v___x_381_, 2, v___y_351_);
v___x_385_ = v___x_381_;
goto v_reusejp_384_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v_fileName_370_);
lean_ctor_set(v_reuseFailAlloc_399_, 1, v_fileMap_371_);
lean_ctor_set(v_reuseFailAlloc_399_, 2, v___y_351_);
lean_ctor_set(v_reuseFailAlloc_399_, 3, v___x_383_);
lean_ctor_set(v_reuseFailAlloc_399_, 4, v_currNamespace_372_);
lean_ctor_set(v_reuseFailAlloc_399_, 5, v_openDecls_373_);
lean_ctor_set(v_reuseFailAlloc_399_, 6, v_initHeartbeats_374_);
lean_ctor_set(v_reuseFailAlloc_399_, 7, v_maxHeartbeats_375_);
lean_ctor_set(v_reuseFailAlloc_399_, 8, v_quotContext_376_);
lean_ctor_set(v_reuseFailAlloc_399_, 9, v_currMacroScope_377_);
lean_ctor_set(v_reuseFailAlloc_399_, 10, v_cancelTk_x3f_378_);
lean_ctor_set(v_reuseFailAlloc_399_, 11, v_inheritedTraceOptions_379_);
v___x_385_ = v_reuseFailAlloc_399_;
goto v_reusejp_384_;
}
v_reusejp_384_:
{
lean_object* v___x_387_; 
if (v_isShared_369_ == 0)
{
lean_ctor_set(v___x_368_, 0, v___x_385_);
v___x_387_ = v___x_368_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v___x_385_);
lean_ctor_set(v_reuseFailAlloc_398_, 1, v_currRecDepth_362_);
lean_ctor_set(v_reuseFailAlloc_398_, 2, v_ref_363_);
lean_ctor_set_uint8(v_reuseFailAlloc_398_, sizeof(void*)*3 + 2, v_suppressElabErrors_364_);
lean_ctor_set_uint8(v_reuseFailAlloc_398_, sizeof(void*)*3 + 3, v_checkDeprecated_365_);
lean_ctor_set_uint8(v_reuseFailAlloc_398_, sizeof(void*)*3 + 4, v_isRecordingDeps_366_);
v___x_387_ = v_reuseFailAlloc_398_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
lean_object* v___x_388_; 
lean_ctor_set_uint16(v___x_387_, sizeof(void*)*3, v___y_356_);
v___x_388_ = l_Lean_addAndCompile(v___y_352_, v___y_354_, v___y_358_, v___x_387_, v___y_360_);
if (lean_ptr_tag(v___x_388_) == 0)
{
lean_object* v___x_389_; 
lean_dec_ref_known(v___x_388_, 1);
v___x_389_ = l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___redArg(v___y_353_, v_checkMeta_340_, v___y_350_, v___y_355_, v___x_387_, v___y_360_);
lean_dec(v___y_360_);
lean_dec_ref(v___x_387_);
lean_dec(v___y_355_);
lean_dec_ref(v___y_350_);
return v___x_389_;
}
else
{
lean_object* v_a_390_; lean_object* v___x_392_; uint8_t v_isShared_393_; uint8_t v_isSharedCheck_397_; 
lean_dec_ref(v___x_387_);
lean_dec(v___y_360_);
lean_dec(v___y_355_);
lean_dec(v___y_353_);
lean_dec_ref(v___y_350_);
v_a_390_ = lean_ctor_get(v___x_388_, 0);
v_isSharedCheck_397_ = !lean_is_exclusive(v___x_388_);
if (v_isSharedCheck_397_ == 0)
{
v___x_392_ = v___x_388_;
v_isShared_393_ = v_isSharedCheck_397_;
goto v_resetjp_391_;
}
else
{
lean_inc(v_a_390_);
lean_dec(v___x_388_);
v___x_392_ = lean_box(0);
v_isShared_393_ = v_isSharedCheck_397_;
goto v_resetjp_391_;
}
v_resetjp_391_:
{
lean_object* v___x_395_; 
if (v_isShared_393_ == 0)
{
v___x_395_ = v___x_392_;
goto v_reusejp_394_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v_a_390_);
v___x_395_ = v_reuseFailAlloc_396_;
goto v_reusejp_394_;
}
v_reusejp_394_:
{
return v___x_395_;
}
}
}
}
}
}
}
}
v___jp_404_:
{
lean_object* v___x_418_; lean_object* v_env_419_; lean_object* v_nextMacroScope_420_; lean_object* v_ngen_421_; lean_object* v_auxDeclNGen_422_; lean_object* v_traceState_423_; lean_object* v_recordedDeps_424_; lean_object* v_messages_425_; lean_object* v_infoState_426_; lean_object* v_snapshotTasks_427_; lean_object* v___x_429_; uint8_t v_isShared_430_; uint8_t v_isSharedCheck_436_; 
v___x_418_ = lean_st_ref_take(v___y_416_);
v_env_419_ = lean_ctor_get(v___x_418_, 0);
v_nextMacroScope_420_ = lean_ctor_get(v___x_418_, 1);
v_ngen_421_ = lean_ctor_get(v___x_418_, 2);
v_auxDeclNGen_422_ = lean_ctor_get(v___x_418_, 3);
v_traceState_423_ = lean_ctor_get(v___x_418_, 4);
v_recordedDeps_424_ = lean_ctor_get(v___x_418_, 6);
v_messages_425_ = lean_ctor_get(v___x_418_, 7);
v_infoState_426_ = lean_ctor_get(v___x_418_, 8);
v_snapshotTasks_427_ = lean_ctor_get(v___x_418_, 9);
v_isSharedCheck_436_ = !lean_is_exclusive(v___x_418_);
if (v_isSharedCheck_436_ == 0)
{
lean_object* v_unused_437_; 
v_unused_437_ = lean_ctor_get(v___x_418_, 5);
lean_dec(v_unused_437_);
v___x_429_ = v___x_418_;
v_isShared_430_ = v_isSharedCheck_436_;
goto v_resetjp_428_;
}
else
{
lean_inc(v_snapshotTasks_427_);
lean_inc(v_infoState_426_);
lean_inc(v_messages_425_);
lean_inc(v_recordedDeps_424_);
lean_inc(v_traceState_423_);
lean_inc(v_auxDeclNGen_422_);
lean_inc(v_ngen_421_);
lean_inc(v_nextMacroScope_420_);
lean_inc(v_env_419_);
lean_dec(v___x_418_);
v___x_429_ = lean_box(0);
v_isShared_430_ = v_isSharedCheck_436_;
goto v_resetjp_428_;
}
v_resetjp_428_:
{
lean_object* v___x_431_; lean_object* v___x_433_; 
v___x_431_ = l_Lean_Kernel_enableDiag(v_env_419_, v___y_406_);
lean_inc_ref(v___y_415_);
if (v_isShared_430_ == 0)
{
lean_ctor_set(v___x_429_, 5, v___y_415_);
lean_ctor_set(v___x_429_, 0, v___x_431_);
v___x_433_ = v___x_429_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_435_; 
v_reuseFailAlloc_435_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_435_, 0, v___x_431_);
lean_ctor_set(v_reuseFailAlloc_435_, 1, v_nextMacroScope_420_);
lean_ctor_set(v_reuseFailAlloc_435_, 2, v_ngen_421_);
lean_ctor_set(v_reuseFailAlloc_435_, 3, v_auxDeclNGen_422_);
lean_ctor_set(v_reuseFailAlloc_435_, 4, v_traceState_423_);
lean_ctor_set(v_reuseFailAlloc_435_, 5, v___y_415_);
lean_ctor_set(v_reuseFailAlloc_435_, 6, v_recordedDeps_424_);
lean_ctor_set(v_reuseFailAlloc_435_, 7, v_messages_425_);
lean_ctor_set(v_reuseFailAlloc_435_, 8, v_infoState_426_);
lean_ctor_set(v_reuseFailAlloc_435_, 9, v_snapshotTasks_427_);
v___x_433_ = v_reuseFailAlloc_435_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
lean_object* v___x_434_; 
v___x_434_ = lean_st_ref_put(v___y_416_, v___x_433_);
v___y_350_ = v___y_413_;
v___y_351_ = v___y_414_;
v___y_352_ = v___y_405_;
v___y_353_ = v___y_407_;
v___y_354_ = v___y_408_;
v___y_355_ = v___y_410_;
v___y_356_ = v___y_411_;
v___y_357_ = v___y_417_;
v___y_358_ = v___y_412_;
v___y_359_ = v___y_409_;
v___y_360_ = v___y_416_;
goto v___jp_349_;
}
}
}
v___jp_438_:
{
if (v___y_452_ == 0)
{
if (v___y_449_ == 0)
{
v___y_350_ = v___y_446_;
v___y_351_ = v___y_447_;
v___y_352_ = v___y_439_;
v___y_353_ = v___y_440_;
v___y_354_ = v___y_441_;
v___y_355_ = v___y_443_;
v___y_356_ = v___y_444_;
v___y_357_ = v___y_451_;
v___y_358_ = v___y_445_;
v___y_359_ = v___y_442_;
v___y_360_ = v___y_450_;
goto v___jp_349_;
}
else
{
v___y_405_ = v___y_439_;
v___y_406_ = v___y_452_;
v___y_407_ = v___y_440_;
v___y_408_ = v___y_441_;
v___y_409_ = v___y_442_;
v___y_410_ = v___y_443_;
v___y_411_ = v___y_444_;
v___y_412_ = v___y_445_;
v___y_413_ = v___y_446_;
v___y_414_ = v___y_447_;
v___y_415_ = v___y_448_;
v___y_416_ = v___y_450_;
v___y_417_ = v___y_451_;
goto v___jp_404_;
}
}
else
{
if (v___y_449_ == 0)
{
v___y_405_ = v___y_439_;
v___y_406_ = v___y_452_;
v___y_407_ = v___y_440_;
v___y_408_ = v___y_441_;
v___y_409_ = v___y_442_;
v___y_410_ = v___y_443_;
v___y_411_ = v___y_444_;
v___y_412_ = v___y_445_;
v___y_413_ = v___y_446_;
v___y_414_ = v___y_447_;
v___y_415_ = v___y_448_;
v___y_416_ = v___y_450_;
v___y_417_ = v___y_451_;
goto v___jp_404_;
}
else
{
v___y_350_ = v___y_446_;
v___y_351_ = v___y_447_;
v___y_352_ = v___y_439_;
v___y_353_ = v___y_440_;
v___y_354_ = v___y_441_;
v___y_355_ = v___y_443_;
v___y_356_ = v___y_444_;
v___y_357_ = v___y_451_;
v___y_358_ = v___y_445_;
v___y_359_ = v___y_442_;
v___y_360_ = v___y_450_;
goto v___jp_349_;
}
}
}
v___jp_453_:
{
uint16_t v___x_465_; lean_object* v___x_466_; lean_object* v_env_467_; uint8_t v___x_468_; uint16_t v___x_469_; uint16_t v___x_470_; uint16_t v___x_471_; uint8_t v___x_472_; 
v___x_465_ = l_Lean_OptionFlags_ofOptions(v___y_464_);
v___x_466_ = lean_st_ref_get(v___y_460_);
v_env_467_ = lean_ctor_get(v___x_466_, 0);
lean_inc_ref(v_env_467_);
lean_dec(v___x_466_);
v___x_468_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_467_);
lean_dec_ref(v_env_467_);
v___x_469_ = 512;
v___x_470_ = lean_uint16_land(v___x_465_, v___x_469_);
v___x_471_ = 0;
v___x_472_ = lean_uint16_dec_eq(v___x_470_, v___x_471_);
if (v___x_472_ == 0)
{
v___y_439_ = v___y_455_;
v___y_440_ = v___y_458_;
v___y_441_ = v___y_457_;
v___y_442_ = v___y_459_;
v___y_443_ = v___y_461_;
v___y_444_ = v___x_465_;
v___y_445_ = v___y_463_;
v___y_446_ = v___y_454_;
v___y_447_ = v___y_464_;
v___y_448_ = v___y_456_;
v___y_449_ = v___x_468_;
v___y_450_ = v___y_460_;
v___y_451_ = v___y_462_;
v___y_452_ = v___y_457_;
goto v___jp_438_;
}
else
{
v___y_439_ = v___y_455_;
v___y_440_ = v___y_458_;
v___y_441_ = v___y_457_;
v___y_442_ = v___y_459_;
v___y_443_ = v___y_461_;
v___y_444_ = v___x_465_;
v___y_445_ = v___y_463_;
v___y_446_ = v___y_454_;
v___y_447_ = v___y_464_;
v___y_448_ = v___y_456_;
v___y_449_ = v___x_468_;
v___y_450_ = v___y_460_;
v___y_451_ = v___y_462_;
v___y_452_ = v___y_463_;
goto v___jp_438_;
}
}
v___jp_473_:
{
lean_object* v_toCold_486_; lean_object* v_currRecDepth_487_; lean_object* v_ref_488_; uint8_t v_suppressElabErrors_489_; uint8_t v_checkDeprecated_490_; uint8_t v_isRecordingDeps_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_521_; 
v_toCold_486_ = lean_ctor_get(v___y_484_, 0);
v_currRecDepth_487_ = lean_ctor_get(v___y_484_, 1);
v_ref_488_ = lean_ctor_get(v___y_484_, 2);
v_suppressElabErrors_489_ = lean_ctor_get_uint8(v___y_484_, sizeof(void*)*3 + 2);
v_checkDeprecated_490_ = lean_ctor_get_uint8(v___y_484_, sizeof(void*)*3 + 3);
v_isRecordingDeps_491_ = lean_ctor_get_uint8(v___y_484_, sizeof(void*)*3 + 4);
v_isSharedCheck_521_ = !lean_is_exclusive(v___y_484_);
if (v_isSharedCheck_521_ == 0)
{
v___x_493_ = v___y_484_;
v_isShared_494_ = v_isSharedCheck_521_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_ref_488_);
lean_inc(v_currRecDepth_487_);
lean_inc(v_toCold_486_);
lean_dec(v___y_484_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_521_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v_fileName_495_; lean_object* v_fileMap_496_; lean_object* v_currNamespace_497_; lean_object* v_openDecls_498_; lean_object* v_initHeartbeats_499_; lean_object* v_maxHeartbeats_500_; lean_object* v_quotContext_501_; lean_object* v_currMacroScope_502_; lean_object* v_cancelTk_x3f_503_; lean_object* v_inheritedTraceOptions_504_; lean_object* v___x_506_; uint8_t v_isShared_507_; uint8_t v_isSharedCheck_518_; 
v_fileName_495_ = lean_ctor_get(v_toCold_486_, 0);
v_fileMap_496_ = lean_ctor_get(v_toCold_486_, 1);
v_currNamespace_497_ = lean_ctor_get(v_toCold_486_, 4);
v_openDecls_498_ = lean_ctor_get(v_toCold_486_, 5);
v_initHeartbeats_499_ = lean_ctor_get(v_toCold_486_, 6);
v_maxHeartbeats_500_ = lean_ctor_get(v_toCold_486_, 7);
v_quotContext_501_ = lean_ctor_get(v_toCold_486_, 8);
v_currMacroScope_502_ = lean_ctor_get(v_toCold_486_, 9);
v_cancelTk_x3f_503_ = lean_ctor_get(v_toCold_486_, 10);
v_inheritedTraceOptions_504_ = lean_ctor_get(v_toCold_486_, 11);
v_isSharedCheck_518_ = !lean_is_exclusive(v_toCold_486_);
if (v_isSharedCheck_518_ == 0)
{
lean_object* v_unused_519_; lean_object* v_unused_520_; 
v_unused_519_ = lean_ctor_get(v_toCold_486_, 3);
lean_dec(v_unused_519_);
v_unused_520_ = lean_ctor_get(v_toCold_486_, 2);
lean_dec(v_unused_520_);
v___x_506_ = v_toCold_486_;
v_isShared_507_ = v_isSharedCheck_518_;
goto v_resetjp_505_;
}
else
{
lean_inc(v_inheritedTraceOptions_504_);
lean_inc(v_cancelTk_x3f_503_);
lean_inc(v_currMacroScope_502_);
lean_inc(v_quotContext_501_);
lean_inc(v_maxHeartbeats_500_);
lean_inc(v_initHeartbeats_499_);
lean_inc(v_openDecls_498_);
lean_inc(v_currNamespace_497_);
lean_inc(v_fileMap_496_);
lean_inc(v_fileName_495_);
lean_dec(v_toCold_486_);
v___x_506_ = lean_box(0);
v_isShared_507_ = v_isSharedCheck_518_;
goto v_resetjp_505_;
}
v_resetjp_505_:
{
lean_object* v___x_508_; lean_object* v___x_510_; 
v___x_508_ = l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__3(v___y_482_, v___y_481_);
lean_inc_ref(v___y_482_);
if (v_isShared_507_ == 0)
{
lean_ctor_set(v___x_506_, 3, v___x_508_);
lean_ctor_set(v___x_506_, 2, v___y_482_);
v___x_510_ = v___x_506_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v_fileName_495_);
lean_ctor_set(v_reuseFailAlloc_517_, 1, v_fileMap_496_);
lean_ctor_set(v_reuseFailAlloc_517_, 2, v___y_482_);
lean_ctor_set(v_reuseFailAlloc_517_, 3, v___x_508_);
lean_ctor_set(v_reuseFailAlloc_517_, 4, v_currNamespace_497_);
lean_ctor_set(v_reuseFailAlloc_517_, 5, v_openDecls_498_);
lean_ctor_set(v_reuseFailAlloc_517_, 6, v_initHeartbeats_499_);
lean_ctor_set(v_reuseFailAlloc_517_, 7, v_maxHeartbeats_500_);
lean_ctor_set(v_reuseFailAlloc_517_, 8, v_quotContext_501_);
lean_ctor_set(v_reuseFailAlloc_517_, 9, v_currMacroScope_502_);
lean_ctor_set(v_reuseFailAlloc_517_, 10, v_cancelTk_x3f_503_);
lean_ctor_set(v_reuseFailAlloc_517_, 11, v_inheritedTraceOptions_504_);
v___x_510_ = v_reuseFailAlloc_517_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
lean_object* v___x_512_; 
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 0, v___x_510_);
v___x_512_ = v___x_493_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v___x_510_);
lean_ctor_set(v_reuseFailAlloc_516_, 1, v_currRecDepth_487_);
lean_ctor_set(v_reuseFailAlloc_516_, 2, v_ref_488_);
lean_ctor_set_uint8(v_reuseFailAlloc_516_, sizeof(void*)*3 + 2, v_suppressElabErrors_489_);
lean_ctor_set_uint8(v_reuseFailAlloc_516_, sizeof(void*)*3 + 3, v_checkDeprecated_490_);
lean_ctor_set_uint8(v_reuseFailAlloc_516_, sizeof(void*)*3 + 4, v_isRecordingDeps_491_);
v___x_512_ = v_reuseFailAlloc_516_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
lean_ctor_set_uint16(v___x_512_, sizeof(void*)*3, v___y_476_);
if (v_isRecordingDeps_491_ == 0)
{
lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_513_ = l_Lean_Compiler_compiler_relaxedMetaCheck;
v___x_514_ = l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5(v___y_482_, v___x_513_, v___y_479_);
v___y_454_ = v___y_474_;
v___y_455_ = v___y_475_;
v___y_456_ = v___y_477_;
v___y_457_ = v___y_479_;
v___y_458_ = v___y_478_;
v___y_459_ = v___x_512_;
v___y_460_ = v___y_485_;
v___y_461_ = v___y_480_;
v___y_462_ = v___y_481_;
v___y_463_ = v___y_483_;
v___y_464_ = v___x_514_;
goto v___jp_453_;
}
else
{
lean_object* v___x_515_; 
v___x_515_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v___y_482_);
v___y_454_ = v___y_474_;
v___y_455_ = v___y_475_;
v___y_456_ = v___y_477_;
v___y_457_ = v___y_479_;
v___y_458_ = v___y_478_;
v___y_459_ = v___x_512_;
v___y_460_ = v___y_485_;
v___y_461_ = v___y_480_;
v___y_462_ = v___y_481_;
v___y_463_ = v___y_483_;
v___y_464_ = v___x_515_;
goto v___jp_453_;
}
}
}
}
}
}
v___jp_522_:
{
lean_object* v___x_536_; lean_object* v_env_537_; lean_object* v_nextMacroScope_538_; lean_object* v_ngen_539_; lean_object* v_auxDeclNGen_540_; lean_object* v_traceState_541_; lean_object* v_recordedDeps_542_; lean_object* v_messages_543_; lean_object* v_infoState_544_; lean_object* v_snapshotTasks_545_; lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_554_; 
v___x_536_ = lean_st_ref_take(v___y_532_);
v_env_537_ = lean_ctor_get(v___x_536_, 0);
v_nextMacroScope_538_ = lean_ctor_get(v___x_536_, 1);
v_ngen_539_ = lean_ctor_get(v___x_536_, 2);
v_auxDeclNGen_540_ = lean_ctor_get(v___x_536_, 3);
v_traceState_541_ = lean_ctor_get(v___x_536_, 4);
v_recordedDeps_542_ = lean_ctor_get(v___x_536_, 6);
v_messages_543_ = lean_ctor_get(v___x_536_, 7);
v_infoState_544_ = lean_ctor_get(v___x_536_, 8);
v_snapshotTasks_545_ = lean_ctor_get(v___x_536_, 9);
v_isSharedCheck_554_ = !lean_is_exclusive(v___x_536_);
if (v_isSharedCheck_554_ == 0)
{
lean_object* v_unused_555_; 
v_unused_555_ = lean_ctor_get(v___x_536_, 5);
lean_dec(v_unused_555_);
v___x_547_ = v___x_536_;
v_isShared_548_ = v_isSharedCheck_554_;
goto v_resetjp_546_;
}
else
{
lean_inc(v_snapshotTasks_545_);
lean_inc(v_infoState_544_);
lean_inc(v_messages_543_);
lean_inc(v_recordedDeps_542_);
lean_inc(v_traceState_541_);
lean_inc(v_auxDeclNGen_540_);
lean_inc(v_ngen_539_);
lean_inc(v_nextMacroScope_538_);
lean_inc(v_env_537_);
lean_dec(v___x_536_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_554_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v___x_549_; lean_object* v___x_551_; 
v___x_549_ = l_Lean_Kernel_enableDiag(v_env_537_, v___y_531_);
lean_inc_ref(v___y_533_);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 5, v___y_533_);
lean_ctor_set(v___x_547_, 0, v___x_549_);
v___x_551_ = v___x_547_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v___x_549_);
lean_ctor_set(v_reuseFailAlloc_553_, 1, v_nextMacroScope_538_);
lean_ctor_set(v_reuseFailAlloc_553_, 2, v_ngen_539_);
lean_ctor_set(v_reuseFailAlloc_553_, 3, v_auxDeclNGen_540_);
lean_ctor_set(v_reuseFailAlloc_553_, 4, v_traceState_541_);
lean_ctor_set(v_reuseFailAlloc_553_, 5, v___y_533_);
lean_ctor_set(v_reuseFailAlloc_553_, 6, v_recordedDeps_542_);
lean_ctor_set(v_reuseFailAlloc_553_, 7, v_messages_543_);
lean_ctor_set(v_reuseFailAlloc_553_, 8, v_infoState_544_);
lean_ctor_set(v_reuseFailAlloc_553_, 9, v_snapshotTasks_545_);
v___x_551_ = v_reuseFailAlloc_553_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
lean_object* v___x_552_; 
v___x_552_ = lean_st_ref_put(v___y_532_, v___x_551_);
v___y_474_ = v___y_530_;
v___y_475_ = v___y_523_;
v___y_476_ = v___y_524_;
v___y_477_ = v___y_533_;
v___y_478_ = v___y_526_;
v___y_479_ = v___y_527_;
v___y_480_ = v___y_528_;
v___y_481_ = v___y_534_;
v___y_482_ = v___y_535_;
v___y_483_ = v___y_529_;
v___y_484_ = v___y_525_;
v___y_485_ = v___y_532_;
goto v___jp_473_;
}
}
}
v___jp_556_:
{
if (v___y_570_ == 0)
{
if (v___y_562_ == 0)
{
v___y_474_ = v___y_565_;
v___y_475_ = v___y_557_;
v___y_476_ = v___y_558_;
v___y_477_ = v___y_567_;
v___y_478_ = v___y_560_;
v___y_479_ = v___y_561_;
v___y_480_ = v___y_563_;
v___y_481_ = v___y_568_;
v___y_482_ = v___y_569_;
v___y_483_ = v___y_564_;
v___y_484_ = v___y_559_;
v___y_485_ = v___y_566_;
goto v___jp_473_;
}
else
{
v___y_523_ = v___y_557_;
v___y_524_ = v___y_558_;
v___y_525_ = v___y_559_;
v___y_526_ = v___y_560_;
v___y_527_ = v___y_561_;
v___y_528_ = v___y_563_;
v___y_529_ = v___y_564_;
v___y_530_ = v___y_565_;
v___y_531_ = v___y_570_;
v___y_532_ = v___y_566_;
v___y_533_ = v___y_567_;
v___y_534_ = v___y_568_;
v___y_535_ = v___y_569_;
goto v___jp_522_;
}
}
else
{
if (v___y_562_ == 0)
{
v___y_523_ = v___y_557_;
v___y_524_ = v___y_558_;
v___y_525_ = v___y_559_;
v___y_526_ = v___y_560_;
v___y_527_ = v___y_561_;
v___y_528_ = v___y_563_;
v___y_529_ = v___y_564_;
v___y_530_ = v___y_565_;
v___y_531_ = v___y_570_;
v___y_532_ = v___y_566_;
v___y_533_ = v___y_567_;
v___y_534_ = v___y_568_;
v___y_535_ = v___y_569_;
goto v___jp_522_;
}
else
{
v___y_474_ = v___y_565_;
v___y_475_ = v___y_557_;
v___y_476_ = v___y_558_;
v___y_477_ = v___y_567_;
v___y_478_ = v___y_560_;
v___y_479_ = v___y_561_;
v___y_480_ = v___y_563_;
v___y_481_ = v___y_568_;
v___y_482_ = v___y_569_;
v___y_483_ = v___y_564_;
v___y_484_ = v___y_559_;
v___y_485_ = v___y_566_;
goto v___jp_473_;
}
}
}
v___jp_571_:
{
uint16_t v___x_583_; lean_object* v___x_584_; lean_object* v_env_585_; uint8_t v___x_586_; uint16_t v___x_587_; uint16_t v___x_588_; uint16_t v___x_589_; uint8_t v___x_590_; 
v___x_583_ = l_Lean_OptionFlags_ofOptions(v___y_582_);
v___x_584_ = lean_st_ref_get(v___y_574_);
v_env_585_ = lean_ctor_get(v___x_584_, 0);
lean_inc_ref(v_env_585_);
lean_dec(v___x_584_);
v___x_586_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_585_);
lean_dec_ref(v_env_585_);
v___x_587_ = 512;
v___x_588_ = lean_uint16_land(v___x_583_, v___x_587_);
v___x_589_ = 0;
v___x_590_ = lean_uint16_dec_eq(v___x_588_, v___x_589_);
if (v___x_590_ == 0)
{
v___y_557_ = v___y_573_;
v___y_558_ = v___x_583_;
v___y_559_ = v___y_576_;
v___y_560_ = v___y_578_;
v___y_561_ = v___y_577_;
v___y_562_ = v___x_586_;
v___y_563_ = v___y_579_;
v___y_564_ = v___y_581_;
v___y_565_ = v___y_572_;
v___y_566_ = v___y_574_;
v___y_567_ = v___y_575_;
v___y_568_ = v___y_580_;
v___y_569_ = v___y_582_;
v___y_570_ = v___y_577_;
goto v___jp_556_;
}
else
{
v___y_557_ = v___y_573_;
v___y_558_ = v___x_583_;
v___y_559_ = v___y_576_;
v___y_560_ = v___y_578_;
v___y_561_ = v___y_577_;
v___y_562_ = v___x_586_;
v___y_563_ = v___y_579_;
v___y_564_ = v___y_581_;
v___y_565_ = v___y_572_;
v___y_566_ = v___y_574_;
v___y_567_ = v___y_575_;
v___y_568_ = v___y_580_;
v___y_569_ = v___y_582_;
v___y_570_ = v___y_581_;
goto v___jp_556_;
}
}
v___jp_591_:
{
lean_object* v_toCold_603_; lean_object* v_currRecDepth_604_; lean_object* v_ref_605_; uint8_t v_suppressElabErrors_606_; uint8_t v_checkDeprecated_607_; uint8_t v_isRecordingDeps_608_; lean_object* v___x_610_; uint8_t v_isShared_611_; uint8_t v_isSharedCheck_639_; 
v_toCold_603_ = lean_ctor_get(v___y_601_, 0);
v_currRecDepth_604_ = lean_ctor_get(v___y_601_, 1);
v_ref_605_ = lean_ctor_get(v___y_601_, 2);
v_suppressElabErrors_606_ = lean_ctor_get_uint8(v___y_601_, sizeof(void*)*3 + 2);
v_checkDeprecated_607_ = lean_ctor_get_uint8(v___y_601_, sizeof(void*)*3 + 3);
v_isRecordingDeps_608_ = lean_ctor_get_uint8(v___y_601_, sizeof(void*)*3 + 4);
v_isSharedCheck_639_ = !lean_is_exclusive(v___y_601_);
if (v_isSharedCheck_639_ == 0)
{
v___x_610_ = v___y_601_;
v_isShared_611_ = v_isSharedCheck_639_;
goto v_resetjp_609_;
}
else
{
lean_inc(v_ref_605_);
lean_inc(v_currRecDepth_604_);
lean_inc(v_toCold_603_);
lean_dec(v___y_601_);
v___x_610_ = lean_box(0);
v_isShared_611_ = v_isSharedCheck_639_;
goto v_resetjp_609_;
}
v_resetjp_609_:
{
lean_object* v_fileName_612_; lean_object* v_fileMap_613_; lean_object* v_currNamespace_614_; lean_object* v_openDecls_615_; lean_object* v_initHeartbeats_616_; lean_object* v_maxHeartbeats_617_; lean_object* v_quotContext_618_; lean_object* v_currMacroScope_619_; lean_object* v_cancelTk_x3f_620_; lean_object* v_inheritedTraceOptions_621_; lean_object* v___x_623_; uint8_t v_isShared_624_; uint8_t v_isSharedCheck_636_; 
v_fileName_612_ = lean_ctor_get(v_toCold_603_, 0);
v_fileMap_613_ = lean_ctor_get(v_toCold_603_, 1);
v_currNamespace_614_ = lean_ctor_get(v_toCold_603_, 4);
v_openDecls_615_ = lean_ctor_get(v_toCold_603_, 5);
v_initHeartbeats_616_ = lean_ctor_get(v_toCold_603_, 6);
v_maxHeartbeats_617_ = lean_ctor_get(v_toCold_603_, 7);
v_quotContext_618_ = lean_ctor_get(v_toCold_603_, 8);
v_currMacroScope_619_ = lean_ctor_get(v_toCold_603_, 9);
v_cancelTk_x3f_620_ = lean_ctor_get(v_toCold_603_, 10);
v_inheritedTraceOptions_621_ = lean_ctor_get(v_toCold_603_, 11);
v_isSharedCheck_636_ = !lean_is_exclusive(v_toCold_603_);
if (v_isSharedCheck_636_ == 0)
{
lean_object* v_unused_637_; lean_object* v_unused_638_; 
v_unused_637_ = lean_ctor_get(v_toCold_603_, 3);
lean_dec(v_unused_637_);
v_unused_638_ = lean_ctor_get(v_toCold_603_, 2);
lean_dec(v_unused_638_);
v___x_623_ = v_toCold_603_;
v_isShared_624_ = v_isSharedCheck_636_;
goto v_resetjp_622_;
}
else
{
lean_inc(v_inheritedTraceOptions_621_);
lean_inc(v_cancelTk_x3f_620_);
lean_inc(v_currMacroScope_619_);
lean_inc(v_quotContext_618_);
lean_inc(v_maxHeartbeats_617_);
lean_inc(v_initHeartbeats_616_);
lean_inc(v_openDecls_615_);
lean_inc(v_currNamespace_614_);
lean_inc(v_fileMap_613_);
lean_inc(v_fileName_612_);
lean_dec(v_toCold_603_);
v___x_623_ = lean_box(0);
v_isShared_624_ = v_isSharedCheck_636_;
goto v_resetjp_622_;
}
v_resetjp_622_:
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_628_; 
v___x_625_ = l_Lean_maxRecDepth;
v___x_626_ = l_Lean_Option_get___at___00Lean_Meta_evalExprCore_spec__3(v___y_595_, v___x_625_);
lean_inc_ref(v___y_595_);
if (v_isShared_624_ == 0)
{
lean_ctor_set(v___x_623_, 3, v___x_626_);
lean_ctor_set(v___x_623_, 2, v___y_595_);
v___x_628_ = v___x_623_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v_fileName_612_);
lean_ctor_set(v_reuseFailAlloc_635_, 1, v_fileMap_613_);
lean_ctor_set(v_reuseFailAlloc_635_, 2, v___y_595_);
lean_ctor_set(v_reuseFailAlloc_635_, 3, v___x_626_);
lean_ctor_set(v_reuseFailAlloc_635_, 4, v_currNamespace_614_);
lean_ctor_set(v_reuseFailAlloc_635_, 5, v_openDecls_615_);
lean_ctor_set(v_reuseFailAlloc_635_, 6, v_initHeartbeats_616_);
lean_ctor_set(v_reuseFailAlloc_635_, 7, v_maxHeartbeats_617_);
lean_ctor_set(v_reuseFailAlloc_635_, 8, v_quotContext_618_);
lean_ctor_set(v_reuseFailAlloc_635_, 9, v_currMacroScope_619_);
lean_ctor_set(v_reuseFailAlloc_635_, 10, v_cancelTk_x3f_620_);
lean_ctor_set(v_reuseFailAlloc_635_, 11, v_inheritedTraceOptions_621_);
v___x_628_ = v_reuseFailAlloc_635_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
lean_object* v___x_630_; 
if (v_isShared_611_ == 0)
{
lean_ctor_set(v___x_610_, 0, v___x_628_);
v___x_630_ = v___x_610_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_634_; 
v_reuseFailAlloc_634_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_634_, 0, v___x_628_);
lean_ctor_set(v_reuseFailAlloc_634_, 1, v_currRecDepth_604_);
lean_ctor_set(v_reuseFailAlloc_634_, 2, v_ref_605_);
lean_ctor_set_uint8(v_reuseFailAlloc_634_, sizeof(void*)*3 + 2, v_suppressElabErrors_606_);
lean_ctor_set_uint8(v_reuseFailAlloc_634_, sizeof(void*)*3 + 3, v_checkDeprecated_607_);
lean_ctor_set_uint8(v_reuseFailAlloc_634_, sizeof(void*)*3 + 4, v_isRecordingDeps_608_);
v___x_630_ = v_reuseFailAlloc_634_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
lean_ctor_set_uint16(v___x_630_, sizeof(void*)*3, v___y_599_);
if (v_isRecordingDeps_608_ == 0)
{
lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_631_ = l_Lean_Compiler_compiler_postponeCompile;
v___x_632_ = l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5(v___y_595_, v___x_631_, v_isRecordingDeps_608_);
v___y_572_ = v___y_592_;
v___y_573_ = v___y_593_;
v___y_574_ = v___y_602_;
v___y_575_ = v___y_594_;
v___y_576_ = v___x_630_;
v___y_577_ = v___y_597_;
v___y_578_ = v___y_596_;
v___y_579_ = v___y_598_;
v___y_580_ = v___x_625_;
v___y_581_ = v___y_600_;
v___y_582_ = v___x_632_;
goto v___jp_571_;
}
else
{
lean_object* v___x_633_; 
v___x_633_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v___y_595_);
v___y_572_ = v___y_592_;
v___y_573_ = v___y_593_;
v___y_574_ = v___y_602_;
v___y_575_ = v___y_594_;
v___y_576_ = v___x_630_;
v___y_577_ = v___y_597_;
v___y_578_ = v___y_596_;
v___y_579_ = v___y_598_;
v___y_580_ = v___x_625_;
v___y_581_ = v___y_600_;
v___y_582_ = v___x_633_;
goto v___jp_571_;
}
}
}
}
}
}
v___jp_640_:
{
lean_object* v___x_653_; lean_object* v_env_654_; lean_object* v_nextMacroScope_655_; lean_object* v_ngen_656_; lean_object* v_auxDeclNGen_657_; lean_object* v_traceState_658_; lean_object* v_recordedDeps_659_; lean_object* v_messages_660_; lean_object* v_infoState_661_; lean_object* v_snapshotTasks_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_671_; 
v___x_653_ = lean_st_ref_take(v___y_649_);
v_env_654_ = lean_ctor_get(v___x_653_, 0);
v_nextMacroScope_655_ = lean_ctor_get(v___x_653_, 1);
v_ngen_656_ = lean_ctor_get(v___x_653_, 2);
v_auxDeclNGen_657_ = lean_ctor_get(v___x_653_, 3);
v_traceState_658_ = lean_ctor_get(v___x_653_, 4);
v_recordedDeps_659_ = lean_ctor_get(v___x_653_, 6);
v_messages_660_ = lean_ctor_get(v___x_653_, 7);
v_infoState_661_ = lean_ctor_get(v___x_653_, 8);
v_snapshotTasks_662_ = lean_ctor_get(v___x_653_, 9);
v_isSharedCheck_671_ = !lean_is_exclusive(v___x_653_);
if (v_isSharedCheck_671_ == 0)
{
lean_object* v_unused_672_; 
v_unused_672_ = lean_ctor_get(v___x_653_, 5);
lean_dec(v_unused_672_);
v___x_664_ = v___x_653_;
v_isShared_665_ = v_isSharedCheck_671_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_snapshotTasks_662_);
lean_inc(v_infoState_661_);
lean_inc(v_messages_660_);
lean_inc(v_recordedDeps_659_);
lean_inc(v_traceState_658_);
lean_inc(v_auxDeclNGen_657_);
lean_inc(v_ngen_656_);
lean_inc(v_nextMacroScope_655_);
lean_inc(v_env_654_);
lean_dec(v___x_653_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_671_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v___x_666_; lean_object* v___x_668_; 
v___x_666_ = l_Lean_Kernel_enableDiag(v_env_654_, v___y_650_);
lean_inc_ref(v___y_651_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 5, v___y_651_);
lean_ctor_set(v___x_664_, 0, v___x_666_);
v___x_668_ = v___x_664_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v___x_666_);
lean_ctor_set(v_reuseFailAlloc_670_, 1, v_nextMacroScope_655_);
lean_ctor_set(v_reuseFailAlloc_670_, 2, v_ngen_656_);
lean_ctor_set(v_reuseFailAlloc_670_, 3, v_auxDeclNGen_657_);
lean_ctor_set(v_reuseFailAlloc_670_, 4, v_traceState_658_);
lean_ctor_set(v_reuseFailAlloc_670_, 5, v___y_651_);
lean_ctor_set(v_reuseFailAlloc_670_, 6, v_recordedDeps_659_);
lean_ctor_set(v_reuseFailAlloc_670_, 7, v_messages_660_);
lean_ctor_set(v_reuseFailAlloc_670_, 8, v_infoState_661_);
lean_ctor_set(v_reuseFailAlloc_670_, 9, v_snapshotTasks_662_);
v___x_668_ = v_reuseFailAlloc_670_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
lean_object* v___x_669_; 
v___x_669_ = lean_st_ref_put(v___y_649_, v___x_668_);
v___y_592_ = v___y_648_;
v___y_593_ = v___y_641_;
v___y_594_ = v___y_651_;
v___y_595_ = v___y_642_;
v___y_596_ = v___y_643_;
v___y_597_ = v___y_644_;
v___y_598_ = v___y_646_;
v___y_599_ = v___y_652_;
v___y_600_ = v___y_647_;
v___y_601_ = v___y_645_;
v___y_602_ = v___y_649_;
goto v___jp_591_;
}
}
}
v___jp_673_:
{
if (v___y_686_ == 0)
{
if (v___y_685_ == 0)
{
v___y_592_ = v___y_681_;
v___y_593_ = v___y_674_;
v___y_594_ = v___y_683_;
v___y_595_ = v___y_675_;
v___y_596_ = v___y_676_;
v___y_597_ = v___y_677_;
v___y_598_ = v___y_679_;
v___y_599_ = v___y_684_;
v___y_600_ = v___y_680_;
v___y_601_ = v___y_678_;
v___y_602_ = v___y_682_;
goto v___jp_591_;
}
else
{
v___y_641_ = v___y_674_;
v___y_642_ = v___y_675_;
v___y_643_ = v___y_676_;
v___y_644_ = v___y_677_;
v___y_645_ = v___y_678_;
v___y_646_ = v___y_679_;
v___y_647_ = v___y_680_;
v___y_648_ = v___y_681_;
v___y_649_ = v___y_682_;
v___y_650_ = v___y_686_;
v___y_651_ = v___y_683_;
v___y_652_ = v___y_684_;
goto v___jp_640_;
}
}
else
{
if (v___y_685_ == 0)
{
v___y_641_ = v___y_674_;
v___y_642_ = v___y_675_;
v___y_643_ = v___y_676_;
v___y_644_ = v___y_677_;
v___y_645_ = v___y_678_;
v___y_646_ = v___y_679_;
v___y_647_ = v___y_680_;
v___y_648_ = v___y_681_;
v___y_649_ = v___y_682_;
v___y_650_ = v___y_686_;
v___y_651_ = v___y_683_;
v___y_652_ = v___y_684_;
goto v___jp_640_;
}
else
{
v___y_592_ = v___y_681_;
v___y_593_ = v___y_674_;
v___y_594_ = v___y_683_;
v___y_595_ = v___y_675_;
v___y_596_ = v___y_676_;
v___y_597_ = v___y_677_;
v___y_598_ = v___y_679_;
v___y_599_ = v___y_684_;
v___y_600_ = v___y_680_;
v___y_601_ = v___y_678_;
v___y_602_ = v___y_682_;
goto v___jp_591_;
}
}
}
v___jp_687_:
{
uint16_t v___x_698_; lean_object* v___x_699_; lean_object* v_env_700_; uint8_t v___x_701_; uint16_t v___x_702_; uint16_t v___x_703_; uint16_t v___x_704_; uint8_t v___x_705_; 
v___x_698_ = l_Lean_OptionFlags_ofOptions(v___y_697_);
v___x_699_ = lean_st_ref_get(v___y_690_);
v_env_700_ = lean_ctor_get(v___x_699_, 0);
lean_inc_ref(v_env_700_);
lean_dec(v___x_699_);
v___x_701_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_700_);
lean_dec_ref(v_env_700_);
v___x_702_ = 512;
v___x_703_ = lean_uint16_land(v___x_698_, v___x_702_);
v___x_704_ = 0;
v___x_705_ = lean_uint16_dec_eq(v___x_703_, v___x_704_);
if (v___x_705_ == 0)
{
v___y_674_ = v___y_689_;
v___y_675_ = v___y_697_;
v___y_676_ = v___y_693_;
v___y_677_ = v___y_692_;
v___y_678_ = v___y_694_;
v___y_679_ = v___y_695_;
v___y_680_ = v___y_696_;
v___y_681_ = v___y_688_;
v___y_682_ = v___y_690_;
v___y_683_ = v___y_691_;
v___y_684_ = v___x_698_;
v___y_685_ = v___x_701_;
v___y_686_ = v___y_692_;
goto v___jp_673_;
}
else
{
v___y_674_ = v___y_689_;
v___y_675_ = v___y_697_;
v___y_676_ = v___y_693_;
v___y_677_ = v___y_692_;
v___y_678_ = v___y_694_;
v___y_679_ = v___y_695_;
v___y_680_ = v___y_696_;
v___y_681_ = v___y_688_;
v___y_682_ = v___y_690_;
v___y_683_ = v___y_691_;
v___y_684_ = v___x_698_;
v___y_685_ = v___x_701_;
v___y_686_ = v___y_696_;
goto v___jp_673_;
}
}
v___jp_706_:
{
lean_object* v___x_716_; 
lean_inc_ref(v___y_708_);
v___x_716_ = lean_infer_type(v___y_708_, v___y_712_, v___y_713_, v___y_714_, v___y_715_);
if (lean_ptr_tag(v___x_716_) == 0)
{
lean_object* v_a_717_; lean_object* v___x_718_; 
v_a_717_ = lean_ctor_get(v___x_716_, 0);
lean_inc_n(v_a_717_, 2);
lean_dec_ref_known(v___x_716_, 1);
lean_inc(v___y_715_);
lean_inc_ref(v___y_714_);
lean_inc(v___y_713_);
lean_inc_ref(v___y_712_);
v___x_718_ = lean_apply_6(v_checkType_341_, v_a_717_, v___y_712_, v___y_713_, v___y_714_, v___y_715_, lean_box(0));
if (lean_ptr_tag(v___x_718_) == 0)
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v_env_726_; lean_object* v_nextMacroScope_727_; lean_object* v_ngen_728_; lean_object* v_auxDeclNGen_729_; lean_object* v_traceState_730_; lean_object* v_recordedDeps_731_; lean_object* v_messages_732_; lean_object* v_infoState_733_; lean_object* v_snapshotTasks_734_; lean_object* v___x_736_; uint8_t v_isShared_737_; uint8_t v_isSharedCheck_786_; 
lean_dec_ref_known(v___x_718_, 1);
v___x_719_ = lean_array_to_list(v___y_711_);
lean_inc_n(v___y_710_, 2);
v___x_720_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_720_, 0, v___y_710_);
lean_ctor_set(v___x_720_, 1, v___x_719_);
lean_ctor_set(v___x_720_, 2, v_a_717_);
v___x_721_ = lean_box(0);
lean_inc(v___y_707_);
v___x_722_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_722_, 0, v___y_710_);
lean_ctor_set(v___x_722_, 1, v___y_707_);
v___x_723_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_723_, 0, v___x_720_);
lean_ctor_set(v___x_723_, 1, v___y_708_);
lean_ctor_set(v___x_723_, 2, v___x_721_);
lean_ctor_set(v___x_723_, 3, v___x_722_);
lean_ctor_set_uint8(v___x_723_, sizeof(void*)*4, v_safety_342_);
v___x_724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_724_, 0, v___x_723_);
v___x_725_ = lean_st_ref_take(v___y_715_);
v_env_726_ = lean_ctor_get(v___x_725_, 0);
v_nextMacroScope_727_ = lean_ctor_get(v___x_725_, 1);
v_ngen_728_ = lean_ctor_get(v___x_725_, 2);
v_auxDeclNGen_729_ = lean_ctor_get(v___x_725_, 3);
v_traceState_730_ = lean_ctor_get(v___x_725_, 4);
v_recordedDeps_731_ = lean_ctor_get(v___x_725_, 6);
v_messages_732_ = lean_ctor_get(v___x_725_, 7);
v_infoState_733_ = lean_ctor_get(v___x_725_, 8);
v_snapshotTasks_734_ = lean_ctor_get(v___x_725_, 9);
v_isSharedCheck_786_ = !lean_is_exclusive(v___x_725_);
if (v_isSharedCheck_786_ == 0)
{
lean_object* v_unused_787_; 
v_unused_787_ = lean_ctor_get(v___x_725_, 5);
lean_dec(v_unused_787_);
v___x_736_ = v___x_725_;
v_isShared_737_ = v_isSharedCheck_786_;
goto v_resetjp_735_;
}
else
{
lean_inc(v_snapshotTasks_734_);
lean_inc(v_infoState_733_);
lean_inc(v_messages_732_);
lean_inc(v_recordedDeps_731_);
lean_inc(v_traceState_730_);
lean_inc(v_auxDeclNGen_729_);
lean_inc(v_ngen_728_);
lean_inc(v_nextMacroScope_727_);
lean_inc(v_env_726_);
lean_dec(v___x_725_);
v___x_736_ = lean_box(0);
v_isShared_737_ = v_isSharedCheck_786_;
goto v_resetjp_735_;
}
v_resetjp_735_:
{
lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_742_; 
lean_inc(v___y_710_);
v___x_738_ = l_Lean_markMeta(v_env_726_, v___y_710_);
v___x_739_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__0);
v___x_740_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1);
if (v_isShared_737_ == 0)
{
lean_ctor_set(v___x_736_, 5, v___x_740_);
lean_ctor_set(v___x_736_, 0, v___x_738_);
v___x_742_ = v___x_736_;
goto v_reusejp_741_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v___x_738_);
lean_ctor_set(v_reuseFailAlloc_785_, 1, v_nextMacroScope_727_);
lean_ctor_set(v_reuseFailAlloc_785_, 2, v_ngen_728_);
lean_ctor_set(v_reuseFailAlloc_785_, 3, v_auxDeclNGen_729_);
lean_ctor_set(v_reuseFailAlloc_785_, 4, v_traceState_730_);
lean_ctor_set(v_reuseFailAlloc_785_, 5, v___x_740_);
lean_ctor_set(v_reuseFailAlloc_785_, 6, v_recordedDeps_731_);
lean_ctor_set(v_reuseFailAlloc_785_, 7, v_messages_732_);
lean_ctor_set(v_reuseFailAlloc_785_, 8, v_infoState_733_);
lean_ctor_set(v_reuseFailAlloc_785_, 9, v_snapshotTasks_734_);
v___x_742_ = v_reuseFailAlloc_785_;
goto v_reusejp_741_;
}
v_reusejp_741_:
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v_mctx_745_; lean_object* v_zetaDeltaFVarIds_746_; lean_object* v_postponed_747_; lean_object* v_diag_748_; lean_object* v___x_750_; uint8_t v_isShared_751_; uint8_t v_isSharedCheck_783_; 
v___x_743_ = lean_st_ref_put(v___y_715_, v___x_742_);
v___x_744_ = lean_st_ref_take(v___y_713_);
v_mctx_745_ = lean_ctor_get(v___x_744_, 0);
v_zetaDeltaFVarIds_746_ = lean_ctor_get(v___x_744_, 2);
v_postponed_747_ = lean_ctor_get(v___x_744_, 3);
v_diag_748_ = lean_ctor_get(v___x_744_, 4);
v_isSharedCheck_783_ = !lean_is_exclusive(v___x_744_);
if (v_isSharedCheck_783_ == 0)
{
lean_object* v_unused_784_; 
v_unused_784_ = lean_ctor_get(v___x_744_, 1);
lean_dec(v_unused_784_);
v___x_750_ = v___x_744_;
v_isShared_751_ = v_isSharedCheck_783_;
goto v_resetjp_749_;
}
else
{
lean_inc(v_diag_748_);
lean_inc(v_postponed_747_);
lean_inc(v_zetaDeltaFVarIds_746_);
lean_inc(v_mctx_745_);
lean_dec(v___x_744_);
v___x_750_ = lean_box(0);
v_isShared_751_ = v_isSharedCheck_783_;
goto v_resetjp_749_;
}
v_resetjp_749_:
{
lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_759_; 
v___x_752_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2);
v___x_753_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__3);
v___x_754_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_754_, 0, v___x_739_);
lean_ctor_set(v___x_754_, 1, v___x_739_);
lean_ctor_set(v___x_754_, 2, v___y_709_);
v___x_755_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_evalExprCore_spec__2___closed__0);
v___x_756_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__4);
v___x_757_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_757_, 0, v___x_752_);
lean_ctor_set(v___x_757_, 1, v___x_739_);
lean_ctor_set(v___x_757_, 2, v___x_753_);
lean_ctor_set(v___x_757_, 3, v___x_739_);
lean_ctor_set(v___x_757_, 4, v___x_739_);
lean_ctor_set(v___x_757_, 5, v___x_739_);
lean_ctor_set(v___x_757_, 6, v___x_754_);
lean_ctor_set(v___x_757_, 7, v___x_756_);
lean_ctor_set(v___x_757_, 8, v___x_755_);
if (v_isShared_751_ == 0)
{
lean_ctor_set(v___x_750_, 1, v___x_757_);
v___x_759_ = v___x_750_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_782_; 
v_reuseFailAlloc_782_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_782_, 0, v_mctx_745_);
lean_ctor_set(v_reuseFailAlloc_782_, 1, v___x_757_);
lean_ctor_set(v_reuseFailAlloc_782_, 2, v_zetaDeltaFVarIds_746_);
lean_ctor_set(v_reuseFailAlloc_782_, 3, v_postponed_747_);
lean_ctor_set(v_reuseFailAlloc_782_, 4, v_diag_748_);
v___x_759_ = v_reuseFailAlloc_782_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v_env_762_; lean_object* v_checked_763_; lean_object* v___x_764_; lean_object* v___x_765_; 
v___x_760_ = lean_st_ref_put(v___y_713_, v___x_759_);
v___x_761_ = lean_st_ref_get(v___y_715_);
v_env_762_ = lean_ctor_get(v___x_761_, 0);
lean_inc_ref(v_env_762_);
lean_dec(v___x_761_);
v_checked_763_ = lean_ctor_get(v_env_762_, 2);
lean_inc_ref(v_checked_763_);
lean_dec_ref(v_env_762_);
v___x_764_ = ((lean_object*)(l_Lean_Meta_evalExprCore___redArg___lam__0___closed__5));
v___x_765_ = l_Lean_traceBlock___redArg(v___x_764_, v_checked_763_, v___y_714_, v___y_715_);
if (lean_ptr_tag(v___x_765_) == 0)
{
lean_object* v_toCold_766_; uint8_t v_isRecordingDeps_767_; lean_object* v_options_768_; uint8_t v___x_769_; uint8_t v___x_770_; 
lean_dec_ref_known(v___x_765_, 1);
v_toCold_766_ = lean_ctor_get(v___y_714_, 0);
v_isRecordingDeps_767_ = lean_ctor_get_uint8(v___y_714_, sizeof(void*)*3 + 4);
v_options_768_ = lean_ctor_get(v_toCold_766_, 2);
v___x_769_ = 1;
v___x_770_ = 0;
if (v_isRecordingDeps_767_ == 0)
{
lean_object* v___x_771_; lean_object* v___x_772_; 
v___x_771_ = l_Lean_Elab_async;
lean_inc_ref(v_options_768_);
v___x_772_ = l_Lean_Option_set___at___00Lean_Meta_evalExprCore_spec__5(v_options_768_, v___x_771_, v_isRecordingDeps_767_);
v___y_688_ = v___y_712_;
v___y_689_ = v___x_724_;
v___y_690_ = v___y_715_;
v___y_691_ = v___x_740_;
v___y_692_ = v___x_769_;
v___y_693_ = v___y_710_;
v___y_694_ = v___y_714_;
v___y_695_ = v___y_713_;
v___y_696_ = v___x_770_;
v___y_697_ = v___x_772_;
goto v___jp_687_;
}
else
{
lean_object* v___x_773_; 
lean_inc_ref(v_options_768_);
v___x_773_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_768_);
v___y_688_ = v___y_712_;
v___y_689_ = v___x_724_;
v___y_690_ = v___y_715_;
v___y_691_ = v___x_740_;
v___y_692_ = v___x_769_;
v___y_693_ = v___y_710_;
v___y_694_ = v___y_714_;
v___y_695_ = v___y_713_;
v___y_696_ = v___x_770_;
v___y_697_ = v___x_773_;
goto v___jp_687_;
}
}
else
{
lean_object* v_a_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_781_; 
lean_dec_ref_known(v___x_724_, 1);
lean_dec(v___y_715_);
lean_dec_ref(v___y_714_);
lean_dec(v___y_713_);
lean_dec_ref(v___y_712_);
lean_dec(v___y_710_);
v_a_774_ = lean_ctor_get(v___x_765_, 0);
v_isSharedCheck_781_ = !lean_is_exclusive(v___x_765_);
if (v_isSharedCheck_781_ == 0)
{
v___x_776_ = v___x_765_;
v_isShared_777_ = v_isSharedCheck_781_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_a_774_);
lean_dec(v___x_765_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_781_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v___x_779_; 
if (v_isShared_777_ == 0)
{
v___x_779_ = v___x_776_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_780_; 
v_reuseFailAlloc_780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_780_, 0, v_a_774_);
v___x_779_ = v_reuseFailAlloc_780_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
return v___x_779_;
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
lean_object* v_a_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_795_; 
lean_dec(v_a_717_);
lean_dec(v___y_715_);
lean_dec_ref(v___y_714_);
lean_dec(v___y_713_);
lean_dec_ref(v___y_712_);
lean_dec_ref(v___y_711_);
lean_dec(v___y_710_);
lean_dec(v___y_709_);
lean_dec_ref(v___y_708_);
v_a_788_ = lean_ctor_get(v___x_718_, 0);
v_isSharedCheck_795_ = !lean_is_exclusive(v___x_718_);
if (v_isSharedCheck_795_ == 0)
{
v___x_790_ = v___x_718_;
v_isShared_791_ = v_isSharedCheck_795_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_a_788_);
lean_dec(v___x_718_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_795_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v___x_793_; 
if (v_isShared_791_ == 0)
{
v___x_793_ = v___x_790_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v_a_788_);
v___x_793_ = v_reuseFailAlloc_794_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
return v___x_793_;
}
}
}
}
else
{
lean_object* v_a_796_; lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_803_; 
lean_dec(v___y_715_);
lean_dec_ref(v___y_714_);
lean_dec(v___y_713_);
lean_dec_ref(v___y_712_);
lean_dec_ref(v___y_711_);
lean_dec(v___y_710_);
lean_dec(v___y_709_);
lean_dec_ref(v___y_708_);
lean_dec_ref(v_checkType_341_);
v_a_796_ = lean_ctor_get(v___x_716_, 0);
v_isSharedCheck_803_ = !lean_is_exclusive(v___x_716_);
if (v_isSharedCheck_803_ == 0)
{
v___x_798_ = v___x_716_;
v_isShared_799_ = v_isSharedCheck_803_;
goto v_resetjp_797_;
}
else
{
lean_inc(v_a_796_);
lean_dec(v___x_716_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_803_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
lean_object* v___x_801_; 
if (v_isShared_799_ == 0)
{
v___x_801_ = v___x_798_;
goto v_reusejp_800_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v_a_796_);
v___x_801_ = v_reuseFailAlloc_802_;
goto v_reusejp_800_;
}
v_reusejp_800_:
{
return v___x_801_;
}
}
}
}
v___jp_804_:
{
lean_object* v___x_805_; lean_object* v_env_806_; lean_object* v___x_807_; lean_object* v___x_808_; 
v___x_805_ = lean_st_ref_get(v___y_347_);
v_env_806_ = lean_ctor_get(v___x_805_, 0);
lean_inc_ref(v_env_806_);
lean_dec(v___x_805_);
v___x_807_ = ((lean_object*)(l_Lean_Meta_evalExprCore___redArg___lam__0___closed__7));
v___x_808_ = l_Lean_Core_mkFreshUserName(v___x_807_, v___y_346_, v___y_347_);
if (lean_ptr_tag(v___x_808_) == 0)
{
lean_object* v_a_809_; lean_object* v___x_810_; lean_object* v___x_811_; 
v_a_809_ = lean_ctor_get(v___x_808_, 0);
lean_inc(v_a_809_);
lean_dec_ref_known(v___x_808_, 1);
v___x_810_ = l_Lean_mkPrivateName(v_env_806_, v_a_809_);
lean_dec_ref(v_env_806_);
v___x_811_ = l_Lean_instantiateMVars___at___00Lean_Meta_evalExprCore_spec__0___redArg(v_value_343_, v___y_345_);
if (lean_ptr_tag(v___x_811_) == 0)
{
lean_object* v_a_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v_params_816_; lean_object* v___x_817_; uint8_t v___x_818_; 
v_a_812_ = lean_ctor_get(v___x_811_, 0);
lean_inc_n(v_a_812_, 2);
lean_dec_ref_known(v___x_811_, 1);
v___x_813_ = lean_unsigned_to_nat(0u);
v___x_814_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__11, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__11_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__11);
v___x_815_ = l_Lean_collectLevelParams(v___x_814_, v_a_812_);
v_params_816_ = lean_ctor_get(v___x_815_, 2);
lean_inc_ref(v_params_816_);
lean_dec_ref(v___x_815_);
v___x_817_ = lean_box(0);
v___x_818_ = l_Lean_Expr_hasMVar(v_a_812_);
if (v___x_818_ == 0)
{
v___y_707_ = v___x_817_;
v___y_708_ = v_a_812_;
v___y_709_ = v___x_813_;
v___y_710_ = v___x_810_;
v___y_711_ = v_params_816_;
v___y_712_ = v___y_344_;
v___y_713_ = v___y_345_;
v___y_714_ = v___y_346_;
v___y_715_ = v___y_347_;
goto v___jp_706_;
}
else
{
lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; 
v___x_819_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__13, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__13_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__13);
lean_inc(v_a_812_);
v___x_820_ = l_Lean_indentExpr(v_a_812_);
v___x_821_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_821_, 0, v___x_819_);
lean_ctor_set(v___x_821_, 1, v___x_820_);
v___x_822_ = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(v___x_821_, v___y_344_, v___y_345_, v___y_346_, v___y_347_);
if (lean_ptr_tag(v___x_822_) == 0)
{
lean_dec_ref_known(v___x_822_, 1);
v___y_707_ = v___x_817_;
v___y_708_ = v_a_812_;
v___y_709_ = v___x_813_;
v___y_710_ = v___x_810_;
v___y_711_ = v_params_816_;
v___y_712_ = v___y_344_;
v___y_713_ = v___y_345_;
v___y_714_ = v___y_346_;
v___y_715_ = v___y_347_;
goto v___jp_706_;
}
else
{
lean_object* v_a_823_; lean_object* v___x_825_; uint8_t v_isShared_826_; uint8_t v_isSharedCheck_830_; 
lean_dec_ref(v_params_816_);
lean_dec(v_a_812_);
lean_dec(v___x_810_);
lean_dec(v___y_347_);
lean_dec_ref(v___y_346_);
lean_dec(v___y_345_);
lean_dec_ref(v___y_344_);
lean_dec_ref(v_checkType_341_);
v_a_823_ = lean_ctor_get(v___x_822_, 0);
v_isSharedCheck_830_ = !lean_is_exclusive(v___x_822_);
if (v_isSharedCheck_830_ == 0)
{
v___x_825_ = v___x_822_;
v_isShared_826_ = v_isSharedCheck_830_;
goto v_resetjp_824_;
}
else
{
lean_inc(v_a_823_);
lean_dec(v___x_822_);
v___x_825_ = lean_box(0);
v_isShared_826_ = v_isSharedCheck_830_;
goto v_resetjp_824_;
}
v_resetjp_824_:
{
lean_object* v___x_828_; 
if (v_isShared_826_ == 0)
{
v___x_828_ = v___x_825_;
goto v_reusejp_827_;
}
else
{
lean_object* v_reuseFailAlloc_829_; 
v_reuseFailAlloc_829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_829_, 0, v_a_823_);
v___x_828_ = v_reuseFailAlloc_829_;
goto v_reusejp_827_;
}
v_reusejp_827_:
{
return v___x_828_;
}
}
}
}
}
else
{
lean_object* v_a_831_; lean_object* v___x_833_; uint8_t v_isShared_834_; uint8_t v_isSharedCheck_838_; 
lean_dec(v___x_810_);
lean_dec(v___y_347_);
lean_dec_ref(v___y_346_);
lean_dec(v___y_345_);
lean_dec_ref(v___y_344_);
lean_dec_ref(v_checkType_341_);
v_a_831_ = lean_ctor_get(v___x_811_, 0);
v_isSharedCheck_838_ = !lean_is_exclusive(v___x_811_);
if (v_isSharedCheck_838_ == 0)
{
v___x_833_ = v___x_811_;
v_isShared_834_ = v_isSharedCheck_838_;
goto v_resetjp_832_;
}
else
{
lean_inc(v_a_831_);
lean_dec(v___x_811_);
v___x_833_ = lean_box(0);
v_isShared_834_ = v_isSharedCheck_838_;
goto v_resetjp_832_;
}
v_resetjp_832_:
{
lean_object* v___x_836_; 
if (v_isShared_834_ == 0)
{
v___x_836_ = v___x_833_;
goto v_reusejp_835_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v_a_831_);
v___x_836_ = v_reuseFailAlloc_837_;
goto v_reusejp_835_;
}
v_reusejp_835_:
{
return v___x_836_;
}
}
}
}
else
{
lean_object* v_a_839_; lean_object* v___x_841_; uint8_t v_isShared_842_; uint8_t v_isSharedCheck_846_; 
lean_dec_ref(v_env_806_);
lean_dec(v___y_347_);
lean_dec_ref(v___y_346_);
lean_dec(v___y_345_);
lean_dec_ref(v___y_344_);
lean_dec_ref(v_value_343_);
lean_dec_ref(v_checkType_341_);
v_a_839_ = lean_ctor_get(v___x_808_, 0);
v_isSharedCheck_846_ = !lean_is_exclusive(v___x_808_);
if (v_isSharedCheck_846_ == 0)
{
v___x_841_ = v___x_808_;
v_isShared_842_ = v_isSharedCheck_846_;
goto v_resetjp_840_;
}
else
{
lean_inc(v_a_839_);
lean_dec(v___x_808_);
v___x_841_ = lean_box(0);
v_isShared_842_ = v_isSharedCheck_846_;
goto v_resetjp_840_;
}
v_resetjp_840_:
{
lean_object* v___x_844_; 
if (v_isShared_842_ == 0)
{
v___x_844_ = v___x_841_;
goto v_reusejp_843_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v_a_839_);
v___x_844_ = v_reuseFailAlloc_845_;
goto v_reusejp_843_;
}
v_reusejp_843_:
{
return v___x_844_;
}
}
}
}
v___jp_847_:
{
lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v_mctx_861_; lean_object* v_zetaDeltaFVarIds_862_; lean_object* v_postponed_863_; lean_object* v_diag_864_; lean_object* v___x_866_; uint8_t v_isShared_867_; uint8_t v_isSharedCheck_873_; 
v___x_857_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1);
v___x_858_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_858_, 0, v___y_856_);
lean_ctor_set(v___x_858_, 1, v_nextMacroScope_848_);
lean_ctor_set(v___x_858_, 2, v_ngen_849_);
lean_ctor_set(v___x_858_, 3, v_auxDeclNGen_850_);
lean_ctor_set(v___x_858_, 4, v_traceState_851_);
lean_ctor_set(v___x_858_, 5, v___x_857_);
lean_ctor_set(v___x_858_, 6, v_recordedDeps_852_);
lean_ctor_set(v___x_858_, 7, v_messages_853_);
lean_ctor_set(v___x_858_, 8, v_infoState_854_);
lean_ctor_set(v___x_858_, 9, v_snapshotTasks_855_);
v___x_859_ = lean_st_ref_put(v___y_347_, v___x_858_);
v___x_860_ = lean_st_ref_take(v___y_345_);
v_mctx_861_ = lean_ctor_get(v___x_860_, 0);
v_zetaDeltaFVarIds_862_ = lean_ctor_get(v___x_860_, 2);
v_postponed_863_ = lean_ctor_get(v___x_860_, 3);
v_diag_864_ = lean_ctor_get(v___x_860_, 4);
v_isSharedCheck_873_ = !lean_is_exclusive(v___x_860_);
if (v_isSharedCheck_873_ == 0)
{
lean_object* v_unused_874_; 
v_unused_874_ = lean_ctor_get(v___x_860_, 1);
lean_dec(v_unused_874_);
v___x_866_ = v___x_860_;
v_isShared_867_ = v_isSharedCheck_873_;
goto v_resetjp_865_;
}
else
{
lean_inc(v_diag_864_);
lean_inc(v_postponed_863_);
lean_inc(v_zetaDeltaFVarIds_862_);
lean_inc(v_mctx_861_);
lean_dec(v___x_860_);
v___x_866_ = lean_box(0);
v_isShared_867_ = v_isSharedCheck_873_;
goto v_resetjp_865_;
}
v_resetjp_865_:
{
lean_object* v___x_868_; lean_object* v___x_870_; 
v___x_868_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__15, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__15_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__15);
if (v_isShared_867_ == 0)
{
lean_ctor_set(v___x_866_, 1, v___x_868_);
v___x_870_ = v___x_866_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_872_; 
v_reuseFailAlloc_872_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_872_, 0, v_mctx_861_);
lean_ctor_set(v_reuseFailAlloc_872_, 1, v___x_868_);
lean_ctor_set(v_reuseFailAlloc_872_, 2, v_zetaDeltaFVarIds_862_);
lean_ctor_set(v_reuseFailAlloc_872_, 3, v_postponed_863_);
lean_ctor_set(v_reuseFailAlloc_872_, 4, v_diag_864_);
v___x_870_ = v_reuseFailAlloc_872_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
lean_object* v___x_871_; 
v___x_871_ = lean_st_ref_put(v___y_345_, v___x_870_);
goto v___jp_804_;
}
}
}
v___jp_876_:
{
lean_object* v___x_877_; lean_object* v_env_878_; lean_object* v_nextMacroScope_879_; lean_object* v_ngen_880_; lean_object* v_auxDeclNGen_881_; lean_object* v_traceState_882_; lean_object* v_recordedDeps_883_; lean_object* v_messages_884_; lean_object* v_infoState_885_; lean_object* v_snapshotTasks_886_; lean_object* v___x_887_; 
v___x_877_ = lean_st_ref_take(v___y_347_);
v_env_878_ = lean_ctor_get(v___x_877_, 0);
lean_inc_ref_n(v_env_878_, 2);
v_nextMacroScope_879_ = lean_ctor_get(v___x_877_, 1);
lean_inc(v_nextMacroScope_879_);
v_ngen_880_ = lean_ctor_get(v___x_877_, 2);
lean_inc_ref(v_ngen_880_);
v_auxDeclNGen_881_ = lean_ctor_get(v___x_877_, 3);
lean_inc_ref(v_auxDeclNGen_881_);
v_traceState_882_ = lean_ctor_get(v___x_877_, 4);
lean_inc_ref(v_traceState_882_);
v_recordedDeps_883_ = lean_ctor_get(v___x_877_, 6);
lean_inc_ref(v_recordedDeps_883_);
v_messages_884_ = lean_ctor_get(v___x_877_, 7);
lean_inc_ref(v_messages_884_);
v_infoState_885_ = lean_ctor_get(v___x_877_, 8);
lean_inc_ref(v_infoState_885_);
v_snapshotTasks_886_ = lean_ctor_get(v___x_877_, 9);
lean_inc_ref(v_snapshotTasks_886_);
lean_dec(v___x_877_);
v___x_887_ = l_Lean_Environment_importEnv_x3f(v_env_878_);
if (!lean_is_scalar(v___x_887_))
{
lean_object* v_val_888_; 
lean_dec_ref(v_env_878_);
v_val_888_ = lean_ctor_get(v___x_887_, 0);
lean_inc(v_val_888_);
lean_dec_ref_known(v___x_887_, 1);
v_nextMacroScope_848_ = v_nextMacroScope_879_;
v_ngen_849_ = v_ngen_880_;
v_auxDeclNGen_850_ = v_auxDeclNGen_881_;
v_traceState_851_ = v_traceState_882_;
v_recordedDeps_852_ = v_recordedDeps_883_;
v_messages_853_ = v_messages_884_;
v_infoState_854_ = v_infoState_885_;
v_snapshotTasks_855_ = v_snapshotTasks_886_;
v___y_856_ = v_val_888_;
goto v___jp_847_;
}
else
{
v_nextMacroScope_848_ = v_nextMacroScope_879_;
v_ngen_849_ = v_ngen_880_;
v_auxDeclNGen_850_ = v_auxDeclNGen_881_;
v_traceState_851_ = v_traceState_882_;
v_recordedDeps_852_ = v_recordedDeps_883_;
v_messages_853_ = v_messages_884_;
v_infoState_854_ = v_infoState_885_;
v_snapshotTasks_855_ = v_snapshotTasks_886_;
v___y_856_ = v_env_878_;
goto v___jp_847_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg___lam__0___boxed(lean_object* v_checkMeta_897_, lean_object* v_checkType_898_, lean_object* v_safety_899_, lean_object* v_value_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_){
_start:
{
uint8_t v_checkMeta_boxed_906_; uint8_t v_safety_boxed_907_; lean_object* v_res_908_; 
v_checkMeta_boxed_906_ = lean_unbox(v_checkMeta_897_);
v_safety_boxed_907_ = lean_unbox(v_safety_899_);
v_res_908_ = l_Lean_Meta_evalExprCore___redArg___lam__0(v_checkMeta_boxed_906_, v_checkType_898_, v_safety_boxed_907_, v_value_900_, v___y_901_, v___y_902_, v___y_903_, v___y_904_);
return v_res_908_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg(lean_object* v_env_909_, lean_object* v___y_910_, lean_object* v___y_911_){
_start:
{
lean_object* v___x_913_; lean_object* v_nextMacroScope_914_; lean_object* v_ngen_915_; lean_object* v_auxDeclNGen_916_; lean_object* v_traceState_917_; lean_object* v_recordedDeps_918_; lean_object* v_messages_919_; lean_object* v_infoState_920_; lean_object* v_snapshotTasks_921_; lean_object* v___x_923_; uint8_t v_isShared_924_; uint8_t v_isSharedCheck_947_; 
v___x_913_ = lean_st_ref_take(v___y_911_);
v_nextMacroScope_914_ = lean_ctor_get(v___x_913_, 1);
v_ngen_915_ = lean_ctor_get(v___x_913_, 2);
v_auxDeclNGen_916_ = lean_ctor_get(v___x_913_, 3);
v_traceState_917_ = lean_ctor_get(v___x_913_, 4);
v_recordedDeps_918_ = lean_ctor_get(v___x_913_, 6);
v_messages_919_ = lean_ctor_get(v___x_913_, 7);
v_infoState_920_ = lean_ctor_get(v___x_913_, 8);
v_snapshotTasks_921_ = lean_ctor_get(v___x_913_, 9);
v_isSharedCheck_947_ = !lean_is_exclusive(v___x_913_);
if (v_isSharedCheck_947_ == 0)
{
lean_object* v_unused_948_; lean_object* v_unused_949_; 
v_unused_948_ = lean_ctor_get(v___x_913_, 5);
lean_dec(v_unused_948_);
v_unused_949_ = lean_ctor_get(v___x_913_, 0);
lean_dec(v_unused_949_);
v___x_923_ = v___x_913_;
v_isShared_924_ = v_isSharedCheck_947_;
goto v_resetjp_922_;
}
else
{
lean_inc(v_snapshotTasks_921_);
lean_inc(v_infoState_920_);
lean_inc(v_messages_919_);
lean_inc(v_recordedDeps_918_);
lean_inc(v_traceState_917_);
lean_inc(v_auxDeclNGen_916_);
lean_inc(v_ngen_915_);
lean_inc(v_nextMacroScope_914_);
lean_dec(v___x_913_);
v___x_923_ = lean_box(0);
v_isShared_924_ = v_isSharedCheck_947_;
goto v_resetjp_922_;
}
v_resetjp_922_:
{
lean_object* v___x_925_; lean_object* v___x_927_; 
v___x_925_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__1);
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 5, v___x_925_);
lean_ctor_set(v___x_923_, 0, v_env_909_);
v___x_927_ = v___x_923_;
goto v_reusejp_926_;
}
else
{
lean_object* v_reuseFailAlloc_946_; 
v_reuseFailAlloc_946_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_946_, 0, v_env_909_);
lean_ctor_set(v_reuseFailAlloc_946_, 1, v_nextMacroScope_914_);
lean_ctor_set(v_reuseFailAlloc_946_, 2, v_ngen_915_);
lean_ctor_set(v_reuseFailAlloc_946_, 3, v_auxDeclNGen_916_);
lean_ctor_set(v_reuseFailAlloc_946_, 4, v_traceState_917_);
lean_ctor_set(v_reuseFailAlloc_946_, 5, v___x_925_);
lean_ctor_set(v_reuseFailAlloc_946_, 6, v_recordedDeps_918_);
lean_ctor_set(v_reuseFailAlloc_946_, 7, v_messages_919_);
lean_ctor_set(v_reuseFailAlloc_946_, 8, v_infoState_920_);
lean_ctor_set(v_reuseFailAlloc_946_, 9, v_snapshotTasks_921_);
v___x_927_ = v_reuseFailAlloc_946_;
goto v_reusejp_926_;
}
v_reusejp_926_:
{
lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v_mctx_930_; lean_object* v_zetaDeltaFVarIds_931_; lean_object* v_postponed_932_; lean_object* v_diag_933_; lean_object* v___x_935_; uint8_t v_isShared_936_; uint8_t v_isSharedCheck_944_; 
v___x_928_ = lean_st_ref_put(v___y_911_, v___x_927_);
v___x_929_ = lean_st_ref_take(v___y_910_);
v_mctx_930_ = lean_ctor_get(v___x_929_, 0);
v_zetaDeltaFVarIds_931_ = lean_ctor_get(v___x_929_, 2);
v_postponed_932_ = lean_ctor_get(v___x_929_, 3);
v_diag_933_ = lean_ctor_get(v___x_929_, 4);
v_isSharedCheck_944_ = !lean_is_exclusive(v___x_929_);
if (v_isSharedCheck_944_ == 0)
{
lean_object* v_unused_945_; 
v_unused_945_ = lean_ctor_get(v___x_929_, 1);
lean_dec(v_unused_945_);
v___x_935_ = v___x_929_;
v_isShared_936_ = v_isSharedCheck_944_;
goto v_resetjp_934_;
}
else
{
lean_inc(v_diag_933_);
lean_inc(v_postponed_932_);
lean_inc(v_zetaDeltaFVarIds_931_);
lean_inc(v_mctx_930_);
lean_dec(v___x_929_);
v___x_935_ = lean_box(0);
v_isShared_936_ = v_isSharedCheck_944_;
goto v_resetjp_934_;
}
v_resetjp_934_:
{
lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_940_; 
v___x_937_ = lean_box(0);
v___x_938_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__15, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__15_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__15);
if (v_isShared_936_ == 0)
{
lean_ctor_set(v___x_935_, 1, v___x_938_);
v___x_940_ = v___x_935_;
goto v_reusejp_939_;
}
else
{
lean_object* v_reuseFailAlloc_943_; 
v_reuseFailAlloc_943_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_943_, 0, v_mctx_930_);
lean_ctor_set(v_reuseFailAlloc_943_, 1, v___x_938_);
lean_ctor_set(v_reuseFailAlloc_943_, 2, v_zetaDeltaFVarIds_931_);
lean_ctor_set(v_reuseFailAlloc_943_, 3, v_postponed_932_);
lean_ctor_set(v_reuseFailAlloc_943_, 4, v_diag_933_);
v___x_940_ = v_reuseFailAlloc_943_;
goto v_reusejp_939_;
}
v_reusejp_939_:
{
lean_object* v___x_941_; lean_object* v___x_942_; 
v___x_941_ = lean_st_ref_put(v___y_910_, v___x_940_);
v___x_942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_942_, 0, v___x_937_);
return v___x_942_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg___boxed(lean_object* v_env_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_){
_start:
{
lean_object* v_res_954_; 
v_res_954_ = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg(v_env_950_, v___y_951_, v___y_952_);
lean_dec(v___y_952_);
lean_dec(v___y_951_);
return v_res_954_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___redArg(lean_object* v_env_955_, lean_object* v_x_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_){
_start:
{
lean_object* v___x_962_; lean_object* v_env_963_; lean_object* v_a_965_; lean_object* v___x_975_; lean_object* v___x_976_; 
v___x_962_ = lean_st_ref_get(v___y_960_);
v_env_963_ = lean_ctor_get(v___x_962_, 0);
lean_inc_ref(v_env_963_);
lean_dec(v___x_962_);
v___x_975_ = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg(v_env_955_, v___y_958_, v___y_960_);
lean_dec_ref(v___x_975_);
lean_inc(v___y_960_);
lean_inc_ref(v___y_959_);
lean_inc(v___y_958_);
lean_inc_ref(v___y_957_);
v___x_976_ = lean_apply_5(v_x_956_, v___y_957_, v___y_958_, v___y_959_, v___y_960_, lean_box(0));
if (lean_ptr_tag(v___x_976_) == 0)
{
lean_object* v_a_977_; lean_object* v___x_978_; lean_object* v___x_980_; uint8_t v_isShared_981_; uint8_t v_isSharedCheck_985_; 
v_a_977_ = lean_ctor_get(v___x_976_, 0);
lean_inc(v_a_977_);
lean_dec_ref_known(v___x_976_, 1);
v___x_978_ = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg(v_env_963_, v___y_958_, v___y_960_);
v_isSharedCheck_985_ = !lean_is_exclusive(v___x_978_);
if (v_isSharedCheck_985_ == 0)
{
lean_object* v_unused_986_; 
v_unused_986_ = lean_ctor_get(v___x_978_, 0);
lean_dec(v_unused_986_);
v___x_980_ = v___x_978_;
v_isShared_981_ = v_isSharedCheck_985_;
goto v_resetjp_979_;
}
else
{
lean_dec(v___x_978_);
v___x_980_ = lean_box(0);
v_isShared_981_ = v_isSharedCheck_985_;
goto v_resetjp_979_;
}
v_resetjp_979_:
{
lean_object* v___x_983_; 
if (v_isShared_981_ == 0)
{
lean_ctor_set(v___x_980_, 0, v_a_977_);
v___x_983_ = v___x_980_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v_a_977_);
v___x_983_ = v_reuseFailAlloc_984_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
return v___x_983_;
}
}
}
else
{
lean_object* v_a_987_; 
v_a_987_ = lean_ctor_get(v___x_976_, 0);
lean_inc(v_a_987_);
lean_dec_ref_known(v___x_976_, 1);
v_a_965_ = v_a_987_;
goto v___jp_964_;
}
v___jp_964_:
{
lean_object* v___x_966_; lean_object* v___x_968_; uint8_t v_isShared_969_; uint8_t v_isSharedCheck_973_; 
v___x_966_ = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg(v_env_963_, v___y_958_, v___y_960_);
v_isSharedCheck_973_ = !lean_is_exclusive(v___x_966_);
if (v_isSharedCheck_973_ == 0)
{
lean_object* v_unused_974_; 
v_unused_974_ = lean_ctor_get(v___x_966_, 0);
lean_dec(v_unused_974_);
v___x_968_ = v___x_966_;
v_isShared_969_ = v_isSharedCheck_973_;
goto v_resetjp_967_;
}
else
{
lean_dec(v___x_966_);
v___x_968_ = lean_box(0);
v_isShared_969_ = v_isSharedCheck_973_;
goto v_resetjp_967_;
}
v_resetjp_967_:
{
lean_object* v___x_971_; 
if (v_isShared_969_ == 0)
{
lean_ctor_set_tag(v___x_968_, 1);
lean_ctor_set(v___x_968_, 0, v_a_965_);
v___x_971_ = v___x_968_;
goto v_reusejp_970_;
}
else
{
lean_object* v_reuseFailAlloc_972_; 
v_reuseFailAlloc_972_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_972_, 0, v_a_965_);
v___x_971_ = v_reuseFailAlloc_972_;
goto v_reusejp_970_;
}
v_reusejp_970_:
{
return v___x_971_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___redArg___boxed(lean_object* v_env_988_, lean_object* v_x_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_){
_start:
{
lean_object* v_res_995_; 
v_res_995_ = l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___redArg(v_env_988_, v_x_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
lean_dec(v___y_993_);
lean_dec_ref(v___y_992_);
lean_dec(v___y_991_);
lean_dec_ref(v___y_990_);
return v_res_995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg(lean_object* v_value_996_, lean_object* v_checkType_997_, uint8_t v_safety_998_, uint8_t v_checkMeta_999_, lean_object* v_a_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_){
_start:
{
lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___f_1007_; lean_object* v___x_1008_; lean_object* v_env_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; 
v___x_1005_ = lean_box(v_checkMeta_999_);
v___x_1006_ = lean_box(v_safety_998_);
v___f_1007_ = lean_alloc_closure((void*)(l_Lean_Meta_evalExprCore___redArg___lam__0___boxed), 9, 4);
lean_closure_set(v___f_1007_, 0, v___x_1005_);
lean_closure_set(v___f_1007_, 1, v_checkType_997_);
lean_closure_set(v___f_1007_, 2, v___x_1006_);
lean_closure_set(v___f_1007_, 3, v_value_996_);
v___x_1008_ = lean_st_ref_get(v_a_1003_);
v_env_1009_ = lean_ctor_get(v___x_1008_, 0);
lean_inc_ref(v_env_1009_);
lean_dec(v___x_1008_);
v___x_1010_ = l_Lean_Environment_unlockAsync(v_env_1009_);
v___x_1011_ = l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___redArg(v___x_1010_, v___f_1007_, v_a_1000_, v_a_1001_, v_a_1002_, v_a_1003_);
return v___x_1011_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___redArg___boxed(lean_object* v_value_1012_, lean_object* v_checkType_1013_, lean_object* v_safety_1014_, lean_object* v_checkMeta_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_){
_start:
{
uint8_t v_safety_boxed_1021_; uint8_t v_checkMeta_boxed_1022_; lean_object* v_res_1023_; 
v_safety_boxed_1021_ = lean_unbox(v_safety_1014_);
v_checkMeta_boxed_1022_ = lean_unbox(v_checkMeta_1015_);
v_res_1023_ = l_Lean_Meta_evalExprCore___redArg(v_value_1012_, v_checkType_1013_, v_safety_boxed_1021_, v_checkMeta_boxed_1022_, v_a_1016_, v_a_1017_, v_a_1018_, v_a_1019_);
lean_dec(v_a_1019_);
lean_dec_ref(v_a_1018_);
lean_dec(v_a_1017_);
lean_dec_ref(v_a_1016_);
return v_res_1023_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore(lean_object* v_00_u03b1_1024_, lean_object* v_value_1025_, lean_object* v_checkType_1026_, uint8_t v_safety_1027_, uint8_t v_checkMeta_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_){
_start:
{
lean_object* v___x_1034_; 
v___x_1034_ = l_Lean_Meta_evalExprCore___redArg(v_value_1025_, v_checkType_1026_, v_safety_1027_, v_checkMeta_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_);
return v___x_1034_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExprCore___boxed(lean_object* v_00_u03b1_1035_, lean_object* v_value_1036_, lean_object* v_checkType_1037_, lean_object* v_safety_1038_, lean_object* v_checkMeta_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_){
_start:
{
uint8_t v_safety_boxed_1045_; uint8_t v_checkMeta_boxed_1046_; lean_object* v_res_1047_; 
v_safety_boxed_1045_ = lean_unbox(v_safety_1038_);
v_checkMeta_boxed_1046_ = lean_unbox(v_checkMeta_1039_);
v_res_1047_ = l_Lean_Meta_evalExprCore(v_00_u03b1_1035_, v_value_1036_, v_checkType_1037_, v_safety_boxed_1045_, v_checkMeta_boxed_1046_, v_a_1040_, v_a_1041_, v_a_1042_, v_a_1043_);
lean_dec(v_a_1043_);
lean_dec_ref(v_a_1042_);
lean_dec(v_a_1041_);
lean_dec_ref(v_a_1040_);
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1_spec__1(lean_object* v_00_u03b2_1048_){
_start:
{
lean_object* v___x_1049_; 
v___x_1049_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2);
return v___x_1049_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1___redArg(){
_start:
{
lean_object* v___x_1051_; 
v___x_1051_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2);
return v___x_1051_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1___redArg___boxed(lean_object* v___dummy_1052_){
_start:
{
lean_object* v_res_1053_; 
v_res_1053_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1___redArg();
return v_res_1053_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_evalExprCore_spec__1(lean_object* v_00_u03b2_1054_){
_start:
{
lean_object* v___x_1055_; 
v___x_1055_ = lean_obj_once(&l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2, &l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExprCore___redArg___lam__0___closed__2);
return v___x_1055_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4(lean_object* v_00_u03b1_1056_, lean_object* v_constName_1057_, uint8_t v_checkMeta_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_){
_start:
{
lean_object* v___x_1064_; 
v___x_1064_ = l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___redArg(v_constName_1057_, v_checkMeta_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_);
return v___x_1064_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4___boxed(lean_object* v_00_u03b1_1065_, lean_object* v_constName_1066_, lean_object* v_checkMeta_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_){
_start:
{
uint8_t v_checkMeta_boxed_1073_; lean_object* v_res_1074_; 
v_checkMeta_boxed_1073_ = lean_unbox(v_checkMeta_1067_);
v_res_1074_ = l_Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4(v_00_u03b1_1065_, v_constName_1066_, v_checkMeta_boxed_1073_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_);
lean_dec(v___y_1071_);
lean_dec_ref(v___y_1070_);
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
return v_res_1074_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6(lean_object* v_00_u03b1_1075_, lean_object* v_msg_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_){
_start:
{
lean_object* v___x_1082_; 
v___x_1082_ = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(v_msg_1076_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_);
return v___x_1082_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___boxed(lean_object* v_00_u03b1_1083_, lean_object* v_msg_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_){
_start:
{
lean_object* v_res_1090_; 
v_res_1090_ = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6(v_00_u03b1_1083_, v_msg_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_);
lean_dec(v___y_1088_);
lean_dec_ref(v___y_1087_);
lean_dec(v___y_1086_);
lean_dec_ref(v___y_1085_);
return v_res_1090_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8(lean_object* v_00_u03b1_1091_, lean_object* v_env_1092_, lean_object* v_x_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_){
_start:
{
lean_object* v___x_1099_; 
v___x_1099_ = l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___redArg(v_env_1092_, v_x_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_);
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8___boxed(lean_object* v_00_u03b1_1100_, lean_object* v_env_1101_, lean_object* v_x_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_){
_start:
{
lean_object* v_res_1108_; 
v_res_1108_ = l_Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8(v_00_u03b1_1100_, v_env_1101_, v_x_1102_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_);
lean_dec(v___y_1106_);
lean_dec_ref(v___y_1105_);
lean_dec(v___y_1104_);
lean_dec_ref(v___y_1103_);
return v_res_1108_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5(lean_object* v_00_u03b1_1109_, lean_object* v_x_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_){
_start:
{
lean_object* v___x_1116_; 
v___x_1116_ = l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___redArg(v_x_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_);
return v___x_1116_;
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5___boxed(lean_object* v_00_u03b1_1117_, lean_object* v_x_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_){
_start:
{
lean_object* v_res_1124_; 
v_res_1124_ = l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__5(v_00_u03b1_1117_, v_x_1118_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_);
lean_dec(v___y_1122_);
lean_dec_ref(v___y_1121_);
lean_dec(v___y_1120_);
lean_dec_ref(v___y_1119_);
return v_res_1124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8(lean_object* v_00_u03b1_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_){
_start:
{
lean_object* v___x_1131_; 
v___x_1131_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___redArg();
return v___x_1131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8___boxed(lean_object* v_00_u03b1_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_){
_start:
{
lean_object* v_res_1138_; 
v_res_1138_ = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6_spec__8(v_00_u03b1_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_);
lean_dec(v___y_1136_);
lean_dec_ref(v___y_1135_);
lean_dec(v___y_1134_);
lean_dec_ref(v___y_1133_);
return v_res_1138_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6(lean_object* v_00_u03b1_1139_, lean_object* v_constName_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_){
_start:
{
lean_object* v___x_1146_; 
v___x_1146_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___redArg(v_constName_1140_, v___y_1141_, v___y_1142_, v___y_1143_, v___y_1144_);
return v___x_1146_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1147_, lean_object* v_constName_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_){
_start:
{
lean_object* v_res_1154_; 
v_res_1154_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_evalExprCore_spec__4_spec__6(v_00_u03b1_1147_, v_constName_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_);
lean_dec(v___y_1152_);
lean_dec_ref(v___y_1151_);
lean_dec(v___y_1150_);
lean_dec_ref(v___y_1149_);
return v_res_1154_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13(lean_object* v_env_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_){
_start:
{
lean_object* v___x_1161_; 
v___x_1161_ = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___redArg(v_env_1155_, v___y_1157_, v___y_1159_);
return v___x_1161_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13___boxed(lean_object* v_env_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_){
_start:
{
lean_object* v_res_1168_; 
v_res_1168_ = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_evalExprCore_spec__8_spec__13(v_env_1162_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_);
lean_dec(v___y_1166_);
lean_dec_ref(v___y_1165_);
lean_dec(v___y_1164_);
lean_dec_ref(v___y_1163_);
return v_res_1168_;
}
}
static lean_object* _init_l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1170_; lean_object* v___x_1171_; 
v___x_1170_ = ((lean_object*)(l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__0));
v___x_1171_ = l_Lean_stringToMessageData(v___x_1170_);
return v___x_1171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___redArg___lam__0(lean_object* v_typeName_1172_, lean_object* v_type_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_){
_start:
{
lean_object* v___x_1179_; 
v___x_1179_ = l_Lean_Meta_whnfD(v_type_1173_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_);
if (lean_ptr_tag(v___x_1179_) == 0)
{
lean_object* v_a_1180_; lean_object* v___x_1182_; uint8_t v_isShared_1183_; uint8_t v_isSharedCheck_1193_; 
v_a_1180_ = lean_ctor_get(v___x_1179_, 0);
v_isSharedCheck_1193_ = !lean_is_exclusive(v___x_1179_);
if (v_isSharedCheck_1193_ == 0)
{
v___x_1182_ = v___x_1179_;
v_isShared_1183_ = v_isSharedCheck_1193_;
goto v_resetjp_1181_;
}
else
{
lean_inc(v_a_1180_);
lean_dec(v___x_1179_);
v___x_1182_ = lean_box(0);
v_isShared_1183_ = v_isSharedCheck_1193_;
goto v_resetjp_1181_;
}
v_resetjp_1181_:
{
uint8_t v___x_1184_; 
v___x_1184_ = l_Lean_Expr_isConstOf(v_a_1180_, v_typeName_1172_);
if (v___x_1184_ == 0)
{
lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; 
lean_del_object(v___x_1182_);
v___x_1185_ = lean_obj_once(&l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__1, &l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_evalExpr_x27___redArg___lam__0___closed__1);
v___x_1186_ = l_Lean_indentExpr(v_a_1180_);
v___x_1187_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1187_, 0, v___x_1185_);
lean_ctor_set(v___x_1187_, 1, v___x_1186_);
v___x_1188_ = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(v___x_1187_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_);
return v___x_1188_;
}
else
{
lean_object* v___x_1189_; lean_object* v___x_1191_; 
lean_dec(v_a_1180_);
v___x_1189_ = lean_box(0);
if (v_isShared_1183_ == 0)
{
lean_ctor_set(v___x_1182_, 0, v___x_1189_);
v___x_1191_ = v___x_1182_;
goto v_reusejp_1190_;
}
else
{
lean_object* v_reuseFailAlloc_1192_; 
v_reuseFailAlloc_1192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1192_, 0, v___x_1189_);
v___x_1191_ = v_reuseFailAlloc_1192_;
goto v_reusejp_1190_;
}
v_reusejp_1190_:
{
return v___x_1191_;
}
}
}
}
else
{
lean_object* v_a_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1201_; 
v_a_1194_ = lean_ctor_get(v___x_1179_, 0);
v_isSharedCheck_1201_ = !lean_is_exclusive(v___x_1179_);
if (v_isSharedCheck_1201_ == 0)
{
v___x_1196_ = v___x_1179_;
v_isShared_1197_ = v_isSharedCheck_1201_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_a_1194_);
lean_dec(v___x_1179_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1201_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v___x_1199_; 
if (v_isShared_1197_ == 0)
{
v___x_1199_ = v___x_1196_;
goto v_reusejp_1198_;
}
else
{
lean_object* v_reuseFailAlloc_1200_; 
v_reuseFailAlloc_1200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1200_, 0, v_a_1194_);
v___x_1199_ = v_reuseFailAlloc_1200_;
goto v_reusejp_1198_;
}
v_reusejp_1198_:
{
return v___x_1199_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___redArg___lam__0___boxed(lean_object* v_typeName_1202_, lean_object* v_type_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_){
_start:
{
lean_object* v_res_1209_; 
v_res_1209_ = l_Lean_Meta_evalExpr_x27___redArg___lam__0(v_typeName_1202_, v_type_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_);
lean_dec(v___y_1207_);
lean_dec_ref(v___y_1206_);
lean_dec(v___y_1205_);
lean_dec_ref(v___y_1204_);
lean_dec(v_typeName_1202_);
return v_res_1209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___redArg(lean_object* v_typeName_1210_, lean_object* v_value_1211_, uint8_t v_safety_1212_, uint8_t v_checkMeta_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_){
_start:
{
lean_object* v___f_1219_; lean_object* v___x_1220_; 
v___f_1219_ = lean_alloc_closure((void*)(l_Lean_Meta_evalExpr_x27___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1219_, 0, v_typeName_1210_);
v___x_1220_ = l_Lean_Meta_evalExprCore___redArg(v_value_1211_, v___f_1219_, v_safety_1212_, v_checkMeta_1213_, v_a_1214_, v_a_1215_, v_a_1216_, v_a_1217_);
return v___x_1220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___redArg___boxed(lean_object* v_typeName_1221_, lean_object* v_value_1222_, lean_object* v_safety_1223_, lean_object* v_checkMeta_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_){
_start:
{
uint8_t v_safety_boxed_1230_; uint8_t v_checkMeta_boxed_1231_; lean_object* v_res_1232_; 
v_safety_boxed_1230_ = lean_unbox(v_safety_1223_);
v_checkMeta_boxed_1231_ = lean_unbox(v_checkMeta_1224_);
v_res_1232_ = l_Lean_Meta_evalExpr_x27___redArg(v_typeName_1221_, v_value_1222_, v_safety_boxed_1230_, v_checkMeta_boxed_1231_, v_a_1225_, v_a_1226_, v_a_1227_, v_a_1228_);
lean_dec(v_a_1228_);
lean_dec_ref(v_a_1227_);
lean_dec(v_a_1226_);
lean_dec_ref(v_a_1225_);
return v_res_1232_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27(lean_object* v_00_u03b1_1233_, lean_object* v_typeName_1234_, lean_object* v_value_1235_, uint8_t v_safety_1236_, uint8_t v_checkMeta_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_){
_start:
{
lean_object* v___x_1243_; 
v___x_1243_ = l_Lean_Meta_evalExpr_x27___redArg(v_typeName_1234_, v_value_1235_, v_safety_1236_, v_checkMeta_1237_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_);
return v___x_1243_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr_x27___boxed(lean_object* v_00_u03b1_1244_, lean_object* v_typeName_1245_, lean_object* v_value_1246_, lean_object* v_safety_1247_, lean_object* v_checkMeta_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_){
_start:
{
uint8_t v_safety_boxed_1254_; uint8_t v_checkMeta_boxed_1255_; lean_object* v_res_1256_; 
v_safety_boxed_1254_ = lean_unbox(v_safety_1247_);
v_checkMeta_boxed_1255_ = lean_unbox(v_checkMeta_1248_);
v_res_1256_ = l_Lean_Meta_evalExpr_x27(v_00_u03b1_1244_, v_typeName_1245_, v_value_1246_, v_safety_boxed_1254_, v_checkMeta_boxed_1255_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_);
lean_dec(v_a_1252_);
lean_dec_ref(v_a_1251_);
lean_dec(v_a_1250_);
lean_dec_ref(v_a_1249_);
return v_res_1256_;
}
}
static lean_object* _init_l_Lean_Meta_evalExpr___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1260_; lean_object* v___x_1261_; 
v___x_1260_ = ((lean_object*)(l_Lean_Meta_evalExpr___redArg___lam__0___closed__1));
v___x_1261_ = l_Lean_stringToMessageData(v___x_1260_);
return v___x_1261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___redArg___lam__0(lean_object* v_expectedType_1262_, lean_object* v_type_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_){
_start:
{
lean_object* v___x_1269_; 
lean_inc_ref(v_expectedType_1262_);
lean_inc_ref(v_type_1263_);
v___x_1269_ = l_Lean_Meta_isExprDefEq(v_type_1263_, v_expectedType_1262_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_);
if (lean_ptr_tag(v___x_1269_) == 0)
{
lean_object* v_a_1270_; lean_object* v___x_1272_; uint8_t v_isShared_1273_; uint8_t v_isSharedCheck_1294_; 
v_a_1270_ = lean_ctor_get(v___x_1269_, 0);
v_isSharedCheck_1294_ = !lean_is_exclusive(v___x_1269_);
if (v_isSharedCheck_1294_ == 0)
{
v___x_1272_ = v___x_1269_;
v_isShared_1273_ = v_isSharedCheck_1294_;
goto v_resetjp_1271_;
}
else
{
lean_inc(v_a_1270_);
lean_dec(v___x_1269_);
v___x_1272_ = lean_box(0);
v_isShared_1273_ = v_isSharedCheck_1294_;
goto v_resetjp_1271_;
}
v_resetjp_1271_:
{
uint8_t v___x_1274_; 
v___x_1274_ = lean_unbox(v_a_1270_);
lean_dec(v_a_1270_);
if (v___x_1274_ == 0)
{
lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
lean_del_object(v___x_1272_);
v___x_1275_ = lean_box(0);
v___x_1276_ = ((lean_object*)(l_Lean_Meta_evalExpr___redArg___lam__0___closed__0));
v___x_1277_ = l_Lean_Meta_mkHasTypeButIsExpectedMsg___redArg(v_type_1263_, v_expectedType_1262_, v___x_1275_, v___x_1276_, v___y_1264_);
if (lean_ptr_tag(v___x_1277_) == 0)
{
lean_object* v_a_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; 
v_a_1278_ = lean_ctor_get(v___x_1277_, 0);
lean_inc(v_a_1278_);
lean_dec_ref_known(v___x_1277_, 1);
v___x_1279_ = lean_obj_once(&l_Lean_Meta_evalExpr___redArg___lam__0___closed__2, &l_Lean_Meta_evalExpr___redArg___lam__0___closed__2_once, _init_l_Lean_Meta_evalExpr___redArg___lam__0___closed__2);
v___x_1280_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1279_);
lean_ctor_set(v___x_1280_, 1, v_a_1278_);
v___x_1281_ = l_Lean_throwError___at___00Lean_Meta_evalExprCore_spec__6___redArg(v___x_1280_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_);
return v___x_1281_;
}
else
{
lean_object* v_a_1282_; lean_object* v___x_1284_; uint8_t v_isShared_1285_; uint8_t v_isSharedCheck_1289_; 
v_a_1282_ = lean_ctor_get(v___x_1277_, 0);
v_isSharedCheck_1289_ = !lean_is_exclusive(v___x_1277_);
if (v_isSharedCheck_1289_ == 0)
{
v___x_1284_ = v___x_1277_;
v_isShared_1285_ = v_isSharedCheck_1289_;
goto v_resetjp_1283_;
}
else
{
lean_inc(v_a_1282_);
lean_dec(v___x_1277_);
v___x_1284_ = lean_box(0);
v_isShared_1285_ = v_isSharedCheck_1289_;
goto v_resetjp_1283_;
}
v_resetjp_1283_:
{
lean_object* v___x_1287_; 
if (v_isShared_1285_ == 0)
{
v___x_1287_ = v___x_1284_;
goto v_reusejp_1286_;
}
else
{
lean_object* v_reuseFailAlloc_1288_; 
v_reuseFailAlloc_1288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1288_, 0, v_a_1282_);
v___x_1287_ = v_reuseFailAlloc_1288_;
goto v_reusejp_1286_;
}
v_reusejp_1286_:
{
return v___x_1287_;
}
}
}
}
else
{
lean_object* v___x_1290_; lean_object* v___x_1292_; 
lean_dec_ref(v_type_1263_);
lean_dec_ref(v_expectedType_1262_);
v___x_1290_ = lean_box(0);
if (v_isShared_1273_ == 0)
{
lean_ctor_set(v___x_1272_, 0, v___x_1290_);
v___x_1292_ = v___x_1272_;
goto v_reusejp_1291_;
}
else
{
lean_object* v_reuseFailAlloc_1293_; 
v_reuseFailAlloc_1293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1293_, 0, v___x_1290_);
v___x_1292_ = v_reuseFailAlloc_1293_;
goto v_reusejp_1291_;
}
v_reusejp_1291_:
{
return v___x_1292_;
}
}
}
}
else
{
lean_object* v_a_1295_; lean_object* v___x_1297_; uint8_t v_isShared_1298_; uint8_t v_isSharedCheck_1302_; 
lean_dec_ref(v_type_1263_);
lean_dec_ref(v_expectedType_1262_);
v_a_1295_ = lean_ctor_get(v___x_1269_, 0);
v_isSharedCheck_1302_ = !lean_is_exclusive(v___x_1269_);
if (v_isSharedCheck_1302_ == 0)
{
v___x_1297_ = v___x_1269_;
v_isShared_1298_ = v_isSharedCheck_1302_;
goto v_resetjp_1296_;
}
else
{
lean_inc(v_a_1295_);
lean_dec(v___x_1269_);
v___x_1297_ = lean_box(0);
v_isShared_1298_ = v_isSharedCheck_1302_;
goto v_resetjp_1296_;
}
v_resetjp_1296_:
{
lean_object* v___x_1300_; 
if (v_isShared_1298_ == 0)
{
v___x_1300_ = v___x_1297_;
goto v_reusejp_1299_;
}
else
{
lean_object* v_reuseFailAlloc_1301_; 
v_reuseFailAlloc_1301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1301_, 0, v_a_1295_);
v___x_1300_ = v_reuseFailAlloc_1301_;
goto v_reusejp_1299_;
}
v_reusejp_1299_:
{
return v___x_1300_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___redArg___lam__0___boxed(lean_object* v_expectedType_1303_, lean_object* v_type_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_){
_start:
{
lean_object* v_res_1310_; 
v_res_1310_ = l_Lean_Meta_evalExpr___redArg___lam__0(v_expectedType_1303_, v_type_1304_, v___y_1305_, v___y_1306_, v___y_1307_, v___y_1308_);
lean_dec(v___y_1308_);
lean_dec_ref(v___y_1307_);
lean_dec(v___y_1306_);
lean_dec_ref(v___y_1305_);
return v_res_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___redArg(lean_object* v_expectedType_1311_, lean_object* v_value_1312_, uint8_t v_safety_1313_, uint8_t v_checkMeta_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_){
_start:
{
lean_object* v___f_1320_; lean_object* v___x_1321_; 
v___f_1320_ = lean_alloc_closure((void*)(l_Lean_Meta_evalExpr___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1320_, 0, v_expectedType_1311_);
v___x_1321_ = l_Lean_Meta_evalExprCore___redArg(v_value_1312_, v___f_1320_, v_safety_1313_, v_checkMeta_1314_, v_a_1315_, v_a_1316_, v_a_1317_, v_a_1318_);
return v___x_1321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___redArg___boxed(lean_object* v_expectedType_1322_, lean_object* v_value_1323_, lean_object* v_safety_1324_, lean_object* v_checkMeta_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_){
_start:
{
uint8_t v_safety_boxed_1331_; uint8_t v_checkMeta_boxed_1332_; lean_object* v_res_1333_; 
v_safety_boxed_1331_ = lean_unbox(v_safety_1324_);
v_checkMeta_boxed_1332_ = lean_unbox(v_checkMeta_1325_);
v_res_1333_ = l_Lean_Meta_evalExpr___redArg(v_expectedType_1322_, v_value_1323_, v_safety_boxed_1331_, v_checkMeta_boxed_1332_, v_a_1326_, v_a_1327_, v_a_1328_, v_a_1329_);
lean_dec(v_a_1329_);
lean_dec_ref(v_a_1328_);
lean_dec(v_a_1327_);
lean_dec_ref(v_a_1326_);
return v_res_1333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr(lean_object* v_00_u03b1_1334_, lean_object* v_expectedType_1335_, lean_object* v_value_1336_, uint8_t v_safety_1337_, uint8_t v_checkMeta_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_){
_start:
{
lean_object* v___x_1344_; 
v___x_1344_ = l_Lean_Meta_evalExpr___redArg(v_expectedType_1335_, v_value_1336_, v_safety_1337_, v_checkMeta_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_);
return v___x_1344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_evalExpr___boxed(lean_object* v_00_u03b1_1345_, lean_object* v_expectedType_1346_, lean_object* v_value_1347_, lean_object* v_safety_1348_, lean_object* v_checkMeta_1349_, lean_object* v_a_1350_, lean_object* v_a_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_, lean_object* v_a_1354_){
_start:
{
uint8_t v_safety_boxed_1355_; uint8_t v_checkMeta_boxed_1356_; lean_object* v_res_1357_; 
v_safety_boxed_1355_ = lean_unbox(v_safety_1348_);
v_checkMeta_boxed_1356_ = lean_unbox(v_checkMeta_1349_);
v_res_1357_ = l_Lean_Meta_evalExpr(v_00_u03b1_1345_, v_expectedType_1346_, v_value_1347_, v_safety_boxed_1355_, v_checkMeta_boxed_1356_, v_a_1350_, v_a_1351_, v_a_1352_, v_a_1353_);
lean_dec(v_a_1353_);
lean_dec_ref(v_a_1352_);
lean_dec(v_a_1351_);
lean_dec_ref(v_a_1350_);
return v_res_1357_;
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
