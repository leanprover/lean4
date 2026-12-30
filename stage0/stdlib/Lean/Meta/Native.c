// Lean compiler output
// Module: Lean.Meta.Native
// Imports: public import Lean.Meta.Basic import Lean.Util.CollectLevelParams import Lean.Elab.DeclarationRange import Lean.Compiler.Options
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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
extern lean_object* l_Lean_instMonadExceptOfExceptionCoreM;
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_addNativeComputationRef(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_collectLevelParams(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_DeclNameGenerator_mkUniqueName(lean_object*, lean_object*, lean_object*);
uint8_t lean_has_compile_error(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Environment_evalConst___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
extern lean_object* l_Lean_meta_restrict;
extern lean_object* l_Lean_Elab_abortCommandExceptionId;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_markMeta(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addAndCompile(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_Compiler_compiler_relaxedMetaCheck;
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
extern lean_object* l_Lean_maxRecDepth;
extern lean_object* l_Lean_Compiler_compiler_postponeCompile;
extern lean_object* l_Lean_Elab_async;
lean_object* l_Lean_Environment_unlockAsync(lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
lean_object* l_Lean_DeclarationRange_ofStringPositions(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
extern lean_object* l_Lean_declRangeExt;
uint8_t l_Lean_MapDeclarationExtension_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MapDeclarationExtension_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_indentExpr(lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instMonadEnvMetaM;
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Core_instMonadQuotationCoreM;
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadFunctor___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadFunctor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instAddMessageContextMetaM;
lean_object* l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Core_instMonadOptionsCoreM;
lean_object* l_Lean_instMonadOptionsOfMonadLift___redArg(lean_object*, lean_object*);
lean_object* l_Lean_evalConst___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_success_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_success_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_notTrue_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_notTrue_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__1;
static const lean_closure_object l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__2 = (const lean_object*)&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__3 = (const lean_object*)&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__4 = (const lean_object*)&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__5 = (const lean_object*)&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__6;
static lean_once_cell_t l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__7;
static lean_once_cell_t l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__8;
static lean_once_cell_t l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__9;
static lean_once_cell_t l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__10;
static lean_once_cell_t l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__11;
static const lean_closure_object l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadFunctor___redArg___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__12 = (const lean_object*)&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__12_value;
static const lean_closure_object l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__13 = (const lean_object*)&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__13_value;
static const lean_closure_object l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_instMonadFunctor___aux__1___boxed, .m_arity = 7, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__14 = (const lean_object*)&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__14_value;
static const lean_closure_object l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__15 = (const lean_object*)&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__15_value;
static lean_once_cell_t l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__16;
static lean_once_cell_t l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__17;
static lean_once_cell_t l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__18;
static lean_once_cell_t l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__19;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_nativeEqTrue_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_nativeEqTrue_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_nativeEqTrue_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_nativeEqTrue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkAuxDeclName___at___00Lean_Meta_nativeEqTrue_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Meta_nativeEqTrue_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkAuxDeclName___at___00Lean_Meta_nativeEqTrue_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Meta_nativeEqTrue_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_nativeEqTrue_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_nativeEqTrue_spec__6___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7_spec__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7_spec__11___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7_spec__11___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7_spec__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7_spec__11___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7_spec__11___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7_spec__11___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7_spec__11(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4_spec__7___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4_spec__7___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7___redArg___boxed(lean_object*);
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Cannot evaluate `"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__1;
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "`: code generation is disabled by `meta.restrict`"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__2 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_nativeEqTrue___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Tactic `"};
static const lean_object* l_Lean_Meta_nativeEqTrue___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___lam__0___closed__1;
static const lean_string_object l_Lean_Meta_nativeEqTrue___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "` failed: Could not evaluate decidable instance. Error: "};
static const lean_object* l_Lean_Meta_nativeEqTrue___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___lam__0___closed__3;
static const lean_string_object l_Lean_Meta_nativeEqTrue___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Meta_nativeEqTrue___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_Meta_nativeEqTrue___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_nativeEqTrue___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l_Lean_Meta_nativeEqTrue___lam__0___closed__5 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___lam__0___closed__5_value;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___lam__0___closed__6;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___lam__0___closed__7;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___lam__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___lam__0___closed__8;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___lam__0___closed__9;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___lam__0___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___lam__0___closed__10;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___lam__0___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___lam__0___closed__11;
static const lean_string_object l_Lean_Meta_nativeEqTrue___lam__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "` failed. Error: "};
static const lean_object* l_Lean_Meta_nativeEqTrue___lam__0___closed__12 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___lam__0___closed__12_value;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___lam__0___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___lam__0___closed__13;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_nativeEqTrue___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_nativeEqTrue___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getDeclarationRange_x3f___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getDeclarationRange_x3f___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___closed__0;
static lean_once_cell_t l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_nativeEqTrue_spec__9(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___closed__0;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___closed__1;
static const lean_array_object l_Lean_Meta_nativeEqTrue___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_nativeEqTrue___closed__2 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___closed__2_value;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___closed__3;
static const lean_string_object l_Lean_Meta_nativeEqTrue___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_native"};
static const lean_object* l_Lean_Meta_nativeEqTrue___closed__4 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___closed__4_value;
static const lean_ctor_object l_Lean_Meta_nativeEqTrue___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_nativeEqTrue___closed__4_value),LEAN_SCALAR_PTR_LITERAL(167, 17, 188, 127, 248, 12, 59, 169)}};
static const lean_object* l_Lean_Meta_nativeEqTrue___closed__5 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___closed__5_value;
static const lean_string_object l_Lean_Meta_nativeEqTrue___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "decl"};
static const lean_object* l_Lean_Meta_nativeEqTrue___closed__6 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___closed__6_value;
static const lean_ctor_object l_Lean_Meta_nativeEqTrue___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_nativeEqTrue___closed__6_value),LEAN_SCALAR_PTR_LITERAL(122, 197, 108, 116, 168, 105, 88, 191)}};
static const lean_object* l_Lean_Meta_nativeEqTrue___closed__7 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___closed__7_value;
static const lean_string_object l_Lean_Meta_nativeEqTrue___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ax"};
static const lean_object* l_Lean_Meta_nativeEqTrue___closed__8 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___closed__8_value;
static const lean_ctor_object l_Lean_Meta_nativeEqTrue___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_nativeEqTrue___closed__8_value),LEAN_SCALAR_PTR_LITERAL(79, 222, 122, 135, 172, 245, 68, 224)}};
static const lean_object* l_Lean_Meta_nativeEqTrue___closed__9 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___closed__9_value;
static const lean_string_object l_Lean_Meta_nativeEqTrue___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_nativeEqTrue___closed__10 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___closed__10_value;
static const lean_ctor_object l_Lean_Meta_nativeEqTrue___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_nativeEqTrue___closed__10_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_nativeEqTrue___closed__11 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___closed__11_value;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___closed__12;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___closed__13;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___closed__14;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___closed__15;
static const lean_string_object l_Lean_Meta_nativeEqTrue___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Meta_nativeEqTrue___closed__16 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___closed__16_value;
static const lean_ctor_object l_Lean_Meta_nativeEqTrue___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_nativeEqTrue___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_nativeEqTrue___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_nativeEqTrue___closed__17_value_aux_0),((lean_object*)&l_Lean_Meta_nativeEqTrue___closed__16_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_Meta_nativeEqTrue___closed__17 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___closed__17_value;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___closed__18;
static const lean_string_object l_Lean_Meta_nativeEqTrue___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "` failed: Cannot native decide proposition with metavariables:"};
static const lean_object* l_Lean_Meta_nativeEqTrue___closed__19 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___closed__19_value;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___closed__20;
static const lean_string_object l_Lean_Meta_nativeEqTrue___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "` failed: Cannot native decide proposition with free variables:"};
static const lean_object* l_Lean_Meta_nativeEqTrue___closed__21 = (const lean_object*)&l_Lean_Meta_nativeEqTrue___closed__21_value;
static lean_once_cell_t l_Lean_Meta_nativeEqTrue___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_nativeEqTrue___closed__22;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_nativeEqTrue(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_nativeEqTrue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getDeclarationRange_x3f___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getDeclarationRange_x3f___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Meta_NativeEqTrueResult_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (!lean_is_scalar(v_t_5_))
{
lean_object* v_prf_7_; lean_object* v___x_8_; 
v_prf_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_prf_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_prf_7_);
return v___x_8_;
}
else
{
return v_k_6_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_ctorElim(lean_object* v_motive_9_, lean_object* v_ctorIdx_10_, lean_object* v_t_11_, lean_object* v_h_12_, lean_object* v_k_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Lean_Meta_NativeEqTrueResult_ctorElim___redArg(v_t_11_, v_k_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Lean_Meta_NativeEqTrueResult_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_17_, v_h_18_, v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_success_elim___redArg(lean_object* v_t_21_, lean_object* v_success_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = l_Lean_Meta_NativeEqTrueResult_ctorElim___redArg(v_t_21_, v_success_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_success_elim(lean_object* v_motive_24_, lean_object* v_t_25_, lean_object* v_h_26_, lean_object* v_success_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Lean_Meta_NativeEqTrueResult_ctorElim___redArg(v_t_25_, v_success_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_notTrue_elim___redArg(lean_object* v_t_29_, lean_object* v_notTrue_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lean_Meta_NativeEqTrueResult_ctorElim___redArg(v_t_29_, v_notTrue_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_NativeEqTrueResult_notTrue_elim(lean_object* v_motive_32_, lean_object* v_t_33_, lean_object* v_h_34_, lean_object* v_notTrue_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Lean_Meta_NativeEqTrueResult_ctorElim___redArg(v_t_33_, v_notTrue_35_);
return v___x_36_;
}
}
static lean_object* _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__0(void){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = l_instMonadEIO___redArg();
return v___x_37_;
}
}
static lean_object* _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__1(void){
_start:
{
lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_38_ = lean_obj_once(&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__0, &l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__0_once, _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__0);
v___x_39_ = l_StateRefT_x27_instMonad___redArg(v___x_38_);
return v___x_39_;
}
}
static lean_object* _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__6(void){
_start:
{
lean_object* v___x_44_; lean_object* v___f_45_; 
v___x_44_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_45_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_45_, 0, v___x_44_);
return v___f_45_;
}
}
static lean_object* _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__7(void){
_start:
{
lean_object* v___x_46_; lean_object* v___f_47_; 
v___x_46_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_47_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_47_, 0, v___x_46_);
return v___f_47_;
}
}
static lean_object* _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__8(void){
_start:
{
lean_object* v___f_48_; lean_object* v___f_49_; lean_object* v___x_50_; 
v___f_48_ = lean_obj_once(&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__7, &l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__7_once, _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__7);
v___f_49_ = lean_obj_once(&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__6, &l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__6_once, _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__6);
v___x_50_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_50_, 0, v___f_49_);
lean_ctor_set(v___x_50_, 1, v___f_48_);
return v___x_50_;
}
}
static lean_object* _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__9(void){
_start:
{
lean_object* v___x_51_; lean_object* v___f_52_; 
v___x_51_ = lean_obj_once(&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__8, &l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__8_once, _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__8);
v___f_52_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_52_, 0, v___x_51_);
return v___f_52_;
}
}
static lean_object* _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__10(void){
_start:
{
lean_object* v___x_53_; lean_object* v___f_54_; 
v___x_53_ = lean_obj_once(&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__8, &l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__8_once, _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__8);
v___f_54_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_54_, 0, v___x_53_);
return v___f_54_;
}
}
static lean_object* _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__11(void){
_start:
{
lean_object* v___f_55_; lean_object* v___f_56_; lean_object* v___x_57_; 
v___f_55_ = lean_obj_once(&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__10, &l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__10_once, _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__10);
v___f_56_ = lean_obj_once(&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__9, &l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__9_once, _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__9);
v___x_57_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_57_, 0, v___f_56_);
lean_ctor_set(v___x_57_, 1, v___f_55_);
return v___x_57_;
}
}
static lean_object* _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__16(void){
_start:
{
lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_62_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_63_ = ((lean_object*)(l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__15));
v___x_64_ = ((lean_object*)(l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__14));
v___x_65_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_64_, v___x_63_, v___x_62_);
return v___x_65_;
}
}
static lean_object* _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__17(void){
_start:
{
lean_object* v___x_66_; lean_object* v___f_67_; lean_object* v___f_68_; lean_object* v___x_69_; 
v___x_66_ = lean_obj_once(&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__16, &l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__16_once, _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__16);
v___f_67_ = ((lean_object*)(l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__13));
v___f_68_ = ((lean_object*)(l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__12));
v___x_69_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_68_, v___f_67_, v___x_66_);
return v___x_69_;
}
}
static lean_object* _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__18(void){
_start:
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_70_ = l_Lean_Core_instMonadOptionsCoreM;
v___x_71_ = ((lean_object*)(l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__15));
v___x_72_ = l_Lean_instMonadOptionsOfMonadLift___redArg(v___x_71_, v___x_70_);
return v___x_72_;
}
}
static lean_object* _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__19(void){
_start:
{
lean_object* v___x_73_; lean_object* v___f_74_; lean_object* v___x_75_; 
v___x_73_ = lean_obj_once(&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__18, &l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__18_once, _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__18);
v___f_74_ = ((lean_object*)(l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__13));
v___x_75_ = l_Lean_instMonadOptionsOfMonadLift___redArg(v___f_74_, v___x_73_);
return v___x_75_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1(lean_object* v_auxDeclName_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_){
_start:
{
lean_object* v___x_82_; lean_object* v_toApplicative_83_; lean_object* v_toFunctor_84_; lean_object* v_toSeq_85_; lean_object* v_toSeqLeft_86_; lean_object* v_toSeqRight_87_; lean_object* v___f_88_; lean_object* v___f_89_; lean_object* v___f_90_; lean_object* v___f_91_; lean_object* v___x_92_; lean_object* v___f_93_; lean_object* v___f_94_; lean_object* v___f_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v_toApplicative_99_; lean_object* v___x_101_; uint8_t v_isShared_102_; uint8_t v_isSharedCheck_137_; 
v___x_82_ = lean_obj_once(&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__1, &l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__1_once, _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__1);
v_toApplicative_83_ = lean_ctor_get(v___x_82_, 0);
v_toFunctor_84_ = lean_ctor_get(v_toApplicative_83_, 0);
v_toSeq_85_ = lean_ctor_get(v_toApplicative_83_, 2);
v_toSeqLeft_86_ = lean_ctor_get(v_toApplicative_83_, 3);
v_toSeqRight_87_ = lean_ctor_get(v_toApplicative_83_, 4);
v___f_88_ = ((lean_object*)(l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__2));
v___f_89_ = ((lean_object*)(l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__3));
lean_inc_ref_n(v_toFunctor_84_, 2);
v___f_90_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_90_, 0, v_toFunctor_84_);
v___f_91_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_91_, 0, v_toFunctor_84_);
v___x_92_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_92_, 0, v___f_90_);
lean_ctor_set(v___x_92_, 1, v___f_91_);
lean_inc(v_toSeqRight_87_);
v___f_93_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_93_, 0, v_toSeqRight_87_);
lean_inc(v_toSeqLeft_86_);
v___f_94_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_94_, 0, v_toSeqLeft_86_);
lean_inc(v_toSeq_85_);
v___f_95_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_95_, 0, v_toSeq_85_);
v___x_96_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_96_, 0, v___x_92_);
lean_ctor_set(v___x_96_, 1, v___f_88_);
lean_ctor_set(v___x_96_, 2, v___f_95_);
lean_ctor_set(v___x_96_, 3, v___f_94_);
lean_ctor_set(v___x_96_, 4, v___f_93_);
v___x_97_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_97_, 0, v___x_96_);
lean_ctor_set(v___x_97_, 1, v___f_89_);
v___x_98_ = l_StateRefT_x27_instMonad___redArg(v___x_97_);
v_toApplicative_99_ = lean_ctor_get(v___x_98_, 0);
v_isSharedCheck_137_ = !lean_is_exclusive(v___x_98_);
if (v_isSharedCheck_137_ == 0)
{
lean_object* v_unused_138_; 
v_unused_138_ = lean_ctor_get(v___x_98_, 1);
lean_dec(v_unused_138_);
v___x_101_ = v___x_98_;
v_isShared_102_ = v_isSharedCheck_137_;
goto v_resetjp_100_;
}
else
{
lean_inc(v_toApplicative_99_);
lean_dec(v___x_98_);
v___x_101_ = lean_box(0);
v_isShared_102_ = v_isSharedCheck_137_;
goto v_resetjp_100_;
}
v_resetjp_100_:
{
lean_object* v_toFunctor_103_; lean_object* v_toSeq_104_; lean_object* v_toSeqLeft_105_; lean_object* v_toSeqRight_106_; lean_object* v___x_108_; uint8_t v_isShared_109_; uint8_t v_isSharedCheck_135_; 
v_toFunctor_103_ = lean_ctor_get(v_toApplicative_99_, 0);
v_toSeq_104_ = lean_ctor_get(v_toApplicative_99_, 2);
v_toSeqLeft_105_ = lean_ctor_get(v_toApplicative_99_, 3);
v_toSeqRight_106_ = lean_ctor_get(v_toApplicative_99_, 4);
v_isSharedCheck_135_ = !lean_is_exclusive(v_toApplicative_99_);
if (v_isSharedCheck_135_ == 0)
{
lean_object* v_unused_136_; 
v_unused_136_ = lean_ctor_get(v_toApplicative_99_, 1);
lean_dec(v_unused_136_);
v___x_108_ = v_toApplicative_99_;
v_isShared_109_ = v_isSharedCheck_135_;
goto v_resetjp_107_;
}
else
{
lean_inc(v_toSeqRight_106_);
lean_inc(v_toSeqLeft_105_);
lean_inc(v_toSeq_104_);
lean_inc(v_toFunctor_103_);
lean_dec(v_toApplicative_99_);
v___x_108_ = lean_box(0);
v_isShared_109_ = v_isSharedCheck_135_;
goto v_resetjp_107_;
}
v_resetjp_107_:
{
lean_object* v___f_110_; lean_object* v___f_111_; lean_object* v___f_112_; lean_object* v___f_113_; lean_object* v___x_114_; lean_object* v___f_115_; lean_object* v___f_116_; lean_object* v___f_117_; lean_object* v___x_119_; 
v___f_110_ = ((lean_object*)(l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__4));
v___f_111_ = ((lean_object*)(l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__5));
lean_inc_ref(v_toFunctor_103_);
v___f_112_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_112_, 0, v_toFunctor_103_);
v___f_113_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_113_, 0, v_toFunctor_103_);
v___x_114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_114_, 0, v___f_112_);
lean_ctor_set(v___x_114_, 1, v___f_113_);
v___f_115_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_115_, 0, v_toSeqRight_106_);
v___f_116_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_116_, 0, v_toSeqLeft_105_);
v___f_117_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_117_, 0, v_toSeq_104_);
if (v_isShared_109_ == 0)
{
lean_ctor_set(v___x_108_, 4, v___f_115_);
lean_ctor_set(v___x_108_, 3, v___f_116_);
lean_ctor_set(v___x_108_, 2, v___f_117_);
lean_ctor_set(v___x_108_, 1, v___f_110_);
lean_ctor_set(v___x_108_, 0, v___x_114_);
v___x_119_ = v___x_108_;
goto v_reusejp_118_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_114_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v___f_110_);
lean_ctor_set(v_reuseFailAlloc_134_, 2, v___f_117_);
lean_ctor_set(v_reuseFailAlloc_134_, 3, v___f_116_);
lean_ctor_set(v_reuseFailAlloc_134_, 4, v___f_115_);
v___x_119_ = v_reuseFailAlloc_134_;
goto v_reusejp_118_;
}
v_reusejp_118_:
{
lean_object* v___x_121_; 
if (v_isShared_102_ == 0)
{
lean_ctor_set(v___x_101_, 1, v___f_111_);
lean_ctor_set(v___x_101_, 0, v___x_119_);
v___x_121_ = v___x_101_;
goto v_reusejp_120_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v___x_119_);
lean_ctor_set(v_reuseFailAlloc_133_, 1, v___f_111_);
v___x_121_ = v_reuseFailAlloc_133_;
goto v_reusejp_120_;
}
v_reusejp_120_:
{
lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v_toMonadRef_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; uint8_t v___x_130_; lean_object* v___x_63__overap_131_; lean_object* v___x_132_; 
v___x_122_ = l_Lean_Meta_instMonadEnvMetaM;
v___x_123_ = lean_obj_once(&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__11, &l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__11_once, _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__11);
v___x_124_ = lean_obj_once(&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__17, &l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__17_once, _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__17);
v_toMonadRef_125_ = lean_ctor_get(v___x_124_, 0);
v___x_126_ = l_Lean_Meta_instAddMessageContextMetaM;
lean_inc_ref(v___x_121_);
v___x_127_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___x_126_, v___x_121_);
lean_inc_ref(v_toMonadRef_125_);
v___x_128_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_128_, 0, v___x_123_);
lean_ctor_set(v___x_128_, 1, v_toMonadRef_125_);
lean_ctor_set(v___x_128_, 2, v___x_127_);
v___x_129_ = lean_obj_once(&l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__19, &l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__19_once, _init_l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___closed__19);
v___x_130_ = 1;
v___x_63__overap_131_ = l_Lean_evalConst___redArg(v___x_121_, v___x_122_, v___x_128_, v___x_129_, v_auxDeclName_76_, v___x_130_);
lean_inc(v_a_80_);
lean_inc_ref(v_a_79_);
lean_inc(v_a_78_);
lean_inc_ref(v_a_77_);
v___x_132_ = lean_apply_5(v___x_63__overap_131_, v_a_77_, v_a_78_, v_a_79_, v_a_80_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_132_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_132_);
lean_dec_ref(v___x_132_);
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1___boxed(lean_object* v_auxDeclName_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_){
_start:
{
lean_object* v_res_145_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Native_0__Lean_Meta_nativeEqTrue_unsafe__1(v_auxDeclName_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_);
v_res_145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_145_, 0, _res.v0);
}
lean_dec(v_a_143_);
lean_dec_ref(v_a_142_);
lean_dec(v_a_141_);
lean_dec_ref(v_a_140_);
return v_res_145_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_nativeEqTrue_spec__0___redArg(lean_object* v_e_146_, lean_object* v___y_147_){
_start:
{
uint8_t v___x_149_; 
v___x_149_ = l_Lean_Expr_hasMVar(v_e_146_);
if (v___x_149_ == 0)
{
uint8_t v_tag_150_; 
v_tag_150_ = 0;
struct lean_results_1 _res = {v_e_146_, v_tag_150_};
return _res;
}
else
{
lean_object* v___x_151_; lean_object* v_mctx_152_; lean_object* v___x_153_; lean_object* v_fst_154_; lean_object* v_snd_155_; lean_object* v___x_156_; lean_object* v_cache_157_; lean_object* v_zetaDeltaFVarIds_158_; lean_object* v_postponed_159_; lean_object* v_diag_160_; lean_object* v___x_162_; uint8_t v_isShared_163_; uint8_t v_isSharedCheck_169_; 
v___x_151_ = lean_st_ref_get(v___y_147_);
v_mctx_152_ = lean_ctor_get(v___x_151_, 0);
lean_inc_ref(v_mctx_152_);
lean_dec(v___x_151_);
v___x_153_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_146_, v_mctx_152_);
v_fst_154_ = lean_ctor_get(v___x_153_, 0);
lean_inc(v_fst_154_);
v_snd_155_ = lean_ctor_get(v___x_153_, 1);
lean_inc(v_snd_155_);
lean_dec_ref(v___x_153_);
v___x_156_ = lean_st_ref_take(v___y_147_);
v_cache_157_ = lean_ctor_get(v___x_156_, 1);
v_zetaDeltaFVarIds_158_ = lean_ctor_get(v___x_156_, 2);
v_postponed_159_ = lean_ctor_get(v___x_156_, 3);
v_diag_160_ = lean_ctor_get(v___x_156_, 4);
v_isSharedCheck_169_ = !lean_is_exclusive(v___x_156_);
if (v_isSharedCheck_169_ == 0)
{
lean_object* v_unused_170_; 
v_unused_170_ = lean_ctor_get(v___x_156_, 0);
lean_dec(v_unused_170_);
v___x_162_ = v___x_156_;
v_isShared_163_ = v_isSharedCheck_169_;
goto v_resetjp_161_;
}
else
{
lean_inc(v_diag_160_);
lean_inc(v_postponed_159_);
lean_inc(v_zetaDeltaFVarIds_158_);
lean_inc(v_cache_157_);
lean_dec(v___x_156_);
v___x_162_ = lean_box(0);
v_isShared_163_ = v_isSharedCheck_169_;
goto v_resetjp_161_;
}
v_resetjp_161_:
{
lean_object* v___x_165_; 
if (v_isShared_163_ == 0)
{
lean_ctor_set(v___x_162_, 0, v_snd_155_);
v___x_165_ = v___x_162_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v_snd_155_);
lean_ctor_set(v_reuseFailAlloc_168_, 1, v_cache_157_);
lean_ctor_set(v_reuseFailAlloc_168_, 2, v_zetaDeltaFVarIds_158_);
lean_ctor_set(v_reuseFailAlloc_168_, 3, v_postponed_159_);
lean_ctor_set(v_reuseFailAlloc_168_, 4, v_diag_160_);
v___x_165_ = v_reuseFailAlloc_168_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
lean_object* v___x_166_; uint8_t v_tag_167_; 
v___x_166_ = lean_st_ref_put(v___y_147_, v___x_165_);
v_tag_167_ = 0;
struct lean_results_1 _res = {v_fst_154_, v_tag_167_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_nativeEqTrue_spec__0___redArg___boxed(lean_object* v_e_171_, lean_object* v___y_172_, lean_object* v___y_173_){
_start:
{
lean_object* v_res_174_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_nativeEqTrue_spec__0___redArg(v_e_171_, v___y_172_);
v_res_174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_174_, 0, _res.v0);
}
lean_dec(v___y_172_);
return v_res_174_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_nativeEqTrue_spec__0(lean_object* v_e_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_nativeEqTrue_spec__0___redArg(v_e_175_, v___y_177_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_nativeEqTrue_spec__0___boxed(lean_object* v_e_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_){
_start:
{
lean_object* v_res_189_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_nativeEqTrue_spec__0(v_e_183_, v___y_184_, v___y_185_, v___y_186_, v___y_187_);
v_res_189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_189_, 0, _res.v0);
}
lean_dec(v___y_187_);
lean_dec_ref(v___y_186_);
lean_dec(v___y_185_);
lean_dec_ref(v___y_184_);
return v_res_189_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkAuxDeclName___at___00Lean_Meta_nativeEqTrue_spec__1___redArg(lean_object* v_kind_190_, lean_object* v___y_191_){
_start:
{
lean_object* v___x_193_; lean_object* v_auxDeclNGen_194_; lean_object* v___x_195_; lean_object* v_env_196_; lean_object* v___x_197_; lean_object* v_fst_198_; lean_object* v_snd_199_; lean_object* v___x_200_; lean_object* v_env_201_; lean_object* v_nextMacroScope_202_; lean_object* v_ngen_203_; lean_object* v_traceState_204_; lean_object* v_cache_205_; lean_object* v_recordedDeps_206_; lean_object* v_messages_207_; lean_object* v_infoState_208_; lean_object* v_snapshotTasks_209_; lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_218_; 
v___x_193_ = lean_st_ref_get(v___y_191_);
v_auxDeclNGen_194_ = lean_ctor_get(v___x_193_, 3);
lean_inc_ref(v_auxDeclNGen_194_);
lean_dec(v___x_193_);
v___x_195_ = lean_st_ref_get(v___y_191_);
v_env_196_ = lean_ctor_get(v___x_195_, 0);
lean_inc_ref(v_env_196_);
lean_dec(v___x_195_);
v___x_197_ = l_Lean_DeclNameGenerator_mkUniqueName(v_env_196_, v_auxDeclNGen_194_, v_kind_190_);
v_fst_198_ = lean_ctor_get(v___x_197_, 0);
lean_inc(v_fst_198_);
v_snd_199_ = lean_ctor_get(v___x_197_, 1);
lean_inc(v_snd_199_);
lean_dec_ref(v___x_197_);
v___x_200_ = lean_st_ref_take(v___y_191_);
v_env_201_ = lean_ctor_get(v___x_200_, 0);
v_nextMacroScope_202_ = lean_ctor_get(v___x_200_, 1);
v_ngen_203_ = lean_ctor_get(v___x_200_, 2);
v_traceState_204_ = lean_ctor_get(v___x_200_, 4);
v_cache_205_ = lean_ctor_get(v___x_200_, 5);
v_recordedDeps_206_ = lean_ctor_get(v___x_200_, 6);
v_messages_207_ = lean_ctor_get(v___x_200_, 7);
v_infoState_208_ = lean_ctor_get(v___x_200_, 8);
v_snapshotTasks_209_ = lean_ctor_get(v___x_200_, 9);
v_isSharedCheck_218_ = !lean_is_exclusive(v___x_200_);
if (v_isSharedCheck_218_ == 0)
{
lean_object* v_unused_219_; 
v_unused_219_ = lean_ctor_get(v___x_200_, 3);
lean_dec(v_unused_219_);
v___x_211_ = v___x_200_;
v_isShared_212_ = v_isSharedCheck_218_;
goto v_resetjp_210_;
}
else
{
lean_inc(v_snapshotTasks_209_);
lean_inc(v_infoState_208_);
lean_inc(v_messages_207_);
lean_inc(v_recordedDeps_206_);
lean_inc(v_cache_205_);
lean_inc(v_traceState_204_);
lean_inc(v_ngen_203_);
lean_inc(v_nextMacroScope_202_);
lean_inc(v_env_201_);
lean_dec(v___x_200_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_218_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
lean_object* v___x_214_; 
if (v_isShared_212_ == 0)
{
lean_ctor_set(v___x_211_, 3, v_snd_199_);
v___x_214_ = v___x_211_;
goto v_reusejp_213_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v_env_201_);
lean_ctor_set(v_reuseFailAlloc_217_, 1, v_nextMacroScope_202_);
lean_ctor_set(v_reuseFailAlloc_217_, 2, v_ngen_203_);
lean_ctor_set(v_reuseFailAlloc_217_, 3, v_snd_199_);
lean_ctor_set(v_reuseFailAlloc_217_, 4, v_traceState_204_);
lean_ctor_set(v_reuseFailAlloc_217_, 5, v_cache_205_);
lean_ctor_set(v_reuseFailAlloc_217_, 6, v_recordedDeps_206_);
lean_ctor_set(v_reuseFailAlloc_217_, 7, v_messages_207_);
lean_ctor_set(v_reuseFailAlloc_217_, 8, v_infoState_208_);
lean_ctor_set(v_reuseFailAlloc_217_, 9, v_snapshotTasks_209_);
v___x_214_ = v_reuseFailAlloc_217_;
goto v_reusejp_213_;
}
v_reusejp_213_:
{
lean_object* v___x_215_; uint8_t v_tag_216_; 
v___x_215_ = lean_st_ref_put(v___y_191_, v___x_214_);
v_tag_216_ = 0;
struct lean_results_1 _res = {v_fst_198_, v_tag_216_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Meta_nativeEqTrue_spec__1___redArg___boxed(lean_object* v_kind_220_, lean_object* v___y_221_, lean_object* v___y_222_){
_start:
{
lean_object* v_res_223_; 
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00Lean_Meta_nativeEqTrue_spec__1___redArg(v_kind_220_, v___y_221_);
v_res_223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_223_, 0, _res.v0);
}
lean_dec(v___y_221_);
return v_res_223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkAuxDeclName___at___00Lean_Meta_nativeEqTrue_spec__1(lean_object* v_kind_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_){
_start:
{
return l_Lean_mkAuxDeclName___at___00Lean_Meta_nativeEqTrue_spec__1___redArg(v_kind_224_, v___y_228_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00Lean_Meta_nativeEqTrue_spec__1___boxed(lean_object* v_kind_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_){
_start:
{
lean_object* v_res_238_; 
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00Lean_Meta_nativeEqTrue_spec__1(v_kind_232_, v___y_233_, v___y_234_, v___y_235_, v___y_236_);
v_res_238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_238_, 0, _res.v0);
}
lean_dec(v___y_236_);
lean_dec_ref(v___y_235_);
lean_dec(v___y_234_);
lean_dec_ref(v___y_233_);
return v_res_238_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_239_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_240_; lean_object* v___x_241_; 
v___x_240_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__0);
v___x_241_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_241_, 0, v___x_240_);
return v___x_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg(){
_start:
{
lean_object* v___x_243_; 
v___x_243_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__1);
return v___x_243_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___boxed(lean_object* v___dummy_244_){
_start:
{
lean_object* v_res_245_; 
v_res_245_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg();
return v_res_245_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0(void){
_start:
{
lean_object* v___x_246_; 
v___x_246_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg();
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5(lean_object* v_00_u03b2_247_){
_start:
{
lean_object* v___x_248_; 
v___x_248_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0);
return v___x_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_nativeEqTrue_spec__6(lean_object* v_opts_249_, lean_object* v_opt_250_){
_start:
{
lean_object* v_name_251_; lean_object* v_defValue_252_; lean_object* v_map_253_; lean_object* v___x_254_; 
v_name_251_ = lean_ctor_get(v_opt_250_, 0);
v_defValue_252_ = lean_ctor_get(v_opt_250_, 1);
v_map_253_ = lean_ctor_get(v_opts_249_, 0);
v___x_254_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_253_, v_name_251_);
if (!lean_is_scalar(v___x_254_))
{
lean_object* v_val_255_; 
v_val_255_ = lean_ctor_get(v___x_254_, 0);
lean_inc(v_val_255_);
lean_dec_ref_known(v___x_254_, 1);
if (lean_obj_tag(v_val_255_) == 3)
{
lean_object* v_v_256_; 
v_v_256_ = lean_ctor_get(v_val_255_, 0);
lean_inc(v_v_256_);
lean_dec_ref_known(v_val_255_, 1);
return v_v_256_;
}
else
{
lean_dec(v_val_255_);
lean_inc(v_defValue_252_);
return v_defValue_252_;
}
}
else
{
lean_inc(v_defValue_252_);
return v_defValue_252_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_nativeEqTrue_spec__6___boxed(lean_object* v_opts_257_, lean_object* v_opt_258_){
_start:
{
lean_object* v_res_259_; 
v_res_259_ = l_Lean_Option_get___at___00Lean_Meta_nativeEqTrue_spec__6(v_opts_257_, v_opt_258_);
lean_dec_ref(v_opt_258_);
lean_dec_ref(v_opts_257_);
return v_res_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7_spec__11(lean_object* v_o_263_, lean_object* v_k_264_, uint8_t v_v_265_){
_start:
{
lean_object* v_map_266_; uint8_t v_hasTrace_267_; lean_object* v___x_269_; uint8_t v_isShared_270_; uint8_t v_isSharedCheck_281_; 
v_map_266_ = lean_ctor_get(v_o_263_, 0);
v_hasTrace_267_ = lean_ctor_get_uint8(v_o_263_, sizeof(void*)*1);
v_isSharedCheck_281_ = !lean_is_exclusive(v_o_263_);
if (v_isSharedCheck_281_ == 0)
{
v___x_269_ = v_o_263_;
v_isShared_270_ = v_isSharedCheck_281_;
goto v_resetjp_268_;
}
else
{
lean_inc(v_map_266_);
lean_dec(v_o_263_);
v___x_269_ = lean_box(0);
v_isShared_270_ = v_isSharedCheck_281_;
goto v_resetjp_268_;
}
v_resetjp_268_:
{
lean_object* v___x_271_; lean_object* v___x_272_; 
v___x_271_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_271_, 0, v_v_265_);
lean_inc(v_k_264_);
v___x_272_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_264_, v___x_271_, v_map_266_);
if (v_hasTrace_267_ == 0)
{
lean_object* v___x_273_; uint8_t v___x_274_; lean_object* v___x_276_; 
v___x_273_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7_spec__11___closed__1));
v___x_274_ = l_Lean_Name_isPrefixOf(v___x_273_, v_k_264_);
lean_dec(v_k_264_);
if (v_isShared_270_ == 0)
{
lean_ctor_set(v___x_269_, 0, v___x_272_);
v___x_276_ = v___x_269_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v___x_272_);
v___x_276_ = v_reuseFailAlloc_277_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
lean_ctor_set_uint8(v___x_276_, sizeof(void*)*1, v___x_274_);
return v___x_276_;
}
}
else
{
lean_object* v___x_279_; 
lean_dec(v_k_264_);
if (v_isShared_270_ == 0)
{
lean_ctor_set(v___x_269_, 0, v___x_272_);
v___x_279_ = v___x_269_;
goto v_reusejp_278_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v___x_272_);
lean_ctor_set_uint8(v_reuseFailAlloc_280_, sizeof(void*)*1, v_hasTrace_267_);
v___x_279_ = v_reuseFailAlloc_280_;
goto v_reusejp_278_;
}
v_reusejp_278_:
{
return v___x_279_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7_spec__11___boxed(lean_object* v_o_282_, lean_object* v_k_283_, lean_object* v_v_284_){
_start:
{
uint8_t v_v_boxed_285_; lean_object* v_res_286_; 
v_v_boxed_285_ = lean_unbox(v_v_284_);
v_res_286_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7_spec__11(v_o_282_, v_k_283_, v_v_boxed_285_);
return v_res_286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7(lean_object* v_opts_287_, lean_object* v_opt_288_, uint8_t v_val_289_){
_start:
{
lean_object* v_name_290_; lean_object* v___x_291_; 
v_name_290_ = lean_ctor_get(v_opt_288_, 0);
lean_inc(v_name_290_);
lean_dec_ref(v_opt_288_);
v___x_291_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7_spec__11(v_opts_287_, v_name_290_, v_val_289_);
return v___x_291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7___boxed(lean_object* v_opts_292_, lean_object* v_opt_293_, lean_object* v_val_294_){
_start:
{
uint8_t v_val_boxed_295_; lean_object* v_res_296_; 
v_val_boxed_295_ = lean_unbox(v_val_294_);
v_res_296_ = l_Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7(v_opts_292_, v_opt_293_, v_val_boxed_295_);
return v_res_296_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3_spec__5(lean_object* v_msgData_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_){
_start:
{
lean_object* v___x_303_; lean_object* v_env_304_; uint8_t v___x_305_; lean_object* v_env_306_; lean_object* v___x_307_; lean_object* v_toCold_308_; lean_object* v_mctx_309_; lean_object* v_lctx_310_; lean_object* v_options_311_; lean_object* v___x_312_; lean_object* v___x_313_; uint8_t v_tag_314_; 
v___x_303_ = lean_st_ref_get(v___y_301_);
v_env_304_ = lean_ctor_get(v___x_303_, 0);
lean_inc_ref(v_env_304_);
lean_dec(v___x_303_);
v___x_305_ = 0;
v_env_306_ = l_Lean_Environment_setRecordingDeps(v_env_304_, v___x_305_);
v___x_307_ = lean_st_ref_get(v___y_299_);
v_toCold_308_ = lean_ctor_get(v___y_300_, 0);
v_mctx_309_ = lean_ctor_get(v___x_307_, 0);
lean_inc_ref(v_mctx_309_);
lean_dec(v___x_307_);
v_lctx_310_ = lean_ctor_get(v___y_298_, 2);
v_options_311_ = lean_ctor_get(v_toCold_308_, 2);
lean_inc_ref(v_options_311_);
lean_inc_ref(v_lctx_310_);
v___x_312_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_312_, 0, v_env_306_);
lean_ctor_set(v___x_312_, 1, v_mctx_309_);
lean_ctor_set(v___x_312_, 2, v_lctx_310_);
lean_ctor_set(v___x_312_, 3, v_options_311_);
v___x_313_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_313_, 0, v___x_312_);
lean_ctor_set(v___x_313_, 1, v_msgData_297_);
v_tag_314_ = 0;
struct lean_results_1 _res = {v___x_313_, v_tag_314_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3_spec__5___boxed(lean_object* v_msgData_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_){
_start:
{
lean_object* v_res_321_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3_spec__5(v_msgData_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_);
v_res_321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_321_, 0, _res.v0);
}
lean_dec(v___y_319_);
lean_dec_ref(v___y_318_);
lean_dec(v___y_317_);
lean_dec_ref(v___y_316_);
return v_res_321_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3___redArg(lean_object* v_msg_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_){
_start:
{
lean_object* v_ref_328_; lean_object* v___y_329_; uint8_t v___y_330_; lean_object* v___x_331_; uint8_t v_tag_332_; 
v_ref_328_ = lean_ctor_get(v___y_325_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3_spec__5(v_msg_322_, v___y_323_, v___y_324_, v___y_325_, v___y_326_);
v___y_329_ = _res.v0;
v___y_330_ = _res.v1;
}
lean_inc(v_ref_328_);
v___x_331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_331_, 0, v_ref_328_);
lean_ctor_set(v___x_331_, 1, v___y_329_);
v_tag_332_ = 1;
struct lean_results_1 _res = {v___x_331_, v_tag_332_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3___redArg___boxed(lean_object* v_msg_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_){
_start:
{
lean_object* v_res_339_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3___redArg(v_msg_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_);
v_res_339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_339_, 0, _res.v0);
}
lean_dec(v___y_337_);
lean_dec_ref(v___y_336_);
lean_dec(v___y_335_);
lean_dec_ref(v___y_334_);
return v_res_339_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_340_; lean_object* v___x_341_; 
v___x_340_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__0);
v___x_341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_341_, 0, v___x_340_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4_spec__7___redArg(){
_start:
{
lean_object* v___x_343_; 
v___x_343_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4_spec__7___redArg___closed__0);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4_spec__7___redArg___boxed(lean_object* v___dummy_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4_spec__7___redArg();
return v_res_345_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__2___redArg(lean_object* v_x_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_){
_start:
{
if (lean_ptr_tag(v_x_346_) == 0)
{
lean_object* v_a_352_; lean_object* v___x_353_; 
v_a_352_ = lean_ctor_get(v_x_346_, 0);
lean_inc(v_a_352_);
lean_dec_ref_known(v_x_346_, 1);
v___x_353_ = l_Lean_stringToMessageData(v_a_352_);
return l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3___redArg(v___x_353_, v___y_347_, v___y_348_, v___y_349_, v___y_350_);
}
else
{
lean_object* v_a_356_; uint8_t v_tag_357_; 
v_a_356_ = lean_ctor_get(v_x_346_, 0);
lean_inc(v_a_356_);
lean_dec_ref_known(v_x_346_, 1);
v_tag_357_ = 0;
struct lean_results_1 _res = {v_a_356_, v_tag_357_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__2___redArg___boxed(lean_object* v_x_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_){
_start:
{
lean_object* v_res_364_; 
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__2___redArg(v_x_358_, v___y_359_, v___y_360_, v___y_361_, v___y_362_);
v_res_364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_364_, 0, _res.v0);
}
lean_dec(v___y_362_);
lean_dec_ref(v___y_361_);
lean_dec(v___y_360_);
lean_dec_ref(v___y_359_);
return v_res_364_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__6(lean_object* v_opts_365_, lean_object* v_opt_366_){
_start:
{
lean_object* v_name_367_; lean_object* v_defValue_368_; lean_object* v_map_369_; lean_object* v___x_370_; 
v_name_367_ = lean_ctor_get(v_opt_366_, 0);
v_defValue_368_ = lean_ctor_get(v_opt_366_, 1);
v_map_369_ = lean_ctor_get(v_opts_365_, 0);
v___x_370_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_369_, v_name_367_);
if (!lean_is_scalar(v___x_370_))
{
lean_object* v_val_372_; 
v_val_372_ = lean_ctor_get(v___x_370_, 0);
lean_inc(v_val_372_);
lean_dec_ref_known(v___x_370_, 1);
if (lean_obj_tag(v_val_372_) == 1)
{
uint8_t v_v_373_; 
v_v_373_ = lean_ctor_get_uint8(v_val_372_, 0);
lean_dec_ref_known(v_val_372_, 0);
return v_v_373_;
}
else
{
uint8_t v___x_374_; 
lean_dec(v_val_372_);
v___x_374_ = lean_unbox(v_defValue_368_);
return v___x_374_;
}
}
else
{
uint8_t v___x_371_; 
v___x_371_ = lean_unbox(v_defValue_368_);
return v___x_371_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__6___boxed(lean_object* v_opts_375_, lean_object* v_opt_376_){
_start:
{
uint8_t v_res_377_; lean_object* v_r_378_; 
v_res_377_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__6(v_opts_375_, v_opt_376_);
lean_dec_ref(v_opt_376_);
lean_dec_ref(v_opts_375_);
v_r_378_ = lean_box(v_res_377_);
return v_r_378_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_379_ = lean_box(0);
v___x_380_ = l_Lean_Elab_abortCommandExceptionId;
v___x_381_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_381_, 0, v___x_380_);
lean_ctor_set(v___x_381_, 1, v___x_379_);
return v___x_381_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7___redArg(){
_start:
{
lean_object* v___x_383_; uint8_t v_tag_384_; 
v___x_383_ = lean_obj_once(&l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7___redArg___closed__0, &l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7___redArg___closed__0);
v_tag_384_ = 1;
struct lean_results_1 _res = {v___x_383_, v_tag_384_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7___redArg___boxed(lean_object* v___y_385_){
_start:
{
lean_object* v_res_386_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7___redArg();
v_res_386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_386_, 0, _res.v0);
}
return v_res_386_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_388_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__0));
v___x_389_ = l_Lean_stringToMessageData(v___x_388_);
return v___x_389_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_391_; lean_object* v___x_392_; 
v___x_391_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__2));
v___x_392_ = l_Lean_stringToMessageData(v___x_391_);
return v___x_392_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg(lean_object* v_constName_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_){
_start:
{
lean_object* v___x_399_; lean_object* v___x_400_; uint8_t v___x_401_; 
v___x_399_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_396_);
v___x_400_ = l_Lean_meta_restrict;
v___x_401_ = l_Lean_Option_get___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__6(v___x_399_, v___x_400_);
lean_dec_ref(v___x_399_);
if (v___x_401_ == 0)
{
lean_dec(v_constName_393_);
return l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7___redArg();
}
else
{
lean_object* v___x_404_; uint8_t v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___y_410_; uint8_t v___y_411_; uint8_t v_tag_412_; 
v___x_404_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__1, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__1_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__1);
v___x_405_ = 0;
v___x_406_ = l_Lean_MessageData_ofConstName(v_constName_393_, v___x_405_);
v___x_407_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_404_);
lean_ctor_set(v___x_407_, 1, v___x_406_);
v___x_408_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__3, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__3_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___closed__3);
v___x_409_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_409_, 0, v___x_407_);
lean_ctor_set(v___x_409_, 1, v___x_408_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3___redArg(v___x_409_, v___y_394_, v___y_395_, v___y_396_, v___y_397_);
v___y_410_ = _res.v0;
v___y_411_ = _res.v1;
}
v_tag_412_ = 1;
struct lean_results_1 _res = {v___y_410_, v_tag_412_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg___boxed(lean_object* v_constName_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_){
_start:
{
lean_object* v_res_419_; 
{
struct lean_results_1 _res = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg(v_constName_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_);
v_res_419_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_419_, 0, _res.v0);
}
lean_dec(v___y_417_);
lean_dec_ref(v___y_416_);
lean_dec(v___y_415_);
lean_dec_ref(v___y_414_);
return v_res_419_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2___redArg(lean_object* v_constName_420_, uint8_t v_checkMeta_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_){
_start:
{
lean_object* v___x_427_; lean_object* v_env_428_; uint8_t v___x_429_; 
v___x_427_ = lean_st_ref_get(v___y_425_);
v_env_428_ = lean_ctor_get(v___x_427_, 0);
lean_inc_ref(v_env_428_);
lean_dec(v___x_427_);
v___x_429_ = lean_has_compile_error(v_env_428_, v_constName_420_);
lean_dec_ref(v_env_428_);
if (v___x_429_ == 0)
{
lean_object* v___x_430_; lean_object* v_env_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_430_ = lean_st_ref_get(v___y_425_);
v_env_431_ = lean_ctor_get(v___x_430_, 0);
lean_inc_ref(v_env_431_);
lean_dec(v___x_430_);
v___x_432_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_424_);
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_431_, v___x_432_, v_constName_420_, v_checkMeta_421_);
v___x_433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_433_, 0, _res.v0);
}
lean_dec(v_constName_420_);
lean_dec_ref(v___x_432_);
lean_dec_ref(v_env_431_);
return l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__2___redArg(v___x_433_, v___y_422_, v___y_423_, v___y_424_, v___y_425_);
}
else
{
lean_object* v___y_436_; uint8_t v___y_437_; 
lean_inc(v_constName_420_);
{
struct lean_results_1 _res = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg(v_constName_420_, v___y_422_, v___y_423_, v___y_424_, v___y_425_);
v___y_436_ = _res.v0;
v___y_437_ = _res.v1;
}
if (v___y_437_ == 0)
{
lean_object* v___x_438_; lean_object* v_env_439_; lean_object* v___x_440_; lean_object* v___x_441_; 
lean_dec(v___y_436_);
v___x_438_ = lean_st_ref_get(v___y_425_);
v_env_439_ = lean_ctor_get(v___x_438_, 0);
lean_inc_ref(v_env_439_);
lean_dec(v___x_438_);
v___x_440_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_424_);
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_439_, v___x_440_, v_constName_420_, v_checkMeta_421_);
v___x_441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_441_, 0, _res.v0);
}
lean_dec(v_constName_420_);
lean_dec_ref(v___x_440_);
lean_dec_ref(v_env_439_);
return l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__2___redArg(v___x_441_, v___y_422_, v___y_423_, v___y_424_, v___y_425_);
}
else
{
uint8_t v_tag_444_; 
lean_dec(v_constName_420_);
v_tag_444_ = 1;
struct lean_results_1 _res = {v___y_436_, v_tag_444_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2___redArg___boxed(lean_object* v_constName_445_, lean_object* v_checkMeta_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_){
_start:
{
uint8_t v_checkMeta_boxed_452_; lean_object* v_res_453_; 
v_checkMeta_boxed_452_ = lean_unbox(v_checkMeta_446_);
{
struct lean_results_1 _res = l_Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2___redArg(v_constName_445_, v_checkMeta_boxed_452_, v___y_447_, v___y_448_, v___y_449_, v___y_450_);
v_res_453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_453_, 0, _res.v0);
}
lean_dec(v___y_450_);
lean_dec_ref(v___y_449_);
lean_dec(v___y_448_);
lean_dec_ref(v___y_447_);
return v_res_453_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__1(void){
_start:
{
lean_object* v___x_455_; lean_object* v___x_456_; 
v___x_455_ = ((lean_object*)(l_Lean_Meta_nativeEqTrue___lam__0___closed__0));
v___x_456_ = l_Lean_stringToMessageData(v___x_455_);
return v___x_456_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__3(void){
_start:
{
lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_458_ = ((lean_object*)(l_Lean_Meta_nativeEqTrue___lam__0___closed__2));
v___x_459_ = l_Lean_stringToMessageData(v___x_458_);
return v___x_459_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__6(void){
_start:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_463_ = lean_box(0);
v___x_464_ = ((lean_object*)(l_Lean_Meta_nativeEqTrue___lam__0___closed__5));
v___x_465_ = l_Lean_mkConst(v___x_464_, v___x_463_);
return v___x_465_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__7(void){
_start:
{
lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_466_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___redArg___closed__0);
v___x_467_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_467_, 0, v___x_466_);
return v___x_467_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__8(void){
_start:
{
lean_object* v___x_468_; lean_object* v___x_469_; 
v___x_468_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__7, &l_Lean_Meta_nativeEqTrue___lam__0___closed__7_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__7);
v___x_469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_469_, 0, v___x_468_);
lean_ctor_set(v___x_469_, 1, v___x_468_);
return v___x_469_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__9(void){
_start:
{
lean_object* v___x_470_; 
v___x_470_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4_spec__7___redArg();
return v___x_470_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__10(void){
_start:
{
lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_471_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__7, &l_Lean_Meta_nativeEqTrue___lam__0___closed__7_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__7);
v___x_472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_472_, 0, v___x_471_);
lean_ctor_set(v___x_472_, 1, v___x_471_);
return v___x_472_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__11(void){
_start:
{
lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_473_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0);
v___x_474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_474_, 0, v___x_473_);
lean_ctor_set(v___x_474_, 1, v___x_473_);
return v___x_474_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__13(void){
_start:
{
lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_476_ = ((lean_object*)(l_Lean_Meta_nativeEqTrue___lam__0___closed__12));
v___x_477_ = l_Lean_stringToMessageData(v___x_476_);
return v___x_477_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_nativeEqTrue___lam__0(lean_object* v___x_478_, lean_object* v_tacticName_479_, lean_object* v___x_480_, lean_object* v___x_481_, lean_object* v_a_482_, lean_object* v___x_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_){
_start:
{
lean_object* v___y_489_; uint8_t v___y_490_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; uint8_t v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v_env_514_; lean_object* v_nextMacroScope_515_; lean_object* v_ngen_516_; lean_object* v_auxDeclNGen_517_; lean_object* v_traceState_518_; lean_object* v_recordedDeps_519_; lean_object* v_messages_520_; lean_object* v_infoState_521_; lean_object* v_snapshotTasks_522_; lean_object* v___x_524_; uint8_t v_isShared_525_; uint8_t v_isSharedCheck_819_; 
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00Lean_Meta_nativeEqTrue_spec__1___redArg(v___x_478_, v___y_487_);
v___y_489_ = _res.v0;
v___y_490_ = _res.v1;
}
v___x_506_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__6, &l_Lean_Meta_nativeEqTrue___lam__0___closed__6_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__6);
lean_inc_n(v___y_489_, 2);
v___x_507_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_507_, 0, v___y_489_);
lean_ctor_set(v___x_507_, 1, v___x_480_);
lean_ctor_set(v___x_507_, 2, v___x_506_);
v___x_508_ = lean_box(1);
v___x_509_ = 1;
v___x_510_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_510_, 0, v___y_489_);
lean_ctor_set(v___x_510_, 1, v___x_481_);
v___x_511_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_511_, 0, v___x_507_);
lean_ctor_set(v___x_511_, 1, v_a_482_);
lean_ctor_set(v___x_511_, 2, v___x_508_);
lean_ctor_set(v___x_511_, 3, v___x_510_);
lean_ctor_set_uint8(v___x_511_, sizeof(void*)*4, v___x_509_);
v___x_512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_512_, 0, v___x_511_);
v___x_513_ = lean_st_ref_take(v___y_487_);
v_env_514_ = lean_ctor_get(v___x_513_, 0);
v_nextMacroScope_515_ = lean_ctor_get(v___x_513_, 1);
v_ngen_516_ = lean_ctor_get(v___x_513_, 2);
v_auxDeclNGen_517_ = lean_ctor_get(v___x_513_, 3);
v_traceState_518_ = lean_ctor_get(v___x_513_, 4);
v_recordedDeps_519_ = lean_ctor_get(v___x_513_, 6);
v_messages_520_ = lean_ctor_get(v___x_513_, 7);
v_infoState_521_ = lean_ctor_get(v___x_513_, 8);
v_snapshotTasks_522_ = lean_ctor_get(v___x_513_, 9);
v_isSharedCheck_819_ = !lean_is_exclusive(v___x_513_);
if (v_isSharedCheck_819_ == 0)
{
lean_object* v_unused_820_; 
v_unused_820_ = lean_ctor_get(v___x_513_, 5);
lean_dec(v_unused_820_);
v___x_524_ = v___x_513_;
v_isShared_525_ = v_isSharedCheck_819_;
goto v_resetjp_523_;
}
else
{
lean_inc(v_snapshotTasks_522_);
lean_inc(v_infoState_521_);
lean_inc(v_messages_520_);
lean_inc(v_recordedDeps_519_);
lean_inc(v_traceState_518_);
lean_inc(v_auxDeclNGen_517_);
lean_inc(v_ngen_516_);
lean_inc(v_nextMacroScope_515_);
lean_inc(v_env_514_);
lean_dec(v___x_513_);
v___x_524_ = lean_box(0);
v_isShared_525_ = v_isSharedCheck_819_;
goto v_resetjp_523_;
}
v___jp_491_:
{
uint8_t v___x_492_; lean_object* v___y_493_; uint8_t v___y_494_; 
v___x_492_ = 1;
{
struct lean_results_1 _res = l_Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2___redArg(v___y_489_, v___x_492_, v___y_484_, v___y_485_, v___y_486_, v___y_487_);
v___y_493_ = _res.v0;
v___y_494_ = _res.v1;
}
if (v___y_494_ == 0)
{
lean_dec_ref(v___y_486_);
lean_dec(v_tacticName_479_);
struct lean_results_1 _res = {v___y_493_, v___y_494_};
return _res;
}
else
{
uint8_t v___x_495_; 
v___x_495_ = l_Lean_Exception_isInterrupt(v___y_493_);
if (v___x_495_ == 0)
{
uint8_t v___x_496_; 
lean_inc(v___y_493_);
v___x_496_ = l_Lean_Exception_isRuntime(v___y_493_);
if (v___x_496_ == 0)
{
lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___y_504_; uint8_t v___y_505_; 
v___x_497_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__1, &l_Lean_Meta_nativeEqTrue___lam__0___closed__1_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__1);
v___x_498_ = l_Lean_MessageData_ofName(v_tacticName_479_);
v___x_499_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_499_, 0, v___x_497_);
lean_ctor_set(v___x_499_, 1, v___x_498_);
v___x_500_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__3, &l_Lean_Meta_nativeEqTrue___lam__0___closed__3_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__3);
v___x_501_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_501_, 0, v___x_499_);
lean_ctor_set(v___x_501_, 1, v___x_500_);
v___x_502_ = l_Lean_Exception_toMessageData(v___y_493_);
lean_dec(v___y_493_);
v___x_503_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_503_, 0, v___x_501_);
lean_ctor_set(v___x_503_, 1, v___x_502_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3___redArg(v___x_503_, v___y_484_, v___y_485_, v___y_486_, v___y_487_);
v___y_504_ = _res.v0;
v___y_505_ = _res.v1;
}
lean_dec_ref(v___y_486_);
struct lean_results_1 _res = {v___y_504_, v___y_505_};
return _res;
}
else
{
lean_dec_ref(v___y_486_);
lean_dec(v_tacticName_479_);
struct lean_results_1 _res = {v___y_493_, v___y_494_};
return _res;
}
}
else
{
lean_dec_ref(v___y_486_);
lean_dec(v_tacticName_479_);
struct lean_results_1 _res = {v___y_493_, v___y_494_};
return _res;
}
}
}
v_resetjp_523_:
{
lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_530_; 
lean_inc(v___y_489_);
v___x_526_ = l_Lean_markMeta(v_env_514_, v___y_489_);
v___x_527_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__7, &l_Lean_Meta_nativeEqTrue___lam__0___closed__7_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__7);
v___x_528_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__8, &l_Lean_Meta_nativeEqTrue___lam__0___closed__8_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__8);
if (v_isShared_525_ == 0)
{
lean_ctor_set(v___x_524_, 5, v___x_528_);
lean_ctor_set(v___x_524_, 0, v___x_526_);
v___x_530_ = v___x_524_;
goto v_reusejp_529_;
}
else
{
lean_object* v_reuseFailAlloc_818_; 
v_reuseFailAlloc_818_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_818_, 0, v___x_526_);
lean_ctor_set(v_reuseFailAlloc_818_, 1, v_nextMacroScope_515_);
lean_ctor_set(v_reuseFailAlloc_818_, 2, v_ngen_516_);
lean_ctor_set(v_reuseFailAlloc_818_, 3, v_auxDeclNGen_517_);
lean_ctor_set(v_reuseFailAlloc_818_, 4, v_traceState_518_);
lean_ctor_set(v_reuseFailAlloc_818_, 5, v___x_528_);
lean_ctor_set(v_reuseFailAlloc_818_, 6, v_recordedDeps_519_);
lean_ctor_set(v_reuseFailAlloc_818_, 7, v_messages_520_);
lean_ctor_set(v_reuseFailAlloc_818_, 8, v_infoState_521_);
lean_ctor_set(v_reuseFailAlloc_818_, 9, v_snapshotTasks_522_);
v___x_530_ = v_reuseFailAlloc_818_;
goto v_reusejp_529_;
}
v_reusejp_529_:
{
lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v_mctx_533_; lean_object* v_zetaDeltaFVarIds_534_; lean_object* v_postponed_535_; lean_object* v_diag_536_; lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_816_; 
v___x_531_ = lean_st_ref_put(v___y_487_, v___x_530_);
v___x_532_ = lean_st_ref_take(v___y_485_);
v_mctx_533_ = lean_ctor_get(v___x_532_, 0);
v_zetaDeltaFVarIds_534_ = lean_ctor_get(v___x_532_, 2);
v_postponed_535_ = lean_ctor_get(v___x_532_, 3);
v_diag_536_ = lean_ctor_get(v___x_532_, 4);
v_isSharedCheck_816_ = !lean_is_exclusive(v___x_532_);
if (v_isSharedCheck_816_ == 0)
{
lean_object* v_unused_817_; 
v_unused_817_ = lean_ctor_get(v___x_532_, 1);
lean_dec(v_unused_817_);
v___x_538_ = v___x_532_;
v_isShared_539_ = v_isSharedCheck_816_;
goto v_resetjp_537_;
}
else
{
lean_inc(v_diag_536_);
lean_inc(v_postponed_535_);
lean_inc(v_zetaDeltaFVarIds_534_);
lean_inc(v_mctx_533_);
lean_dec(v___x_532_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_816_;
goto v_resetjp_537_;
}
v_resetjp_537_:
{
lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_547_; 
v___x_540_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__9, &l_Lean_Meta_nativeEqTrue___lam__0___closed__9_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__9);
v___x_541_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__10, &l_Lean_Meta_nativeEqTrue___lam__0___closed__10_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__10);
v___x_542_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_542_, 0, v___x_527_);
lean_ctor_set(v___x_542_, 1, v___x_527_);
lean_ctor_set(v___x_542_, 2, v___x_483_);
v___x_543_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0);
v___x_544_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__11, &l_Lean_Meta_nativeEqTrue___lam__0___closed__11_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__11);
v___x_545_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_545_, 0, v___x_540_);
lean_ctor_set(v___x_545_, 1, v___x_527_);
lean_ctor_set(v___x_545_, 2, v___x_541_);
lean_ctor_set(v___x_545_, 3, v___x_527_);
lean_ctor_set(v___x_545_, 4, v___x_527_);
lean_ctor_set(v___x_545_, 5, v___x_527_);
lean_ctor_set(v___x_545_, 6, v___x_542_);
lean_ctor_set(v___x_545_, 7, v___x_544_);
lean_ctor_set(v___x_545_, 8, v___x_543_);
if (v_isShared_539_ == 0)
{
lean_ctor_set(v___x_538_, 1, v___x_545_);
v___x_547_ = v___x_538_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v_mctx_533_);
lean_ctor_set(v_reuseFailAlloc_815_, 1, v___x_545_);
lean_ctor_set(v_reuseFailAlloc_815_, 2, v_zetaDeltaFVarIds_534_);
lean_ctor_set(v_reuseFailAlloc_815_, 3, v_postponed_535_);
lean_ctor_set(v_reuseFailAlloc_815_, 4, v_diag_536_);
v___x_547_ = v_reuseFailAlloc_815_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
lean_object* v___x_548_; lean_object* v_toCold_549_; lean_object* v_currRecDepth_550_; lean_object* v_ref_551_; uint8_t v_suppressElabErrors_552_; uint8_t v_checkDeprecated_553_; uint8_t v_isRecordingDeps_554_; lean_object* v_fileName_555_; lean_object* v_fileMap_556_; lean_object* v_options_557_; lean_object* v_currNamespace_558_; lean_object* v_openDecls_559_; lean_object* v_initHeartbeats_560_; lean_object* v_maxHeartbeats_561_; lean_object* v_quotContext_562_; lean_object* v_currMacroScope_563_; lean_object* v_cancelTk_x3f_564_; lean_object* v_inheritedTraceOptions_565_; lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_813_; 
v___x_548_ = lean_st_ref_put(v___y_485_, v___x_547_);
v_toCold_549_ = lean_ctor_get(v___y_486_, 0);
lean_inc_ref(v_toCold_549_);
v_currRecDepth_550_ = lean_ctor_get(v___y_486_, 1);
v_ref_551_ = lean_ctor_get(v___y_486_, 2);
v_suppressElabErrors_552_ = lean_ctor_get_uint8(v___y_486_, sizeof(void*)*3 + 2);
v_checkDeprecated_553_ = lean_ctor_get_uint8(v___y_486_, sizeof(void*)*3 + 3);
v_isRecordingDeps_554_ = lean_ctor_get_uint8(v___y_486_, sizeof(void*)*3 + 4);
v_fileName_555_ = lean_ctor_get(v_toCold_549_, 0);
v_fileMap_556_ = lean_ctor_get(v_toCold_549_, 1);
v_options_557_ = lean_ctor_get(v_toCold_549_, 2);
v_currNamespace_558_ = lean_ctor_get(v_toCold_549_, 4);
v_openDecls_559_ = lean_ctor_get(v_toCold_549_, 5);
v_initHeartbeats_560_ = lean_ctor_get(v_toCold_549_, 6);
v_maxHeartbeats_561_ = lean_ctor_get(v_toCold_549_, 7);
v_quotContext_562_ = lean_ctor_get(v_toCold_549_, 8);
v_currMacroScope_563_ = lean_ctor_get(v_toCold_549_, 9);
v_cancelTk_x3f_564_ = lean_ctor_get(v_toCold_549_, 10);
v_inheritedTraceOptions_565_ = lean_ctor_get(v_toCold_549_, 11);
v_isSharedCheck_813_ = !lean_is_exclusive(v_toCold_549_);
if (v_isSharedCheck_813_ == 0)
{
lean_object* v_unused_814_; 
v_unused_814_ = lean_ctor_get(v_toCold_549_, 3);
lean_dec(v_unused_814_);
v___x_567_ = v_toCold_549_;
v_isShared_568_ = v_isSharedCheck_813_;
goto v_resetjp_566_;
}
else
{
lean_inc(v_inheritedTraceOptions_565_);
lean_inc(v_cancelTk_x3f_564_);
lean_inc(v_currMacroScope_563_);
lean_inc(v_quotContext_562_);
lean_inc(v_maxHeartbeats_561_);
lean_inc(v_initHeartbeats_560_);
lean_inc(v_openDecls_559_);
lean_inc(v_currNamespace_558_);
lean_inc(v_options_557_);
lean_inc(v_fileMap_556_);
lean_inc(v_fileName_555_);
lean_dec(v_toCold_549_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_813_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
uint8_t v___x_569_; uint8_t v___x_570_; lean_object* v___y_572_; lean_object* v___y_573_; uint16_t v___y_574_; lean_object* v___y_575_; lean_object* v___y_576_; lean_object* v___y_627_; uint8_t v___y_628_; lean_object* v___y_629_; lean_object* v___y_630_; lean_object* v___y_631_; uint16_t v___y_632_; lean_object* v___y_654_; lean_object* v___y_655_; lean_object* v___y_656_; lean_object* v___y_657_; lean_object* v___y_667_; lean_object* v___y_668_; uint16_t v___y_669_; lean_object* v___y_670_; lean_object* v___y_671_; uint8_t v___y_709_; lean_object* v___y_710_; lean_object* v___y_711_; lean_object* v___y_712_; lean_object* v___y_713_; uint16_t v___y_714_; lean_object* v___y_736_; lean_object* v___y_737_; lean_object* v___y_738_; lean_object* v___y_739_; uint16_t v___y_749_; lean_object* v___y_750_; lean_object* v_fileName_751_; lean_object* v_fileMap_752_; lean_object* v_currNamespace_753_; lean_object* v_openDecls_754_; lean_object* v_initHeartbeats_755_; lean_object* v_maxHeartbeats_756_; lean_object* v_quotContext_757_; lean_object* v_currMacroScope_758_; lean_object* v_cancelTk_x3f_759_; lean_object* v_inheritedTraceOptions_760_; lean_object* v_currRecDepth_761_; lean_object* v_ref_762_; uint8_t v_suppressElabErrors_763_; uint8_t v_checkDeprecated_764_; uint8_t v_isRecordingDeps_765_; lean_object* v___y_766_; uint16_t v___y_777_; uint8_t v___y_778_; lean_object* v___y_779_; lean_object* v___y_801_; 
v___x_569_ = 1;
v___x_570_ = 0;
if (v_isRecordingDeps_554_ == 0)
{
lean_object* v___x_810_; lean_object* v___x_811_; 
v___x_810_ = l_Lean_Elab_async;
v___x_811_ = l_Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7(v_options_557_, v___x_810_, v_isRecordingDeps_554_);
v___y_801_ = v___x_811_;
goto v___jp_800_;
}
else
{
lean_object* v___x_812_; 
v___x_812_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_557_);
v___y_801_ = v___x_812_;
goto v___jp_800_;
}
v___jp_571_:
{
lean_object* v_toCold_577_; lean_object* v_currRecDepth_578_; lean_object* v_ref_579_; uint8_t v_suppressElabErrors_580_; uint8_t v_checkDeprecated_581_; uint8_t v_isRecordingDeps_582_; lean_object* v___x_584_; uint8_t v_isShared_585_; uint8_t v_isSharedCheck_625_; 
v_toCold_577_ = lean_ctor_get(v___y_575_, 0);
v_currRecDepth_578_ = lean_ctor_get(v___y_575_, 1);
v_ref_579_ = lean_ctor_get(v___y_575_, 2);
v_suppressElabErrors_580_ = lean_ctor_get_uint8(v___y_575_, sizeof(void*)*3 + 2);
v_checkDeprecated_581_ = lean_ctor_get_uint8(v___y_575_, sizeof(void*)*3 + 3);
v_isRecordingDeps_582_ = lean_ctor_get_uint8(v___y_575_, sizeof(void*)*3 + 4);
v_isSharedCheck_625_ = !lean_is_exclusive(v___y_575_);
if (v_isSharedCheck_625_ == 0)
{
v___x_584_ = v___y_575_;
v_isShared_585_ = v_isSharedCheck_625_;
goto v_resetjp_583_;
}
else
{
lean_inc(v_ref_579_);
lean_inc(v_currRecDepth_578_);
lean_inc(v_toCold_577_);
lean_dec(v___y_575_);
v___x_584_ = lean_box(0);
v_isShared_585_ = v_isSharedCheck_625_;
goto v_resetjp_583_;
}
v_resetjp_583_:
{
lean_object* v_fileName_586_; lean_object* v_fileMap_587_; lean_object* v_currNamespace_588_; lean_object* v_openDecls_589_; lean_object* v_initHeartbeats_590_; lean_object* v_maxHeartbeats_591_; lean_object* v_quotContext_592_; lean_object* v_currMacroScope_593_; lean_object* v_cancelTk_x3f_594_; lean_object* v_inheritedTraceOptions_595_; lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_622_; 
v_fileName_586_ = lean_ctor_get(v_toCold_577_, 0);
v_fileMap_587_ = lean_ctor_get(v_toCold_577_, 1);
v_currNamespace_588_ = lean_ctor_get(v_toCold_577_, 4);
v_openDecls_589_ = lean_ctor_get(v_toCold_577_, 5);
v_initHeartbeats_590_ = lean_ctor_get(v_toCold_577_, 6);
v_maxHeartbeats_591_ = lean_ctor_get(v_toCold_577_, 7);
v_quotContext_592_ = lean_ctor_get(v_toCold_577_, 8);
v_currMacroScope_593_ = lean_ctor_get(v_toCold_577_, 9);
v_cancelTk_x3f_594_ = lean_ctor_get(v_toCold_577_, 10);
v_inheritedTraceOptions_595_ = lean_ctor_get(v_toCold_577_, 11);
v_isSharedCheck_622_ = !lean_is_exclusive(v_toCold_577_);
if (v_isSharedCheck_622_ == 0)
{
lean_object* v_unused_623_; lean_object* v_unused_624_; 
v_unused_623_ = lean_ctor_get(v_toCold_577_, 3);
lean_dec(v_unused_623_);
v_unused_624_ = lean_ctor_get(v_toCold_577_, 2);
lean_dec(v_unused_624_);
v___x_597_ = v_toCold_577_;
v_isShared_598_ = v_isSharedCheck_622_;
goto v_resetjp_596_;
}
else
{
lean_inc(v_inheritedTraceOptions_595_);
lean_inc(v_cancelTk_x3f_594_);
lean_inc(v_currMacroScope_593_);
lean_inc(v_quotContext_592_);
lean_inc(v_maxHeartbeats_591_);
lean_inc(v_initHeartbeats_590_);
lean_inc(v_openDecls_589_);
lean_inc(v_currNamespace_588_);
lean_inc(v_fileMap_587_);
lean_inc(v_fileName_586_);
lean_dec(v_toCold_577_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_622_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
lean_object* v___x_599_; lean_object* v___x_601_; 
v___x_599_ = l_Lean_Option_get___at___00Lean_Meta_nativeEqTrue_spec__6(v___y_573_, v___y_572_);
if (v_isShared_598_ == 0)
{
lean_ctor_set(v___x_597_, 3, v___x_599_);
lean_ctor_set(v___x_597_, 2, v___y_573_);
v___x_601_ = v___x_597_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v_fileName_586_);
lean_ctor_set(v_reuseFailAlloc_621_, 1, v_fileMap_587_);
lean_ctor_set(v_reuseFailAlloc_621_, 2, v___y_573_);
lean_ctor_set(v_reuseFailAlloc_621_, 3, v___x_599_);
lean_ctor_set(v_reuseFailAlloc_621_, 4, v_currNamespace_588_);
lean_ctor_set(v_reuseFailAlloc_621_, 5, v_openDecls_589_);
lean_ctor_set(v_reuseFailAlloc_621_, 6, v_initHeartbeats_590_);
lean_ctor_set(v_reuseFailAlloc_621_, 7, v_maxHeartbeats_591_);
lean_ctor_set(v_reuseFailAlloc_621_, 8, v_quotContext_592_);
lean_ctor_set(v_reuseFailAlloc_621_, 9, v_currMacroScope_593_);
lean_ctor_set(v_reuseFailAlloc_621_, 10, v_cancelTk_x3f_594_);
lean_ctor_set(v_reuseFailAlloc_621_, 11, v_inheritedTraceOptions_595_);
v___x_601_ = v_reuseFailAlloc_621_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
lean_object* v___x_603_; 
if (v_isShared_585_ == 0)
{
lean_ctor_set(v___x_584_, 0, v___x_601_);
v___x_603_ = v___x_584_;
goto v_reusejp_602_;
}
else
{
lean_object* v_reuseFailAlloc_620_; 
v_reuseFailAlloc_620_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_620_, 0, v___x_601_);
lean_ctor_set(v_reuseFailAlloc_620_, 1, v_currRecDepth_578_);
lean_ctor_set(v_reuseFailAlloc_620_, 2, v_ref_579_);
lean_ctor_set_uint8(v_reuseFailAlloc_620_, sizeof(void*)*3 + 2, v_suppressElabErrors_580_);
lean_ctor_set_uint8(v_reuseFailAlloc_620_, sizeof(void*)*3 + 3, v_checkDeprecated_581_);
lean_ctor_set_uint8(v_reuseFailAlloc_620_, sizeof(void*)*3 + 4, v_isRecordingDeps_582_);
v___x_603_ = v_reuseFailAlloc_620_;
goto v_reusejp_602_;
}
v_reusejp_602_:
{
lean_object* v___y_604_; uint8_t v___y_605_; 
lean_ctor_set_uint16(v___x_603_, sizeof(void*)*3, v___y_574_);
{
struct lean_results_1 _res = l_Lean_addAndCompile(v___x_512_, v___x_569_, v___x_570_, v___x_603_, v___y_576_);
v___y_604_ = _res.v0;
v___y_605_ = _res.v1;
}
lean_dec_ref(v___x_603_);
if (v___y_605_ == 0)
{
lean_dec(v___y_604_);
goto v___jp_491_;
}
else
{
uint8_t v___x_606_; 
lean_dec(v___y_489_);
v___x_606_ = l_Lean_Exception_isInterrupt(v___y_604_);
if (v___x_606_ == 0)
{
uint8_t v___x_607_; 
lean_inc(v___y_604_);
v___x_607_ = l_Lean_Exception_isRuntime(v___y_604_);
if (v___x_607_ == 0)
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___y_615_; uint8_t v___y_616_; uint8_t v_tag_617_; 
v___x_608_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__1, &l_Lean_Meta_nativeEqTrue___lam__0___closed__1_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__1);
v___x_609_ = l_Lean_MessageData_ofName(v_tacticName_479_);
v___x_610_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_610_, 0, v___x_608_);
lean_ctor_set(v___x_610_, 1, v___x_609_);
v___x_611_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__13, &l_Lean_Meta_nativeEqTrue___lam__0___closed__13_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__13);
v___x_612_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_612_, 0, v___x_610_);
lean_ctor_set(v___x_612_, 1, v___x_611_);
v___x_613_ = l_Lean_Exception_toMessageData(v___y_604_);
lean_dec(v___y_604_);
v___x_614_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_614_, 0, v___x_612_);
lean_ctor_set(v___x_614_, 1, v___x_613_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3___redArg(v___x_614_, v___y_484_, v___y_485_, v___y_486_, v___y_487_);
v___y_615_ = _res.v0;
v___y_616_ = _res.v1;
}
lean_dec_ref(v___y_486_);
v_tag_617_ = 1;
struct lean_results_1 _res = {v___y_615_, v_tag_617_};
return _res;
}
else
{
uint8_t v_tag_618_; 
lean_dec_ref(v___y_486_);
lean_dec(v_tacticName_479_);
v_tag_618_ = 1;
struct lean_results_1 _res = {v___y_604_, v_tag_618_};
return _res;
}
}
else
{
uint8_t v_tag_619_; 
lean_dec_ref(v___y_486_);
lean_dec(v_tacticName_479_);
v_tag_619_ = 1;
struct lean_results_1 _res = {v___y_604_, v_tag_619_};
return _res;
}
}
}
}
}
}
}
v___jp_626_:
{
lean_object* v___x_633_; lean_object* v_env_634_; lean_object* v_nextMacroScope_635_; lean_object* v_ngen_636_; lean_object* v_auxDeclNGen_637_; lean_object* v_traceState_638_; lean_object* v_recordedDeps_639_; lean_object* v_messages_640_; lean_object* v_infoState_641_; lean_object* v_snapshotTasks_642_; lean_object* v___x_644_; uint8_t v_isShared_645_; uint8_t v_isSharedCheck_651_; 
v___x_633_ = lean_st_ref_take(v___y_631_);
v_env_634_ = lean_ctor_get(v___x_633_, 0);
v_nextMacroScope_635_ = lean_ctor_get(v___x_633_, 1);
v_ngen_636_ = lean_ctor_get(v___x_633_, 2);
v_auxDeclNGen_637_ = lean_ctor_get(v___x_633_, 3);
v_traceState_638_ = lean_ctor_get(v___x_633_, 4);
v_recordedDeps_639_ = lean_ctor_get(v___x_633_, 6);
v_messages_640_ = lean_ctor_get(v___x_633_, 7);
v_infoState_641_ = lean_ctor_get(v___x_633_, 8);
v_snapshotTasks_642_ = lean_ctor_get(v___x_633_, 9);
v_isSharedCheck_651_ = !lean_is_exclusive(v___x_633_);
if (v_isSharedCheck_651_ == 0)
{
lean_object* v_unused_652_; 
v_unused_652_ = lean_ctor_get(v___x_633_, 5);
lean_dec(v_unused_652_);
v___x_644_ = v___x_633_;
v_isShared_645_ = v_isSharedCheck_651_;
goto v_resetjp_643_;
}
else
{
lean_inc(v_snapshotTasks_642_);
lean_inc(v_infoState_641_);
lean_inc(v_messages_640_);
lean_inc(v_recordedDeps_639_);
lean_inc(v_traceState_638_);
lean_inc(v_auxDeclNGen_637_);
lean_inc(v_ngen_636_);
lean_inc(v_nextMacroScope_635_);
lean_inc(v_env_634_);
lean_dec(v___x_633_);
v___x_644_ = lean_box(0);
v_isShared_645_ = v_isSharedCheck_651_;
goto v_resetjp_643_;
}
v_resetjp_643_:
{
lean_object* v___x_646_; lean_object* v___x_648_; 
v___x_646_ = l_Lean_Kernel_enableDiag(v_env_634_, v___y_628_);
if (v_isShared_645_ == 0)
{
lean_ctor_set(v___x_644_, 5, v___x_528_);
lean_ctor_set(v___x_644_, 0, v___x_646_);
v___x_648_ = v___x_644_;
goto v_reusejp_647_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v___x_646_);
lean_ctor_set(v_reuseFailAlloc_650_, 1, v_nextMacroScope_635_);
lean_ctor_set(v_reuseFailAlloc_650_, 2, v_ngen_636_);
lean_ctor_set(v_reuseFailAlloc_650_, 3, v_auxDeclNGen_637_);
lean_ctor_set(v_reuseFailAlloc_650_, 4, v_traceState_638_);
lean_ctor_set(v_reuseFailAlloc_650_, 5, v___x_528_);
lean_ctor_set(v_reuseFailAlloc_650_, 6, v_recordedDeps_639_);
lean_ctor_set(v_reuseFailAlloc_650_, 7, v_messages_640_);
lean_ctor_set(v_reuseFailAlloc_650_, 8, v_infoState_641_);
lean_ctor_set(v_reuseFailAlloc_650_, 9, v_snapshotTasks_642_);
v___x_648_ = v_reuseFailAlloc_650_;
goto v_reusejp_647_;
}
v_reusejp_647_:
{
lean_object* v___x_649_; 
v___x_649_ = lean_st_ref_put(v___y_631_, v___x_648_);
v___y_572_ = v___y_627_;
v___y_573_ = v___y_629_;
v___y_574_ = v___y_632_;
v___y_575_ = v___y_630_;
v___y_576_ = v___y_631_;
goto v___jp_571_;
}
}
}
v___jp_653_:
{
uint16_t v___x_658_; lean_object* v___x_659_; lean_object* v_env_660_; uint8_t v___x_661_; uint16_t v___x_662_; uint16_t v___x_663_; uint16_t v___x_664_; uint8_t v___x_665_; 
v___x_658_ = l_Lean_OptionFlags_ofOptions(v___y_657_);
v___x_659_ = lean_st_ref_get(v___y_656_);
v_env_660_ = lean_ctor_get(v___x_659_, 0);
lean_inc_ref(v_env_660_);
lean_dec(v___x_659_);
v___x_661_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_660_);
lean_dec_ref(v_env_660_);
v___x_662_ = 512;
v___x_663_ = lean_uint16_land(v___x_658_, v___x_662_);
v___x_664_ = 0;
v___x_665_ = lean_uint16_dec_eq(v___x_663_, v___x_664_);
if (v___x_665_ == 0)
{
if (v___x_661_ == 0)
{
v___y_627_ = v___y_654_;
v___y_628_ = v___x_569_;
v___y_629_ = v___y_657_;
v___y_630_ = v___y_655_;
v___y_631_ = v___y_656_;
v___y_632_ = v___x_658_;
goto v___jp_626_;
}
else
{
v___y_572_ = v___y_654_;
v___y_573_ = v___y_657_;
v___y_574_ = v___x_658_;
v___y_575_ = v___y_655_;
v___y_576_ = v___y_656_;
goto v___jp_571_;
}
}
else
{
if (v___x_661_ == 0)
{
v___y_572_ = v___y_654_;
v___y_573_ = v___y_657_;
v___y_574_ = v___x_658_;
v___y_575_ = v___y_655_;
v___y_576_ = v___y_656_;
goto v___jp_571_;
}
else
{
v___y_627_ = v___y_654_;
v___y_628_ = v___x_570_;
v___y_629_ = v___y_657_;
v___y_630_ = v___y_655_;
v___y_631_ = v___y_656_;
v___y_632_ = v___x_658_;
goto v___jp_626_;
}
}
}
v___jp_666_:
{
lean_object* v_toCold_672_; lean_object* v_currRecDepth_673_; lean_object* v_ref_674_; uint8_t v_suppressElabErrors_675_; uint8_t v_checkDeprecated_676_; uint8_t v_isRecordingDeps_677_; lean_object* v___x_679_; uint8_t v_isShared_680_; uint8_t v_isSharedCheck_707_; 
v_toCold_672_ = lean_ctor_get(v___y_670_, 0);
v_currRecDepth_673_ = lean_ctor_get(v___y_670_, 1);
v_ref_674_ = lean_ctor_get(v___y_670_, 2);
v_suppressElabErrors_675_ = lean_ctor_get_uint8(v___y_670_, sizeof(void*)*3 + 2);
v_checkDeprecated_676_ = lean_ctor_get_uint8(v___y_670_, sizeof(void*)*3 + 3);
v_isRecordingDeps_677_ = lean_ctor_get_uint8(v___y_670_, sizeof(void*)*3 + 4);
v_isSharedCheck_707_ = !lean_is_exclusive(v___y_670_);
if (v_isSharedCheck_707_ == 0)
{
v___x_679_ = v___y_670_;
v_isShared_680_ = v_isSharedCheck_707_;
goto v_resetjp_678_;
}
else
{
lean_inc(v_ref_674_);
lean_inc(v_currRecDepth_673_);
lean_inc(v_toCold_672_);
lean_dec(v___y_670_);
v___x_679_ = lean_box(0);
v_isShared_680_ = v_isSharedCheck_707_;
goto v_resetjp_678_;
}
v_resetjp_678_:
{
lean_object* v_fileName_681_; lean_object* v_fileMap_682_; lean_object* v_currNamespace_683_; lean_object* v_openDecls_684_; lean_object* v_initHeartbeats_685_; lean_object* v_maxHeartbeats_686_; lean_object* v_quotContext_687_; lean_object* v_currMacroScope_688_; lean_object* v_cancelTk_x3f_689_; lean_object* v_inheritedTraceOptions_690_; lean_object* v___x_692_; uint8_t v_isShared_693_; uint8_t v_isSharedCheck_704_; 
v_fileName_681_ = lean_ctor_get(v_toCold_672_, 0);
v_fileMap_682_ = lean_ctor_get(v_toCold_672_, 1);
v_currNamespace_683_ = lean_ctor_get(v_toCold_672_, 4);
v_openDecls_684_ = lean_ctor_get(v_toCold_672_, 5);
v_initHeartbeats_685_ = lean_ctor_get(v_toCold_672_, 6);
v_maxHeartbeats_686_ = lean_ctor_get(v_toCold_672_, 7);
v_quotContext_687_ = lean_ctor_get(v_toCold_672_, 8);
v_currMacroScope_688_ = lean_ctor_get(v_toCold_672_, 9);
v_cancelTk_x3f_689_ = lean_ctor_get(v_toCold_672_, 10);
v_inheritedTraceOptions_690_ = lean_ctor_get(v_toCold_672_, 11);
v_isSharedCheck_704_ = !lean_is_exclusive(v_toCold_672_);
if (v_isSharedCheck_704_ == 0)
{
lean_object* v_unused_705_; lean_object* v_unused_706_; 
v_unused_705_ = lean_ctor_get(v_toCold_672_, 3);
lean_dec(v_unused_705_);
v_unused_706_ = lean_ctor_get(v_toCold_672_, 2);
lean_dec(v_unused_706_);
v___x_692_ = v_toCold_672_;
v_isShared_693_ = v_isSharedCheck_704_;
goto v_resetjp_691_;
}
else
{
lean_inc(v_inheritedTraceOptions_690_);
lean_inc(v_cancelTk_x3f_689_);
lean_inc(v_currMacroScope_688_);
lean_inc(v_quotContext_687_);
lean_inc(v_maxHeartbeats_686_);
lean_inc(v_initHeartbeats_685_);
lean_inc(v_openDecls_684_);
lean_inc(v_currNamespace_683_);
lean_inc(v_fileMap_682_);
lean_inc(v_fileName_681_);
lean_dec(v_toCold_672_);
v___x_692_ = lean_box(0);
v_isShared_693_ = v_isSharedCheck_704_;
goto v_resetjp_691_;
}
v_resetjp_691_:
{
lean_object* v___x_694_; lean_object* v___x_696_; 
v___x_694_ = l_Lean_Option_get___at___00Lean_Meta_nativeEqTrue_spec__6(v___y_668_, v___y_667_);
lean_inc_ref(v___y_668_);
if (v_isShared_693_ == 0)
{
lean_ctor_set(v___x_692_, 3, v___x_694_);
lean_ctor_set(v___x_692_, 2, v___y_668_);
v___x_696_ = v___x_692_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v_fileName_681_);
lean_ctor_set(v_reuseFailAlloc_703_, 1, v_fileMap_682_);
lean_ctor_set(v_reuseFailAlloc_703_, 2, v___y_668_);
lean_ctor_set(v_reuseFailAlloc_703_, 3, v___x_694_);
lean_ctor_set(v_reuseFailAlloc_703_, 4, v_currNamespace_683_);
lean_ctor_set(v_reuseFailAlloc_703_, 5, v_openDecls_684_);
lean_ctor_set(v_reuseFailAlloc_703_, 6, v_initHeartbeats_685_);
lean_ctor_set(v_reuseFailAlloc_703_, 7, v_maxHeartbeats_686_);
lean_ctor_set(v_reuseFailAlloc_703_, 8, v_quotContext_687_);
lean_ctor_set(v_reuseFailAlloc_703_, 9, v_currMacroScope_688_);
lean_ctor_set(v_reuseFailAlloc_703_, 10, v_cancelTk_x3f_689_);
lean_ctor_set(v_reuseFailAlloc_703_, 11, v_inheritedTraceOptions_690_);
v___x_696_ = v_reuseFailAlloc_703_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
lean_object* v___x_698_; 
if (v_isShared_680_ == 0)
{
lean_ctor_set(v___x_679_, 0, v___x_696_);
v___x_698_ = v___x_679_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_702_; 
v_reuseFailAlloc_702_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_702_, 0, v___x_696_);
lean_ctor_set(v_reuseFailAlloc_702_, 1, v_currRecDepth_673_);
lean_ctor_set(v_reuseFailAlloc_702_, 2, v_ref_674_);
lean_ctor_set_uint8(v_reuseFailAlloc_702_, sizeof(void*)*3 + 2, v_suppressElabErrors_675_);
lean_ctor_set_uint8(v_reuseFailAlloc_702_, sizeof(void*)*3 + 3, v_checkDeprecated_676_);
lean_ctor_set_uint8(v_reuseFailAlloc_702_, sizeof(void*)*3 + 4, v_isRecordingDeps_677_);
v___x_698_ = v_reuseFailAlloc_702_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
lean_ctor_set_uint16(v___x_698_, sizeof(void*)*3, v___y_669_);
if (v_isRecordingDeps_677_ == 0)
{
lean_object* v___x_699_; lean_object* v___x_700_; 
v___x_699_ = l_Lean_Compiler_compiler_relaxedMetaCheck;
v___x_700_ = l_Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7(v___y_668_, v___x_699_, v___x_569_);
v___y_654_ = v___y_667_;
v___y_655_ = v___x_698_;
v___y_656_ = v___y_671_;
v___y_657_ = v___x_700_;
goto v___jp_653_;
}
else
{
lean_object* v___x_701_; 
v___x_701_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v___y_668_);
v___y_654_ = v___y_667_;
v___y_655_ = v___x_698_;
v___y_656_ = v___y_671_;
v___y_657_ = v___x_701_;
goto v___jp_653_;
}
}
}
}
}
}
v___jp_708_:
{
lean_object* v___x_715_; lean_object* v_env_716_; lean_object* v_nextMacroScope_717_; lean_object* v_ngen_718_; lean_object* v_auxDeclNGen_719_; lean_object* v_traceState_720_; lean_object* v_recordedDeps_721_; lean_object* v_messages_722_; lean_object* v_infoState_723_; lean_object* v_snapshotTasks_724_; lean_object* v___x_726_; uint8_t v_isShared_727_; uint8_t v_isSharedCheck_733_; 
v___x_715_ = lean_st_ref_take(v___y_711_);
v_env_716_ = lean_ctor_get(v___x_715_, 0);
v_nextMacroScope_717_ = lean_ctor_get(v___x_715_, 1);
v_ngen_718_ = lean_ctor_get(v___x_715_, 2);
v_auxDeclNGen_719_ = lean_ctor_get(v___x_715_, 3);
v_traceState_720_ = lean_ctor_get(v___x_715_, 4);
v_recordedDeps_721_ = lean_ctor_get(v___x_715_, 6);
v_messages_722_ = lean_ctor_get(v___x_715_, 7);
v_infoState_723_ = lean_ctor_get(v___x_715_, 8);
v_snapshotTasks_724_ = lean_ctor_get(v___x_715_, 9);
v_isSharedCheck_733_ = !lean_is_exclusive(v___x_715_);
if (v_isSharedCheck_733_ == 0)
{
lean_object* v_unused_734_; 
v_unused_734_ = lean_ctor_get(v___x_715_, 5);
lean_dec(v_unused_734_);
v___x_726_ = v___x_715_;
v_isShared_727_ = v_isSharedCheck_733_;
goto v_resetjp_725_;
}
else
{
lean_inc(v_snapshotTasks_724_);
lean_inc(v_infoState_723_);
lean_inc(v_messages_722_);
lean_inc(v_recordedDeps_721_);
lean_inc(v_traceState_720_);
lean_inc(v_auxDeclNGen_719_);
lean_inc(v_ngen_718_);
lean_inc(v_nextMacroScope_717_);
lean_inc(v_env_716_);
lean_dec(v___x_715_);
v___x_726_ = lean_box(0);
v_isShared_727_ = v_isSharedCheck_733_;
goto v_resetjp_725_;
}
v_resetjp_725_:
{
lean_object* v___x_728_; lean_object* v___x_730_; 
v___x_728_ = l_Lean_Kernel_enableDiag(v_env_716_, v___y_709_);
if (v_isShared_727_ == 0)
{
lean_ctor_set(v___x_726_, 5, v___x_528_);
lean_ctor_set(v___x_726_, 0, v___x_728_);
v___x_730_ = v___x_726_;
goto v_reusejp_729_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v___x_728_);
lean_ctor_set(v_reuseFailAlloc_732_, 1, v_nextMacroScope_717_);
lean_ctor_set(v_reuseFailAlloc_732_, 2, v_ngen_718_);
lean_ctor_set(v_reuseFailAlloc_732_, 3, v_auxDeclNGen_719_);
lean_ctor_set(v_reuseFailAlloc_732_, 4, v_traceState_720_);
lean_ctor_set(v_reuseFailAlloc_732_, 5, v___x_528_);
lean_ctor_set(v_reuseFailAlloc_732_, 6, v_recordedDeps_721_);
lean_ctor_set(v_reuseFailAlloc_732_, 7, v_messages_722_);
lean_ctor_set(v_reuseFailAlloc_732_, 8, v_infoState_723_);
lean_ctor_set(v_reuseFailAlloc_732_, 9, v_snapshotTasks_724_);
v___x_730_ = v_reuseFailAlloc_732_;
goto v_reusejp_729_;
}
v_reusejp_729_:
{
lean_object* v___x_731_; 
v___x_731_ = lean_st_ref_put(v___y_711_, v___x_730_);
v___y_667_ = v___y_710_;
v___y_668_ = v___y_712_;
v___y_669_ = v___y_714_;
v___y_670_ = v___y_713_;
v___y_671_ = v___y_711_;
goto v___jp_666_;
}
}
}
v___jp_735_:
{
uint16_t v___x_740_; lean_object* v___x_741_; lean_object* v_env_742_; uint8_t v___x_743_; uint16_t v___x_744_; uint16_t v___x_745_; uint16_t v___x_746_; uint8_t v___x_747_; 
v___x_740_ = l_Lean_OptionFlags_ofOptions(v___y_739_);
v___x_741_ = lean_st_ref_get(v___y_737_);
v_env_742_ = lean_ctor_get(v___x_741_, 0);
lean_inc_ref(v_env_742_);
lean_dec(v___x_741_);
v___x_743_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_742_);
lean_dec_ref(v_env_742_);
v___x_744_ = 512;
v___x_745_ = lean_uint16_land(v___x_740_, v___x_744_);
v___x_746_ = 0;
v___x_747_ = lean_uint16_dec_eq(v___x_745_, v___x_746_);
if (v___x_747_ == 0)
{
if (v___x_743_ == 0)
{
v___y_709_ = v___x_569_;
v___y_710_ = v___y_736_;
v___y_711_ = v___y_737_;
v___y_712_ = v___y_739_;
v___y_713_ = v___y_738_;
v___y_714_ = v___x_740_;
goto v___jp_708_;
}
else
{
v___y_667_ = v___y_736_;
v___y_668_ = v___y_739_;
v___y_669_ = v___x_740_;
v___y_670_ = v___y_738_;
v___y_671_ = v___y_737_;
goto v___jp_666_;
}
}
else
{
if (v___x_743_ == 0)
{
v___y_667_ = v___y_736_;
v___y_668_ = v___y_739_;
v___y_669_ = v___x_740_;
v___y_670_ = v___y_738_;
v___y_671_ = v___y_737_;
goto v___jp_666_;
}
else
{
v___y_709_ = v___x_570_;
v___y_710_ = v___y_736_;
v___y_711_ = v___y_737_;
v___y_712_ = v___y_739_;
v___y_713_ = v___y_738_;
v___y_714_ = v___x_740_;
goto v___jp_708_;
}
}
}
v___jp_748_:
{
lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_770_; 
v___x_767_ = l_Lean_maxRecDepth;
v___x_768_ = l_Lean_Option_get___at___00Lean_Meta_nativeEqTrue_spec__6(v___y_750_, v___x_767_);
lean_inc_ref(v___y_750_);
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 11, v_inheritedTraceOptions_760_);
lean_ctor_set(v___x_567_, 10, v_cancelTk_x3f_759_);
lean_ctor_set(v___x_567_, 9, v_currMacroScope_758_);
lean_ctor_set(v___x_567_, 8, v_quotContext_757_);
lean_ctor_set(v___x_567_, 7, v_maxHeartbeats_756_);
lean_ctor_set(v___x_567_, 6, v_initHeartbeats_755_);
lean_ctor_set(v___x_567_, 5, v_openDecls_754_);
lean_ctor_set(v___x_567_, 4, v_currNamespace_753_);
lean_ctor_set(v___x_567_, 3, v___x_768_);
lean_ctor_set(v___x_567_, 2, v___y_750_);
lean_ctor_set(v___x_567_, 1, v_fileMap_752_);
lean_ctor_set(v___x_567_, 0, v_fileName_751_);
v___x_770_ = v___x_567_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_775_; 
v_reuseFailAlloc_775_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_775_, 0, v_fileName_751_);
lean_ctor_set(v_reuseFailAlloc_775_, 1, v_fileMap_752_);
lean_ctor_set(v_reuseFailAlloc_775_, 2, v___y_750_);
lean_ctor_set(v_reuseFailAlloc_775_, 3, v___x_768_);
lean_ctor_set(v_reuseFailAlloc_775_, 4, v_currNamespace_753_);
lean_ctor_set(v_reuseFailAlloc_775_, 5, v_openDecls_754_);
lean_ctor_set(v_reuseFailAlloc_775_, 6, v_initHeartbeats_755_);
lean_ctor_set(v_reuseFailAlloc_775_, 7, v_maxHeartbeats_756_);
lean_ctor_set(v_reuseFailAlloc_775_, 8, v_quotContext_757_);
lean_ctor_set(v_reuseFailAlloc_775_, 9, v_currMacroScope_758_);
lean_ctor_set(v_reuseFailAlloc_775_, 10, v_cancelTk_x3f_759_);
lean_ctor_set(v_reuseFailAlloc_775_, 11, v_inheritedTraceOptions_760_);
v___x_770_ = v_reuseFailAlloc_775_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
lean_object* v___x_771_; 
v___x_771_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_771_, 0, v___x_770_);
lean_ctor_set(v___x_771_, 1, v_currRecDepth_761_);
lean_ctor_set(v___x_771_, 2, v_ref_762_);
lean_ctor_set_uint16(v___x_771_, sizeof(void*)*3, v___y_749_);
lean_ctor_set_uint8(v___x_771_, sizeof(void*)*3 + 2, v_suppressElabErrors_763_);
lean_ctor_set_uint8(v___x_771_, sizeof(void*)*3 + 3, v_checkDeprecated_764_);
lean_ctor_set_uint8(v___x_771_, sizeof(void*)*3 + 4, v_isRecordingDeps_765_);
if (v_isRecordingDeps_765_ == 0)
{
lean_object* v___x_772_; lean_object* v___x_773_; 
v___x_772_ = l_Lean_Compiler_compiler_postponeCompile;
v___x_773_ = l_Lean_Option_set___at___00Lean_Meta_nativeEqTrue_spec__7(v___y_750_, v___x_772_, v_isRecordingDeps_765_);
v___y_736_ = v___x_767_;
v___y_737_ = v___y_766_;
v___y_738_ = v___x_771_;
v___y_739_ = v___x_773_;
goto v___jp_735_;
}
else
{
lean_object* v___x_774_; 
v___x_774_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v___y_750_);
v___y_736_ = v___x_767_;
v___y_737_ = v___y_766_;
v___y_738_ = v___x_771_;
v___y_739_ = v___x_774_;
goto v___jp_735_;
}
}
}
v___jp_776_:
{
lean_object* v___x_780_; lean_object* v_env_781_; lean_object* v_nextMacroScope_782_; lean_object* v_ngen_783_; lean_object* v_auxDeclNGen_784_; lean_object* v_traceState_785_; lean_object* v_recordedDeps_786_; lean_object* v_messages_787_; lean_object* v_infoState_788_; lean_object* v_snapshotTasks_789_; lean_object* v___x_791_; uint8_t v_isShared_792_; uint8_t v_isSharedCheck_798_; 
v___x_780_ = lean_st_ref_take(v___y_487_);
v_env_781_ = lean_ctor_get(v___x_780_, 0);
v_nextMacroScope_782_ = lean_ctor_get(v___x_780_, 1);
v_ngen_783_ = lean_ctor_get(v___x_780_, 2);
v_auxDeclNGen_784_ = lean_ctor_get(v___x_780_, 3);
v_traceState_785_ = lean_ctor_get(v___x_780_, 4);
v_recordedDeps_786_ = lean_ctor_get(v___x_780_, 6);
v_messages_787_ = lean_ctor_get(v___x_780_, 7);
v_infoState_788_ = lean_ctor_get(v___x_780_, 8);
v_snapshotTasks_789_ = lean_ctor_get(v___x_780_, 9);
v_isSharedCheck_798_ = !lean_is_exclusive(v___x_780_);
if (v_isSharedCheck_798_ == 0)
{
lean_object* v_unused_799_; 
v_unused_799_ = lean_ctor_get(v___x_780_, 5);
lean_dec(v_unused_799_);
v___x_791_ = v___x_780_;
v_isShared_792_ = v_isSharedCheck_798_;
goto v_resetjp_790_;
}
else
{
lean_inc(v_snapshotTasks_789_);
lean_inc(v_infoState_788_);
lean_inc(v_messages_787_);
lean_inc(v_recordedDeps_786_);
lean_inc(v_traceState_785_);
lean_inc(v_auxDeclNGen_784_);
lean_inc(v_ngen_783_);
lean_inc(v_nextMacroScope_782_);
lean_inc(v_env_781_);
lean_dec(v___x_780_);
v___x_791_ = lean_box(0);
v_isShared_792_ = v_isSharedCheck_798_;
goto v_resetjp_790_;
}
v_resetjp_790_:
{
lean_object* v___x_793_; lean_object* v___x_795_; 
v___x_793_ = l_Lean_Kernel_enableDiag(v_env_781_, v___y_778_);
if (v_isShared_792_ == 0)
{
lean_ctor_set(v___x_791_, 5, v___x_528_);
lean_ctor_set(v___x_791_, 0, v___x_793_);
v___x_795_ = v___x_791_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_797_; 
v_reuseFailAlloc_797_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_797_, 0, v___x_793_);
lean_ctor_set(v_reuseFailAlloc_797_, 1, v_nextMacroScope_782_);
lean_ctor_set(v_reuseFailAlloc_797_, 2, v_ngen_783_);
lean_ctor_set(v_reuseFailAlloc_797_, 3, v_auxDeclNGen_784_);
lean_ctor_set(v_reuseFailAlloc_797_, 4, v_traceState_785_);
lean_ctor_set(v_reuseFailAlloc_797_, 5, v___x_528_);
lean_ctor_set(v_reuseFailAlloc_797_, 6, v_recordedDeps_786_);
lean_ctor_set(v_reuseFailAlloc_797_, 7, v_messages_787_);
lean_ctor_set(v_reuseFailAlloc_797_, 8, v_infoState_788_);
lean_ctor_set(v_reuseFailAlloc_797_, 9, v_snapshotTasks_789_);
v___x_795_ = v_reuseFailAlloc_797_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
lean_object* v___x_796_; 
v___x_796_ = lean_st_ref_put(v___y_487_, v___x_795_);
lean_inc(v_ref_551_);
lean_inc(v_currRecDepth_550_);
v___y_749_ = v___y_777_;
v___y_750_ = v___y_779_;
v_fileName_751_ = v_fileName_555_;
v_fileMap_752_ = v_fileMap_556_;
v_currNamespace_753_ = v_currNamespace_558_;
v_openDecls_754_ = v_openDecls_559_;
v_initHeartbeats_755_ = v_initHeartbeats_560_;
v_maxHeartbeats_756_ = v_maxHeartbeats_561_;
v_quotContext_757_ = v_quotContext_562_;
v_currMacroScope_758_ = v_currMacroScope_563_;
v_cancelTk_x3f_759_ = v_cancelTk_x3f_564_;
v_inheritedTraceOptions_760_ = v_inheritedTraceOptions_565_;
v_currRecDepth_761_ = v_currRecDepth_550_;
v_ref_762_ = v_ref_551_;
v_suppressElabErrors_763_ = v_suppressElabErrors_552_;
v_checkDeprecated_764_ = v_checkDeprecated_553_;
v_isRecordingDeps_765_ = v_isRecordingDeps_554_;
v___y_766_ = v___y_487_;
goto v___jp_748_;
}
}
}
v___jp_800_:
{
uint16_t v___x_802_; lean_object* v___x_803_; lean_object* v_env_804_; uint8_t v___x_805_; uint16_t v___x_806_; uint16_t v___x_807_; uint16_t v___x_808_; uint8_t v___x_809_; 
v___x_802_ = l_Lean_OptionFlags_ofOptions(v___y_801_);
v___x_803_ = lean_st_ref_get(v___y_487_);
v_env_804_ = lean_ctor_get(v___x_803_, 0);
lean_inc_ref(v_env_804_);
lean_dec(v___x_803_);
v___x_805_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_804_);
lean_dec_ref(v_env_804_);
v___x_806_ = 512;
v___x_807_ = lean_uint16_land(v___x_802_, v___x_806_);
v___x_808_ = 0;
v___x_809_ = lean_uint16_dec_eq(v___x_807_, v___x_808_);
if (v___x_809_ == 0)
{
if (v___x_805_ == 0)
{
v___y_777_ = v___x_802_;
v___y_778_ = v___x_569_;
v___y_779_ = v___y_801_;
goto v___jp_776_;
}
else
{
lean_inc(v_ref_551_);
lean_inc(v_currRecDepth_550_);
v___y_749_ = v___x_802_;
v___y_750_ = v___y_801_;
v_fileName_751_ = v_fileName_555_;
v_fileMap_752_ = v_fileMap_556_;
v_currNamespace_753_ = v_currNamespace_558_;
v_openDecls_754_ = v_openDecls_559_;
v_initHeartbeats_755_ = v_initHeartbeats_560_;
v_maxHeartbeats_756_ = v_maxHeartbeats_561_;
v_quotContext_757_ = v_quotContext_562_;
v_currMacroScope_758_ = v_currMacroScope_563_;
v_cancelTk_x3f_759_ = v_cancelTk_x3f_564_;
v_inheritedTraceOptions_760_ = v_inheritedTraceOptions_565_;
v_currRecDepth_761_ = v_currRecDepth_550_;
v_ref_762_ = v_ref_551_;
v_suppressElabErrors_763_ = v_suppressElabErrors_552_;
v_checkDeprecated_764_ = v_checkDeprecated_553_;
v_isRecordingDeps_765_ = v_isRecordingDeps_554_;
v___y_766_ = v___y_487_;
goto v___jp_748_;
}
}
else
{
if (v___x_805_ == 0)
{
lean_inc(v_ref_551_);
lean_inc(v_currRecDepth_550_);
v___y_749_ = v___x_802_;
v___y_750_ = v___y_801_;
v_fileName_751_ = v_fileName_555_;
v_fileMap_752_ = v_fileMap_556_;
v_currNamespace_753_ = v_currNamespace_558_;
v_openDecls_754_ = v_openDecls_559_;
v_initHeartbeats_755_ = v_initHeartbeats_560_;
v_maxHeartbeats_756_ = v_maxHeartbeats_561_;
v_quotContext_757_ = v_quotContext_562_;
v_currMacroScope_758_ = v_currMacroScope_563_;
v_cancelTk_x3f_759_ = v_cancelTk_x3f_564_;
v_inheritedTraceOptions_760_ = v_inheritedTraceOptions_565_;
v_currRecDepth_761_ = v_currRecDepth_550_;
v_ref_762_ = v_ref_551_;
v_suppressElabErrors_763_ = v_suppressElabErrors_552_;
v_checkDeprecated_764_ = v_checkDeprecated_553_;
v_isRecordingDeps_765_ = v_isRecordingDeps_554_;
v___y_766_ = v___y_487_;
goto v___jp_748_;
}
else
{
v___y_777_ = v___x_802_;
v___y_778_ = v___x_570_;
v___y_779_ = v___y_801_;
goto v___jp_776_;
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
LEAN_EXPORT lean_object* l_Lean_Meta_nativeEqTrue___lam__0___boxed(lean_object* v___x_821_, lean_object* v_tacticName_822_, lean_object* v___x_823_, lean_object* v___x_824_, lean_object* v_a_825_, lean_object* v___x_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_){
_start:
{
lean_object* v_res_832_; 
{
struct lean_results_1 _res = l_Lean_Meta_nativeEqTrue___lam__0(v___x_821_, v_tacticName_822_, v___x_823_, v___x_824_, v_a_825_, v___x_826_, v___y_827_, v___y_828_, v___y_829_, v___y_830_);
v_res_832_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_832_, 0, _res.v0);
}
lean_dec(v___y_830_);
lean_dec(v___y_828_);
lean_dec_ref(v___y_827_);
return v_res_832_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getDeclarationRange_x3f___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__16___redArg(lean_object* v_stx_833_, lean_object* v___y_834_){
_start:
{
uint8_t v___x_836_; lean_object* v___x_837_; 
v___x_836_ = 0;
v___x_837_ = l_Lean_Syntax_getRange_x3f(v_stx_833_, v___x_836_);
if (lean_obj_tag(v___x_837_) == 1)
{
lean_object* v_toCold_838_; lean_object* v_val_839_; lean_object* v___x_841_; uint8_t v_isShared_842_; uint8_t v_isSharedCheck_851_; 
v_toCold_838_ = lean_ctor_get(v___y_834_, 0);
v_val_839_ = lean_ctor_get(v___x_837_, 0);
v_isSharedCheck_851_ = !lean_is_exclusive(v___x_837_);
if (v_isSharedCheck_851_ == 0)
{
v___x_841_ = v___x_837_;
v_isShared_842_ = v_isSharedCheck_851_;
goto v_resetjp_840_;
}
else
{
lean_inc(v_val_839_);
lean_dec(v___x_837_);
v___x_841_ = lean_box(0);
v_isShared_842_ = v_isSharedCheck_851_;
goto v_resetjp_840_;
}
v_resetjp_840_:
{
lean_object* v_fileMap_843_; lean_object* v_start_844_; lean_object* v_stop_845_; lean_object* v___x_846_; lean_object* v___x_848_; 
v_fileMap_843_ = lean_ctor_get(v_toCold_838_, 1);
v_start_844_ = lean_ctor_get(v_val_839_, 0);
lean_inc(v_start_844_);
v_stop_845_ = lean_ctor_get(v_val_839_, 1);
lean_inc(v_stop_845_);
lean_dec(v_val_839_);
lean_inc_ref(v_fileMap_843_);
v___x_846_ = l_Lean_DeclarationRange_ofStringPositions(v_fileMap_843_, v_start_844_, v_stop_845_);
lean_dec(v_stop_845_);
lean_dec(v_start_844_);
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 0, v___x_846_);
v___x_848_ = v___x_841_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_850_; 
v_reuseFailAlloc_850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_850_, 0, v___x_846_);
v___x_848_ = v_reuseFailAlloc_850_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
uint8_t v_tag_849_; 
v_tag_849_ = 0;
struct lean_results_1 _res = {v___x_848_, v_tag_849_};
return _res;
}
}
}
else
{
lean_object* v___x_852_; uint8_t v_tag_853_; 
lean_dec(v___x_837_);
v___x_852_ = lean_box(0);
v_tag_853_ = 0;
struct lean_results_1 _res = {v___x_852_, v_tag_853_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getDeclarationRange_x3f___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__16___redArg___boxed(lean_object* v_stx_854_, lean_object* v___y_855_, lean_object* v___y_856_){
_start:
{
lean_object* v_res_857_; 
{
struct lean_results_1 _res = l_Lean_Elab_getDeclarationRange_x3f___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__16___redArg(v_stx_854_, v___y_855_);
v_res_857_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_857_, 0, _res.v0);
}
lean_dec_ref(v___y_855_);
lean_dec(v_stx_854_);
return v_res_857_;
}
}
static lean_object* _init_l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___closed__0(void){
_start:
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; 
v___x_858_ = lean_unsigned_to_nat(0u);
v___x_859_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__7, &l_Lean_Meta_nativeEqTrue___lam__0___closed__7_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__7);
v___x_860_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_860_, 0, v___x_859_);
lean_ctor_set(v___x_860_, 1, v___x_859_);
lean_ctor_set(v___x_860_, 2, v___x_858_);
return v___x_860_;
}
}
static lean_object* _init_l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___closed__1(void){
_start:
{
lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; 
v___x_861_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0);
v___x_862_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__11, &l_Lean_Meta_nativeEqTrue___lam__0___closed__11_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__11);
v___x_863_ = lean_obj_once(&l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___closed__0, &l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___closed__0_once, _init_l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___closed__0);
v___x_864_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__10, &l_Lean_Meta_nativeEqTrue___lam__0___closed__10_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__10);
v___x_865_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__7, &l_Lean_Meta_nativeEqTrue___lam__0___closed__7_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__7);
v___x_866_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__9, &l_Lean_Meta_nativeEqTrue___lam__0___closed__9_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__9);
v___x_867_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_867_, 0, v___x_866_);
lean_ctor_set(v___x_867_, 1, v___x_865_);
lean_ctor_set(v___x_867_, 2, v___x_864_);
lean_ctor_set(v___x_867_, 3, v___x_865_);
lean_ctor_set(v___x_867_, 4, v___x_865_);
lean_ctor_set(v___x_867_, 5, v___x_865_);
lean_ctor_set(v___x_867_, 6, v___x_863_);
lean_ctor_set(v___x_867_, 7, v___x_862_);
lean_ctor_set(v___x_867_, 8, v___x_861_);
return v___x_867_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg(lean_object* v_declName_868_, lean_object* v_declRanges_869_, lean_object* v___y_870_, lean_object* v___y_871_){
_start:
{
uint8_t v___x_873_; 
v___x_873_ = l_Lean_Name_isAnonymous(v_declName_868_);
if (v___x_873_ == 0)
{
lean_object* v___x_874_; lean_object* v_env_875_; lean_object* v___x_876_; lean_object* v___x_877_; uint8_t v___x_878_; 
v___x_874_ = lean_st_ref_get(v___y_871_);
v_env_875_ = lean_ctor_get(v___x_874_, 0);
lean_inc_ref(v_env_875_);
lean_dec(v___x_874_);
v___x_876_ = l_Lean_declRangeExt;
v___x_877_ = lean_box(1);
lean_inc(v_declName_868_);
v___x_878_ = l_Lean_MapDeclarationExtension_contains___redArg(v___x_876_, v_env_875_, v_declName_868_, v___x_877_);
lean_dec_ref(v_env_875_);
if (v___x_878_ == 0)
{
lean_object* v___x_879_; lean_object* v_env_880_; lean_object* v_nextMacroScope_881_; lean_object* v_ngen_882_; lean_object* v_auxDeclNGen_883_; lean_object* v_traceState_884_; lean_object* v_recordedDeps_885_; lean_object* v_messages_886_; lean_object* v_infoState_887_; lean_object* v_snapshotTasks_888_; lean_object* v___x_890_; uint8_t v_isShared_891_; uint8_t v_isSharedCheck_915_; 
v___x_879_ = lean_st_ref_take(v___y_871_);
v_env_880_ = lean_ctor_get(v___x_879_, 0);
v_nextMacroScope_881_ = lean_ctor_get(v___x_879_, 1);
v_ngen_882_ = lean_ctor_get(v___x_879_, 2);
v_auxDeclNGen_883_ = lean_ctor_get(v___x_879_, 3);
v_traceState_884_ = lean_ctor_get(v___x_879_, 4);
v_recordedDeps_885_ = lean_ctor_get(v___x_879_, 6);
v_messages_886_ = lean_ctor_get(v___x_879_, 7);
v_infoState_887_ = lean_ctor_get(v___x_879_, 8);
v_snapshotTasks_888_ = lean_ctor_get(v___x_879_, 9);
v_isSharedCheck_915_ = !lean_is_exclusive(v___x_879_);
if (v_isSharedCheck_915_ == 0)
{
lean_object* v_unused_916_; 
v_unused_916_ = lean_ctor_get(v___x_879_, 5);
lean_dec(v_unused_916_);
v___x_890_ = v___x_879_;
v_isShared_891_ = v_isSharedCheck_915_;
goto v_resetjp_889_;
}
else
{
lean_inc(v_snapshotTasks_888_);
lean_inc(v_infoState_887_);
lean_inc(v_messages_886_);
lean_inc(v_recordedDeps_885_);
lean_inc(v_traceState_884_);
lean_inc(v_auxDeclNGen_883_);
lean_inc(v_ngen_882_);
lean_inc(v_nextMacroScope_881_);
lean_inc(v_env_880_);
lean_dec(v___x_879_);
v___x_890_ = lean_box(0);
v_isShared_891_ = v_isSharedCheck_915_;
goto v_resetjp_889_;
}
v_resetjp_889_:
{
lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_895_; 
v___x_892_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_876_, v_env_880_, v_declName_868_, v_declRanges_869_, v___x_878_);
v___x_893_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__8, &l_Lean_Meta_nativeEqTrue___lam__0___closed__8_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__8);
if (v_isShared_891_ == 0)
{
lean_ctor_set(v___x_890_, 5, v___x_893_);
lean_ctor_set(v___x_890_, 0, v___x_892_);
v___x_895_ = v___x_890_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v___x_892_);
lean_ctor_set(v_reuseFailAlloc_914_, 1, v_nextMacroScope_881_);
lean_ctor_set(v_reuseFailAlloc_914_, 2, v_ngen_882_);
lean_ctor_set(v_reuseFailAlloc_914_, 3, v_auxDeclNGen_883_);
lean_ctor_set(v_reuseFailAlloc_914_, 4, v_traceState_884_);
lean_ctor_set(v_reuseFailAlloc_914_, 5, v___x_893_);
lean_ctor_set(v_reuseFailAlloc_914_, 6, v_recordedDeps_885_);
lean_ctor_set(v_reuseFailAlloc_914_, 7, v_messages_886_);
lean_ctor_set(v_reuseFailAlloc_914_, 8, v_infoState_887_);
lean_ctor_set(v_reuseFailAlloc_914_, 9, v_snapshotTasks_888_);
v___x_895_ = v_reuseFailAlloc_914_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v_mctx_898_; lean_object* v_zetaDeltaFVarIds_899_; lean_object* v_postponed_900_; lean_object* v_diag_901_; lean_object* v___x_903_; uint8_t v_isShared_904_; uint8_t v_isSharedCheck_912_; 
v___x_896_ = lean_st_ref_put(v___y_871_, v___x_895_);
v___x_897_ = lean_st_ref_take(v___y_870_);
v_mctx_898_ = lean_ctor_get(v___x_897_, 0);
v_zetaDeltaFVarIds_899_ = lean_ctor_get(v___x_897_, 2);
v_postponed_900_ = lean_ctor_get(v___x_897_, 3);
v_diag_901_ = lean_ctor_get(v___x_897_, 4);
v_isSharedCheck_912_ = !lean_is_exclusive(v___x_897_);
if (v_isSharedCheck_912_ == 0)
{
lean_object* v_unused_913_; 
v_unused_913_ = lean_ctor_get(v___x_897_, 1);
lean_dec(v_unused_913_);
v___x_903_ = v___x_897_;
v_isShared_904_ = v_isSharedCheck_912_;
goto v_resetjp_902_;
}
else
{
lean_inc(v_diag_901_);
lean_inc(v_postponed_900_);
lean_inc(v_zetaDeltaFVarIds_899_);
lean_inc(v_mctx_898_);
lean_dec(v___x_897_);
v___x_903_ = lean_box(0);
v_isShared_904_ = v_isSharedCheck_912_;
goto v_resetjp_902_;
}
v_resetjp_902_:
{
lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_908_; 
v___x_905_ = lean_box(0);
v___x_906_ = lean_obj_once(&l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___closed__1, &l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___closed__1_once, _init_l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___closed__1);
if (v_isShared_904_ == 0)
{
lean_ctor_set(v___x_903_, 1, v___x_906_);
v___x_908_ = v___x_903_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_911_; 
v_reuseFailAlloc_911_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_911_, 0, v_mctx_898_);
lean_ctor_set(v_reuseFailAlloc_911_, 1, v___x_906_);
lean_ctor_set(v_reuseFailAlloc_911_, 2, v_zetaDeltaFVarIds_899_);
lean_ctor_set(v_reuseFailAlloc_911_, 3, v_postponed_900_);
lean_ctor_set(v_reuseFailAlloc_911_, 4, v_diag_901_);
v___x_908_ = v_reuseFailAlloc_911_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
lean_object* v___x_909_; uint8_t v_tag_910_; 
v___x_909_ = lean_st_ref_put(v___y_870_, v___x_908_);
v_tag_910_ = 0;
struct lean_results_1 _res = {v___x_905_, v_tag_910_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_917_; uint8_t v_tag_918_; 
lean_dec_ref(v_declRanges_869_);
lean_dec(v_declName_868_);
v___x_917_ = lean_box(0);
v_tag_918_ = 0;
struct lean_results_1 _res = {v___x_917_, v_tag_918_};
return _res;
}
}
else
{
lean_object* v___x_919_; uint8_t v_tag_920_; 
lean_dec_ref(v_declRanges_869_);
lean_dec(v_declName_868_);
v___x_919_ = lean_box(0);
v_tag_920_ = 0;
struct lean_results_1 _res = {v___x_919_, v_tag_920_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___boxed(lean_object* v_declName_921_, lean_object* v_declRanges_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_){
_start:
{
lean_object* v_res_926_; 
{
struct lean_results_1 _res = l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg(v_declName_921_, v_declRanges_922_, v___y_923_, v___y_924_);
v_res_926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_926_, 0, _res.v0);
}
lean_dec(v___y_924_);
lean_dec(v___y_923_);
return v_res_926_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10(lean_object* v_declName_927_, lean_object* v_rangeStx_928_, lean_object* v_selectionRangeStx_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_){
_start:
{
lean_object* v___y_935_; uint8_t v___y_936_; 
{
struct lean_results_1 _res = l_Lean_Elab_getDeclarationRange_x3f___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__16___redArg(v_rangeStx_928_, v___y_932_);
v___y_935_ = _res.v0;
v___y_936_ = _res.v1;
}
if (lean_obj_tag(v___y_935_) == 1)
{
lean_object* v_val_937_; lean_object* v_a_939_; lean_object* v___y_943_; uint8_t v___y_944_; 
v_val_937_ = lean_ctor_get(v___y_935_, 0);
lean_inc(v_val_937_);
lean_dec_ref_known(v___y_935_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_getDeclarationRange_x3f___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__16___redArg(v_selectionRangeStx_929_, v___y_932_);
v___y_943_ = _res.v0;
v___y_944_ = _res.v1;
}
if (!lean_is_scalar(v___y_943_))
{
lean_object* v_val_945_; 
v_val_945_ = lean_ctor_get(v___y_943_, 0);
lean_inc(v_val_945_);
lean_dec_ref_known(v___y_943_, 1);
v_a_939_ = v_val_945_;
goto v___jp_938_;
}
else
{
lean_inc(v_val_937_);
v_a_939_ = v_val_937_;
goto v___jp_938_;
}
v___jp_938_:
{
lean_object* v___x_940_; 
v___x_940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_940_, 0, v_val_937_);
lean_ctor_set(v___x_940_, 1, v_a_939_);
return l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg(v_declName_927_, v___x_940_, v___y_931_, v___y_933_);
}
}
else
{
lean_object* v___x_946_; uint8_t v_tag_947_; 
lean_dec(v___y_935_);
lean_dec(v_declName_927_);
v___x_946_ = lean_box(0);
v_tag_947_ = 0;
struct lean_results_1 _res = {v___x_946_, v_tag_947_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10___boxed(lean_object* v_declName_948_, lean_object* v_rangeStx_949_, lean_object* v_selectionRangeStx_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_){
_start:
{
lean_object* v_res_956_; 
{
struct lean_results_1 _res = l_Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10(v_declName_948_, v_rangeStx_949_, v_selectionRangeStx_950_, v___y_951_, v___y_952_, v___y_953_, v___y_954_);
v_res_956_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_956_, 0, _res.v0);
}
lean_dec(v___y_954_);
lean_dec_ref(v___y_953_);
lean_dec(v___y_952_);
lean_dec_ref(v___y_951_);
lean_dec(v_selectionRangeStx_950_);
lean_dec(v_rangeStx_949_);
return v_res_956_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_nativeEqTrue_spec__9(lean_object* v_a_957_, lean_object* v_a_958_){
_start:
{
if (!lean_is_scalar(v_a_957_))
{
lean_object* v_head_960_; lean_object* v_tail_961_; lean_object* v___x_963_; uint8_t v_isShared_964_; uint8_t v_isSharedCheck_970_; 
v_head_960_ = lean_ctor_get(v_a_957_, 0);
v_tail_961_ = lean_ctor_get(v_a_957_, 1);
v_isSharedCheck_970_ = !lean_is_exclusive(v_a_957_);
if (v_isSharedCheck_970_ == 0)
{
v___x_963_ = v_a_957_;
v_isShared_964_ = v_isSharedCheck_970_;
goto v_resetjp_962_;
}
else
{
lean_inc(v_tail_961_);
lean_inc(v_head_960_);
lean_dec(v_a_957_);
v___x_963_ = lean_box(0);
v_isShared_964_ = v_isSharedCheck_970_;
goto v_resetjp_962_;
}
v_resetjp_962_:
{
lean_object* v___x_965_; lean_object* v___x_967_; 
v___x_965_ = l_Lean_mkLevelParam(v_head_960_);
if (v_isShared_964_ == 0)
{
lean_ctor_set(v___x_963_, 1, v_a_958_);
lean_ctor_set(v___x_963_, 0, v___x_965_);
v___x_967_ = v___x_963_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v___x_965_);
lean_ctor_set(v_reuseFailAlloc_969_, 1, v_a_958_);
v___x_967_ = v_reuseFailAlloc_969_;
goto v_reusejp_966_;
}
v_reusejp_966_:
{
v_a_957_ = v_tail_961_;
v_a_958_ = v___x_967_;
goto _start;
}
}
}
else
{
lean_object* v___x_959_; 
v___x_959_ = l_List_reverse___redArg(v_a_958_);
return v___x_959_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8_spec__13___redArg(lean_object* v_env_971_, lean_object* v___y_972_, lean_object* v___y_973_){
_start:
{
lean_object* v___x_975_; lean_object* v_nextMacroScope_976_; lean_object* v_ngen_977_; lean_object* v_auxDeclNGen_978_; lean_object* v_traceState_979_; lean_object* v_recordedDeps_980_; lean_object* v_messages_981_; lean_object* v_infoState_982_; lean_object* v_snapshotTasks_983_; lean_object* v___x_985_; uint8_t v_isShared_986_; uint8_t v_isSharedCheck_1009_; 
v___x_975_ = lean_st_ref_take(v___y_973_);
v_nextMacroScope_976_ = lean_ctor_get(v___x_975_, 1);
v_ngen_977_ = lean_ctor_get(v___x_975_, 2);
v_auxDeclNGen_978_ = lean_ctor_get(v___x_975_, 3);
v_traceState_979_ = lean_ctor_get(v___x_975_, 4);
v_recordedDeps_980_ = lean_ctor_get(v___x_975_, 6);
v_messages_981_ = lean_ctor_get(v___x_975_, 7);
v_infoState_982_ = lean_ctor_get(v___x_975_, 8);
v_snapshotTasks_983_ = lean_ctor_get(v___x_975_, 9);
v_isSharedCheck_1009_ = !lean_is_exclusive(v___x_975_);
if (v_isSharedCheck_1009_ == 0)
{
lean_object* v_unused_1010_; lean_object* v_unused_1011_; 
v_unused_1010_ = lean_ctor_get(v___x_975_, 5);
lean_dec(v_unused_1010_);
v_unused_1011_ = lean_ctor_get(v___x_975_, 0);
lean_dec(v_unused_1011_);
v___x_985_ = v___x_975_;
v_isShared_986_ = v_isSharedCheck_1009_;
goto v_resetjp_984_;
}
else
{
lean_inc(v_snapshotTasks_983_);
lean_inc(v_infoState_982_);
lean_inc(v_messages_981_);
lean_inc(v_recordedDeps_980_);
lean_inc(v_traceState_979_);
lean_inc(v_auxDeclNGen_978_);
lean_inc(v_ngen_977_);
lean_inc(v_nextMacroScope_976_);
lean_dec(v___x_975_);
v___x_985_ = lean_box(0);
v_isShared_986_ = v_isSharedCheck_1009_;
goto v_resetjp_984_;
}
v_resetjp_984_:
{
lean_object* v___x_987_; lean_object* v___x_989_; 
v___x_987_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__8, &l_Lean_Meta_nativeEqTrue___lam__0___closed__8_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__8);
if (v_isShared_986_ == 0)
{
lean_ctor_set(v___x_985_, 5, v___x_987_);
lean_ctor_set(v___x_985_, 0, v_env_971_);
v___x_989_ = v___x_985_;
goto v_reusejp_988_;
}
else
{
lean_object* v_reuseFailAlloc_1008_; 
v_reuseFailAlloc_1008_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1008_, 0, v_env_971_);
lean_ctor_set(v_reuseFailAlloc_1008_, 1, v_nextMacroScope_976_);
lean_ctor_set(v_reuseFailAlloc_1008_, 2, v_ngen_977_);
lean_ctor_set(v_reuseFailAlloc_1008_, 3, v_auxDeclNGen_978_);
lean_ctor_set(v_reuseFailAlloc_1008_, 4, v_traceState_979_);
lean_ctor_set(v_reuseFailAlloc_1008_, 5, v___x_987_);
lean_ctor_set(v_reuseFailAlloc_1008_, 6, v_recordedDeps_980_);
lean_ctor_set(v_reuseFailAlloc_1008_, 7, v_messages_981_);
lean_ctor_set(v_reuseFailAlloc_1008_, 8, v_infoState_982_);
lean_ctor_set(v_reuseFailAlloc_1008_, 9, v_snapshotTasks_983_);
v___x_989_ = v_reuseFailAlloc_1008_;
goto v_reusejp_988_;
}
v_reusejp_988_:
{
lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v_mctx_992_; lean_object* v_zetaDeltaFVarIds_993_; lean_object* v_postponed_994_; lean_object* v_diag_995_; lean_object* v___x_997_; uint8_t v_isShared_998_; uint8_t v_isSharedCheck_1006_; 
v___x_990_ = lean_st_ref_put(v___y_973_, v___x_989_);
v___x_991_ = lean_st_ref_take(v___y_972_);
v_mctx_992_ = lean_ctor_get(v___x_991_, 0);
v_zetaDeltaFVarIds_993_ = lean_ctor_get(v___x_991_, 2);
v_postponed_994_ = lean_ctor_get(v___x_991_, 3);
v_diag_995_ = lean_ctor_get(v___x_991_, 4);
v_isSharedCheck_1006_ = !lean_is_exclusive(v___x_991_);
if (v_isSharedCheck_1006_ == 0)
{
lean_object* v_unused_1007_; 
v_unused_1007_ = lean_ctor_get(v___x_991_, 1);
lean_dec(v_unused_1007_);
v___x_997_ = v___x_991_;
v_isShared_998_ = v_isSharedCheck_1006_;
goto v_resetjp_996_;
}
else
{
lean_inc(v_diag_995_);
lean_inc(v_postponed_994_);
lean_inc(v_zetaDeltaFVarIds_993_);
lean_inc(v_mctx_992_);
lean_dec(v___x_991_);
v___x_997_ = lean_box(0);
v_isShared_998_ = v_isSharedCheck_1006_;
goto v_resetjp_996_;
}
v_resetjp_996_:
{
lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1002_; 
v___x_999_ = lean_box(0);
v___x_1000_ = lean_obj_once(&l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___closed__1, &l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___closed__1_once, _init_l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg___closed__1);
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 1, v___x_1000_);
v___x_1002_ = v___x_997_;
goto v_reusejp_1001_;
}
else
{
lean_object* v_reuseFailAlloc_1005_; 
v_reuseFailAlloc_1005_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1005_, 0, v_mctx_992_);
lean_ctor_set(v_reuseFailAlloc_1005_, 1, v___x_1000_);
lean_ctor_set(v_reuseFailAlloc_1005_, 2, v_zetaDeltaFVarIds_993_);
lean_ctor_set(v_reuseFailAlloc_1005_, 3, v_postponed_994_);
lean_ctor_set(v_reuseFailAlloc_1005_, 4, v_diag_995_);
v___x_1002_ = v_reuseFailAlloc_1005_;
goto v_reusejp_1001_;
}
v_reusejp_1001_:
{
lean_object* v___x_1003_; uint8_t v_tag_1004_; 
v___x_1003_ = lean_st_ref_put(v___y_972_, v___x_1002_);
v_tag_1004_ = 0;
struct lean_results_1 _res = {v___x_999_, v_tag_1004_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8_spec__13___redArg___boxed(lean_object* v_env_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_){
_start:
{
lean_object* v_res_1016_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8_spec__13___redArg(v_env_1012_, v___y_1013_, v___y_1014_);
v_res_1016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1016_, 0, _res.v0);
}
lean_dec(v___y_1014_);
lean_dec(v___y_1013_);
return v_res_1016_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8___redArg(lean_object* v_env_1017_, lean_object* v_x_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_){
_start:
{
lean_object* v___x_1024_; lean_object* v_env_1025_; lean_object* v_a_1027_; lean_object* v___y_1031_; uint8_t v___y_1032_; lean_object* v___x_1033_; 
v___x_1024_ = lean_st_ref_get(v___y_1022_);
v_env_1025_ = lean_ctor_get(v___x_1024_, 0);
lean_inc_ref(v_env_1025_);
lean_dec(v___x_1024_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8_spec__13___redArg(v_env_1017_, v___y_1020_, v___y_1022_);
v___y_1031_ = _res.v0;
v___y_1032_ = _res.v1;
}
lean_dec(v___y_1031_);
lean_inc(v___y_1022_);
lean_inc_ref(v___y_1021_);
lean_inc(v___y_1020_);
lean_inc_ref(v___y_1019_);
v___x_1033_ = lean_apply_5(v_x_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, lean_box(0));
if (lean_ptr_tag(v___x_1033_) == 0)
{
lean_object* v_a_1034_; lean_object* v___y_1035_; uint8_t v___y_1036_; uint8_t v_tag_1037_; 
v_a_1034_ = lean_ctor_get(v___x_1033_, 0);
lean_inc(v_a_1034_);
lean_dec_ref_known(v___x_1033_, 1);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8_spec__13___redArg(v_env_1025_, v___y_1020_, v___y_1022_);
v___y_1035_ = _res.v0;
v___y_1036_ = _res.v1;
}
lean_dec(v___y_1035_);
v_tag_1037_ = 0;
struct lean_results_1 _res = {v_a_1034_, v_tag_1037_};
return _res;
}
else
{
lean_object* v_a_1038_; 
v_a_1038_ = lean_ctor_get(v___x_1033_, 0);
lean_inc(v_a_1038_);
lean_dec_ref_known(v___x_1033_, 1);
v_a_1027_ = v_a_1038_;
goto v___jp_1026_;
}
v___jp_1026_:
{
lean_object* v___y_1028_; uint8_t v___y_1029_; uint8_t v_tag_1030_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8_spec__13___redArg(v_env_1025_, v___y_1020_, v___y_1022_);
v___y_1028_ = _res.v0;
v___y_1029_ = _res.v1;
}
lean_dec(v___y_1028_);
v_tag_1030_ = 1;
struct lean_results_1 _res = {v_a_1027_, v_tag_1030_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8___redArg___boxed(lean_object* v_env_1039_, lean_object* v_x_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_){
_start:
{
lean_object* v_res_1046_; 
{
struct lean_results_1 _res = l_Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8___redArg(v_env_1039_, v_x_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_);
v_res_1046_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1046_, 0, _res.v0);
}
lean_dec(v___y_1044_);
lean_dec_ref(v___y_1043_);
lean_dec(v___y_1042_);
lean_dec_ref(v___y_1041_);
return v_res_1046_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___closed__0(void){
_start:
{
lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; 
v___x_1047_ = lean_box(0);
v___x_1048_ = lean_unsigned_to_nat(16u);
v___x_1049_ = lean_mk_array(v___x_1048_, v___x_1047_);
return v___x_1049_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___closed__1(void){
_start:
{
lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; 
v___x_1050_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___closed__0, &l_Lean_Meta_nativeEqTrue___closed__0_once, _init_l_Lean_Meta_nativeEqTrue___closed__0);
v___x_1051_ = lean_unsigned_to_nat(0u);
v___x_1052_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1052_, 0, v___x_1051_);
lean_ctor_set(v___x_1052_, 1, v___x_1050_);
return v___x_1052_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___closed__3(void){
_start:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; 
v___x_1055_ = ((lean_object*)(l_Lean_Meta_nativeEqTrue___closed__2));
v___x_1056_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___closed__1, &l_Lean_Meta_nativeEqTrue___closed__1_once, _init_l_Lean_Meta_nativeEqTrue___closed__1);
v___x_1057_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1057_, 0, v___x_1056_);
lean_ctor_set(v___x_1057_, 1, v___x_1056_);
lean_ctor_set(v___x_1057_, 2, v___x_1055_);
return v___x_1057_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___closed__12(void){
_start:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___x_1070_ = lean_unsigned_to_nat(1u);
v___x_1071_ = l_Lean_Level_ofNat(v___x_1070_);
return v___x_1071_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___closed__13(void){
_start:
{
lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1072_ = lean_box(0);
v___x_1073_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___closed__12, &l_Lean_Meta_nativeEqTrue___closed__12_once, _init_l_Lean_Meta_nativeEqTrue___closed__12);
v___x_1074_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1074_, 0, v___x_1073_);
lean_ctor_set(v___x_1074_, 1, v___x_1072_);
return v___x_1074_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___closed__14(void){
_start:
{
lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; 
v___x_1075_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___closed__13, &l_Lean_Meta_nativeEqTrue___closed__13_once, _init_l_Lean_Meta_nativeEqTrue___closed__13);
v___x_1076_ = ((lean_object*)(l_Lean_Meta_nativeEqTrue___closed__11));
v___x_1077_ = l_Lean_mkConst(v___x_1076_, v___x_1075_);
return v___x_1077_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___closed__15(void){
_start:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; 
v___x_1078_ = lean_box(0);
v___x_1079_ = ((lean_object*)(l_Lean_Meta_nativeEqTrue___lam__0___closed__5));
v___x_1080_ = l_Lean_mkConst(v___x_1079_, v___x_1078_);
return v___x_1080_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___closed__18(void){
_start:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v___x_1085_ = lean_box(0);
v___x_1086_ = ((lean_object*)(l_Lean_Meta_nativeEqTrue___closed__17));
v___x_1087_ = l_Lean_mkConst(v___x_1086_, v___x_1085_);
return v___x_1087_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___closed__20(void){
_start:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1089_ = ((lean_object*)(l_Lean_Meta_nativeEqTrue___closed__19));
v___x_1090_ = l_Lean_stringToMessageData(v___x_1089_);
return v___x_1090_;
}
}
static lean_object* _init_l_Lean_Meta_nativeEqTrue___closed__22(void){
_start:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; 
v___x_1092_ = ((lean_object*)(l_Lean_Meta_nativeEqTrue___closed__21));
v___x_1093_ = l_Lean_stringToMessageData(v___x_1092_);
return v___x_1093_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_nativeEqTrue(lean_object* v_tacticName_1094_, lean_object* v_e_1095_, lean_object* v_axiomDeclRange_x3f_1096_, uint8_t v_requireTrustEvalAsAxioms_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_){
_start:
{
lean_object* v___y_1104_; lean_object* v___y_1105_; lean_object* v___y_1112_; lean_object* v___y_1113_; lean_object* v___y_1114_; lean_object* v___y_1115_; lean_object* v___y_1116_; lean_object* v___y_1117_; lean_object* v___y_1161_; lean_object* v___y_1162_; lean_object* v___y_1163_; lean_object* v___y_1164_; lean_object* v___y_1165_; lean_object* v___y_1166_; lean_object* v___y_1169_; uint8_t v___y_1170_; lean_object* v___y_1172_; lean_object* v___y_1173_; lean_object* v___y_1174_; lean_object* v___y_1175_; lean_object* v___y_1225_; lean_object* v___y_1226_; lean_object* v___y_1227_; lean_object* v___y_1228_; uint8_t v___x_1240_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_nativeEqTrue_spec__0___redArg(v_e_1095_, v_a_1099_);
v___y_1169_ = _res.v0;
v___y_1170_ = _res.v1;
}
v___x_1240_ = l_Lean_Expr_hasFVar(v___y_1169_);
if (v___x_1240_ == 0)
{
v___y_1225_ = v_a_1098_;
v___y_1226_ = v_a_1099_;
v___y_1227_ = v_a_1100_;
v___y_1228_ = v_a_1101_;
goto v___jp_1224_;
}
else
{
lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___y_1248_; uint8_t v___y_1249_; uint8_t v_tag_1250_; 
lean_dec(v_axiomDeclRange_x3f_1096_);
v___x_1241_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__1, &l_Lean_Meta_nativeEqTrue___lam__0___closed__1_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__1);
v___x_1242_ = l_Lean_MessageData_ofName(v_tacticName_1094_);
v___x_1243_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1243_, 0, v___x_1241_);
lean_ctor_set(v___x_1243_, 1, v___x_1242_);
v___x_1244_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___closed__22, &l_Lean_Meta_nativeEqTrue___closed__22_once, _init_l_Lean_Meta_nativeEqTrue___closed__22);
v___x_1245_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1245_, 0, v___x_1243_);
lean_ctor_set(v___x_1245_, 1, v___x_1244_);
v___x_1246_ = l_Lean_indentExpr(v___y_1169_);
v___x_1247_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1247_, 0, v___x_1245_);
lean_ctor_set(v___x_1247_, 1, v___x_1246_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3___redArg(v___x_1247_, v_a_1098_, v_a_1099_, v_a_1100_, v_a_1101_);
v___y_1248_ = _res.v0;
v___y_1249_ = _res.v1;
}
v_tag_1250_ = 1;
struct lean_results_1 _res = {v___y_1248_, v_tag_1250_};
return _res;
}
v___jp_1103_:
{
lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; uint8_t v_tag_1110_; 
v___x_1106_ = lean_box(0);
v___x_1107_ = l_List_mapTR_loop___at___00Lean_Meta_nativeEqTrue_spec__9(v___y_1105_, v___x_1106_);
v___x_1108_ = l_Lean_mkConst(v___y_1104_, v___x_1107_);
v___x_1109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1109_, 0, v___x_1108_);
v_tag_1110_ = 0;
struct lean_results_1 _res = {v___x_1109_, v_tag_1110_};
return _res;
}
v___jp_1111_:
{
lean_object* v___x_1118_; lean_object* v_env_1119_; lean_object* v_nextMacroScope_1120_; lean_object* v_ngen_1121_; lean_object* v_auxDeclNGen_1122_; lean_object* v_traceState_1123_; lean_object* v_recordedDeps_1124_; lean_object* v_messages_1125_; lean_object* v_infoState_1126_; lean_object* v_snapshotTasks_1127_; lean_object* v___x_1129_; uint8_t v_isShared_1130_; uint8_t v_isSharedCheck_1158_; 
v___x_1118_ = lean_st_ref_take(v___y_1116_);
v_env_1119_ = lean_ctor_get(v___x_1118_, 0);
v_nextMacroScope_1120_ = lean_ctor_get(v___x_1118_, 1);
v_ngen_1121_ = lean_ctor_get(v___x_1118_, 2);
v_auxDeclNGen_1122_ = lean_ctor_get(v___x_1118_, 3);
v_traceState_1123_ = lean_ctor_get(v___x_1118_, 4);
v_recordedDeps_1124_ = lean_ctor_get(v___x_1118_, 6);
v_messages_1125_ = lean_ctor_get(v___x_1118_, 7);
v_infoState_1126_ = lean_ctor_get(v___x_1118_, 8);
v_snapshotTasks_1127_ = lean_ctor_get(v___x_1118_, 9);
v_isSharedCheck_1158_ = !lean_is_exclusive(v___x_1118_);
if (v_isSharedCheck_1158_ == 0)
{
lean_object* v_unused_1159_; 
v_unused_1159_ = lean_ctor_get(v___x_1118_, 5);
lean_dec(v_unused_1159_);
v___x_1129_ = v___x_1118_;
v_isShared_1130_ = v_isSharedCheck_1158_;
goto v_resetjp_1128_;
}
else
{
lean_inc(v_snapshotTasks_1127_);
lean_inc(v_infoState_1126_);
lean_inc(v_messages_1125_);
lean_inc(v_recordedDeps_1124_);
lean_inc(v_traceState_1123_);
lean_inc(v_auxDeclNGen_1122_);
lean_inc(v_ngen_1121_);
lean_inc(v_nextMacroScope_1120_);
lean_inc(v_env_1119_);
lean_dec(v___x_1118_);
v___x_1129_ = lean_box(0);
v_isShared_1130_ = v_isSharedCheck_1158_;
goto v_resetjp_1128_;
}
v_resetjp_1128_:
{
lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1135_; 
lean_inc(v___y_1112_);
v___x_1131_ = l_Lean_addNativeComputationRef(v_env_1119_, v___y_1112_, v___y_1117_);
v___x_1132_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__7, &l_Lean_Meta_nativeEqTrue___lam__0___closed__7_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__7);
v___x_1133_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__8, &l_Lean_Meta_nativeEqTrue___lam__0___closed__8_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__8);
if (v_isShared_1130_ == 0)
{
lean_ctor_set(v___x_1129_, 5, v___x_1133_);
lean_ctor_set(v___x_1129_, 0, v___x_1131_);
v___x_1135_ = v___x_1129_;
goto v_reusejp_1134_;
}
else
{
lean_object* v_reuseFailAlloc_1157_; 
v_reuseFailAlloc_1157_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1157_, 0, v___x_1131_);
lean_ctor_set(v_reuseFailAlloc_1157_, 1, v_nextMacroScope_1120_);
lean_ctor_set(v_reuseFailAlloc_1157_, 2, v_ngen_1121_);
lean_ctor_set(v_reuseFailAlloc_1157_, 3, v_auxDeclNGen_1122_);
lean_ctor_set(v_reuseFailAlloc_1157_, 4, v_traceState_1123_);
lean_ctor_set(v_reuseFailAlloc_1157_, 5, v___x_1133_);
lean_ctor_set(v_reuseFailAlloc_1157_, 6, v_recordedDeps_1124_);
lean_ctor_set(v_reuseFailAlloc_1157_, 7, v_messages_1125_);
lean_ctor_set(v_reuseFailAlloc_1157_, 8, v_infoState_1126_);
lean_ctor_set(v_reuseFailAlloc_1157_, 9, v_snapshotTasks_1127_);
v___x_1135_ = v_reuseFailAlloc_1157_;
goto v_reusejp_1134_;
}
v_reusejp_1134_:
{
lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v_mctx_1138_; lean_object* v_zetaDeltaFVarIds_1139_; lean_object* v_postponed_1140_; lean_object* v_diag_1141_; lean_object* v___x_1143_; uint8_t v_isShared_1144_; uint8_t v_isSharedCheck_1155_; 
v___x_1136_ = lean_st_ref_put(v___y_1116_, v___x_1135_);
v___x_1137_ = lean_st_ref_take(v___y_1114_);
v_mctx_1138_ = lean_ctor_get(v___x_1137_, 0);
v_zetaDeltaFVarIds_1139_ = lean_ctor_get(v___x_1137_, 2);
v_postponed_1140_ = lean_ctor_get(v___x_1137_, 3);
v_diag_1141_ = lean_ctor_get(v___x_1137_, 4);
v_isSharedCheck_1155_ = !lean_is_exclusive(v___x_1137_);
if (v_isSharedCheck_1155_ == 0)
{
lean_object* v_unused_1156_; 
v_unused_1156_ = lean_ctor_get(v___x_1137_, 1);
lean_dec(v_unused_1156_);
v___x_1143_ = v___x_1137_;
v_isShared_1144_ = v_isSharedCheck_1155_;
goto v_resetjp_1142_;
}
else
{
lean_inc(v_diag_1141_);
lean_inc(v_postponed_1140_);
lean_inc(v_zetaDeltaFVarIds_1139_);
lean_inc(v_mctx_1138_);
lean_dec(v___x_1137_);
v___x_1143_ = lean_box(0);
v_isShared_1144_ = v_isSharedCheck_1155_;
goto v_resetjp_1142_;
}
v_resetjp_1142_:
{
lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1152_; 
v___x_1145_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__9, &l_Lean_Meta_nativeEqTrue___lam__0___closed__9_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__9);
v___x_1146_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__10, &l_Lean_Meta_nativeEqTrue___lam__0___closed__10_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__10);
v___x_1147_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1147_, 0, v___x_1132_);
lean_ctor_set(v___x_1147_, 1, v___x_1132_);
lean_ctor_set(v___x_1147_, 2, v___y_1115_);
v___x_1148_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_nativeEqTrue_spec__5___closed__0);
v___x_1149_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__11, &l_Lean_Meta_nativeEqTrue___lam__0___closed__11_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__11);
v___x_1150_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1150_, 0, v___x_1145_);
lean_ctor_set(v___x_1150_, 1, v___x_1132_);
lean_ctor_set(v___x_1150_, 2, v___x_1146_);
lean_ctor_set(v___x_1150_, 3, v___x_1132_);
lean_ctor_set(v___x_1150_, 4, v___x_1132_);
lean_ctor_set(v___x_1150_, 5, v___x_1132_);
lean_ctor_set(v___x_1150_, 6, v___x_1147_);
lean_ctor_set(v___x_1150_, 7, v___x_1149_);
lean_ctor_set(v___x_1150_, 8, v___x_1148_);
if (v_isShared_1144_ == 0)
{
lean_ctor_set(v___x_1143_, 1, v___x_1150_);
v___x_1152_ = v___x_1143_;
goto v_reusejp_1151_;
}
else
{
lean_object* v_reuseFailAlloc_1154_; 
v_reuseFailAlloc_1154_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1154_, 0, v_mctx_1138_);
lean_ctor_set(v_reuseFailAlloc_1154_, 1, v___x_1150_);
lean_ctor_set(v_reuseFailAlloc_1154_, 2, v_zetaDeltaFVarIds_1139_);
lean_ctor_set(v_reuseFailAlloc_1154_, 3, v_postponed_1140_);
lean_ctor_set(v_reuseFailAlloc_1154_, 4, v_diag_1141_);
v___x_1152_ = v_reuseFailAlloc_1154_;
goto v_reusejp_1151_;
}
v_reusejp_1151_:
{
lean_object* v___x_1153_; 
v___x_1153_ = lean_st_ref_put(v___y_1114_, v___x_1152_);
v___y_1104_ = v___y_1112_;
v___y_1105_ = v___y_1113_;
goto v___jp_1103_;
}
}
}
}
}
v___jp_1160_:
{
if (v_requireTrustEvalAsAxioms_1097_ == 0)
{
lean_dec(v___y_1163_);
lean_dec(v_axiomDeclRange_x3f_1096_);
v___y_1104_ = v___y_1161_;
v___y_1105_ = v___y_1162_;
goto v___jp_1103_;
}
else
{
if (!lean_is_scalar(v_axiomDeclRange_x3f_1096_))
{
lean_object* v_val_1168_; 
v_val_1168_ = lean_ctor_get(v_axiomDeclRange_x3f_1096_, 0);
lean_inc(v_val_1168_);
lean_dec_ref_known(v_axiomDeclRange_x3f_1096_, 1);
v___y_1112_ = v___y_1161_;
v___y_1113_ = v___y_1162_;
v___y_1114_ = v___y_1164_;
v___y_1115_ = v___y_1163_;
v___y_1116_ = v___y_1166_;
v___y_1117_ = v_val_1168_;
goto v___jp_1111_;
}
else
{
lean_object* v_ref_1167_; 
v_ref_1167_ = lean_ctor_get(v___y_1165_, 2);
lean_inc(v_ref_1167_);
v___y_1112_ = v___y_1161_;
v___y_1113_ = v___y_1162_;
v___y_1114_ = v___y_1164_;
v___y_1115_ = v___y_1163_;
v___y_1116_ = v___y_1166_;
v___y_1117_ = v_ref_1167_;
goto v___jp_1111_;
}
}
}
v___jp_1171_:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v_params_1179_; lean_object* v___x_1181_; uint8_t v_isShared_1182_; uint8_t v_isSharedCheck_1221_; 
v___x_1176_ = lean_unsigned_to_nat(0u);
v___x_1177_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___closed__3, &l_Lean_Meta_nativeEqTrue___closed__3_once, _init_l_Lean_Meta_nativeEqTrue___closed__3);
lean_inc(v___y_1169_);
v___x_1178_ = l_Lean_collectLevelParams(v___x_1177_, v___y_1169_);
v_params_1179_ = lean_ctor_get(v___x_1178_, 2);
v_isSharedCheck_1221_ = !lean_is_exclusive(v___x_1178_);
if (v_isSharedCheck_1221_ == 0)
{
lean_object* v_unused_1222_; lean_object* v_unused_1223_; 
v_unused_1222_ = lean_ctor_get(v___x_1178_, 1);
lean_dec(v_unused_1222_);
v_unused_1223_ = lean_ctor_get(v___x_1178_, 0);
lean_dec(v_unused_1223_);
v___x_1181_ = v___x_1178_;
v_isShared_1182_ = v_isSharedCheck_1221_;
goto v_resetjp_1180_;
}
else
{
lean_inc(v_params_1179_);
lean_dec(v___x_1178_);
v___x_1181_ = lean_box(0);
v_isShared_1182_ = v_isSharedCheck_1221_;
goto v_resetjp_1180_;
}
v_resetjp_1180_:
{
lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___f_1189_; lean_object* v___x_1190_; lean_object* v_env_1191_; lean_object* v___x_1192_; lean_object* v___y_1193_; uint8_t v___y_1194_; 
v___x_1183_ = lean_box(0);
v___x_1184_ = lean_array_to_list(v_params_1179_);
v___x_1185_ = ((lean_object*)(l_Lean_Meta_nativeEqTrue___closed__5));
lean_inc(v_tacticName_1094_);
v___x_1186_ = l_Lean_Name_append(v___x_1185_, v_tacticName_1094_);
v___x_1187_ = ((lean_object*)(l_Lean_Meta_nativeEqTrue___closed__7));
lean_inc(v___x_1186_);
v___x_1188_ = l_Lean_Name_append(v___x_1186_, v___x_1187_);
lean_inc(v___y_1169_);
lean_inc(v___x_1184_);
v___f_1189_ = lean_alloc_closure((void*)(l_Lean_Meta_nativeEqTrue___lam__0___boxed), 11, 6);
lean_closure_set(v___f_1189_, 0, v___x_1188_);
lean_closure_set(v___f_1189_, 1, v_tacticName_1094_);
lean_closure_set(v___f_1189_, 2, v___x_1184_);
lean_closure_set(v___f_1189_, 3, v___x_1183_);
lean_closure_set(v___f_1189_, 4, v___y_1169_);
lean_closure_set(v___f_1189_, 5, v___x_1176_);
v___x_1190_ = lean_st_ref_get(v___y_1175_);
v_env_1191_ = lean_ctor_get(v___x_1190_, 0);
lean_inc_ref(v_env_1191_);
lean_dec(v___x_1190_);
v___x_1192_ = l_Lean_Environment_unlockAsync(v_env_1191_);
{
struct lean_results_1 _res = l_Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8___redArg(v___x_1192_, v___f_1189_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_);
v___y_1193_ = _res.v0;
v___y_1194_ = _res.v1;
}
if (v___y_1194_ == 0)
{
uint8_t v___x_1195_; 
v___x_1195_ = lean_unbox(v___y_1193_);
lean_dec(v___y_1193_);
if (v___x_1195_ == 0)
{
lean_object* v___x_1196_; uint8_t v_tag_1197_; 
lean_dec(v___x_1186_);
lean_dec(v___x_1184_);
lean_del_object(v___x_1181_);
lean_dec(v___y_1169_);
lean_dec(v_axiomDeclRange_x3f_1096_);
v___x_1196_ = lean_box(1);
v_tag_1197_ = 0;
struct lean_results_1 _res = {v___x_1196_, v_tag_1197_};
return _res;
}
else
{
lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___y_1200_; uint8_t v___y_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1207_; 
v___x_1198_ = ((lean_object*)(l_Lean_Meta_nativeEqTrue___closed__9));
v___x_1199_ = l_Lean_Name_append(v___x_1186_, v___x_1198_);
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00Lean_Meta_nativeEqTrue_spec__1___redArg(v___x_1199_, v___y_1175_);
v___y_1200_ = _res.v0;
v___y_1201_ = _res.v1;
}
v___x_1202_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___closed__14, &l_Lean_Meta_nativeEqTrue___closed__14_once, _init_l_Lean_Meta_nativeEqTrue___closed__14);
v___x_1203_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___closed__15, &l_Lean_Meta_nativeEqTrue___closed__15_once, _init_l_Lean_Meta_nativeEqTrue___closed__15);
v___x_1204_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___closed__18, &l_Lean_Meta_nativeEqTrue___closed__18_once, _init_l_Lean_Meta_nativeEqTrue___closed__18);
v___x_1205_ = l_Lean_mkApp3(v___x_1202_, v___x_1203_, v___y_1169_, v___x_1204_);
lean_inc(v___x_1184_);
lean_inc(v___y_1200_);
if (v_isShared_1182_ == 0)
{
lean_ctor_set(v___x_1181_, 2, v___x_1205_);
lean_ctor_set(v___x_1181_, 1, v___x_1184_);
lean_ctor_set(v___x_1181_, 0, v___y_1200_);
v___x_1207_ = v___x_1181_;
goto v_reusejp_1206_;
}
else
{
lean_object* v_reuseFailAlloc_1219_; 
v_reuseFailAlloc_1219_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1219_, 0, v___y_1200_);
lean_ctor_set(v_reuseFailAlloc_1219_, 1, v___x_1184_);
lean_ctor_set(v_reuseFailAlloc_1219_, 2, v___x_1205_);
v___x_1207_ = v_reuseFailAlloc_1219_;
goto v_reusejp_1206_;
}
v_reusejp_1206_:
{
uint8_t v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___y_1211_; uint8_t v___y_1212_; 
v___x_1208_ = 0;
v___x_1209_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1209_, 0, v___x_1207_);
lean_ctor_set_uint8(v___x_1209_, sizeof(void*)*1, v___x_1208_);
v___x_1210_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1209_);
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_1210_, v___x_1208_, v___y_1174_, v___y_1175_);
v___y_1211_ = _res.v0;
v___y_1212_ = _res.v1;
}
if (v___y_1212_ == 0)
{
lean_dec(v___y_1211_);
if (lean_obj_tag(v_axiomDeclRange_x3f_1096_) == 1)
{
lean_object* v_val_1213_; lean_object* v___x_1214_; lean_object* v___y_1215_; uint8_t v___y_1216_; 
v_val_1213_ = lean_ctor_get(v_axiomDeclRange_x3f_1096_, 0);
v___x_1214_ = lean_box(0);
lean_inc(v___y_1200_);
{
struct lean_results_1 _res = l_Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10(v___y_1200_, v_val_1213_, v___x_1214_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_);
v___y_1215_ = _res.v0;
v___y_1216_ = _res.v1;
}
if (v___y_1216_ == 0)
{
lean_dec(v___y_1215_);
v___y_1161_ = v___y_1200_;
v___y_1162_ = v___x_1184_;
v___y_1163_ = v___x_1176_;
v___y_1164_ = v___y_1173_;
v___y_1165_ = v___y_1174_;
v___y_1166_ = v___y_1175_;
goto v___jp_1160_;
}
else
{
uint8_t v_tag_1217_; 
lean_dec_ref_known(v_axiomDeclRange_x3f_1096_, 1);
lean_dec(v___y_1200_);
lean_dec(v___x_1184_);
v_tag_1217_ = 1;
struct lean_results_1 _res = {v___y_1215_, v_tag_1217_};
return _res;
}
}
else
{
v___y_1161_ = v___y_1200_;
v___y_1162_ = v___x_1184_;
v___y_1163_ = v___x_1176_;
v___y_1164_ = v___y_1173_;
v___y_1165_ = v___y_1174_;
v___y_1166_ = v___y_1175_;
goto v___jp_1160_;
}
}
else
{
uint8_t v_tag_1218_; 
lean_dec(v___y_1200_);
lean_dec(v___x_1184_);
lean_dec(v_axiomDeclRange_x3f_1096_);
v_tag_1218_ = 1;
struct lean_results_1 _res = {v___y_1211_, v_tag_1218_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1220_; 
lean_dec(v___x_1186_);
lean_dec(v___x_1184_);
lean_del_object(v___x_1181_);
lean_dec(v___y_1169_);
lean_dec(v_axiomDeclRange_x3f_1096_);
v_tag_1220_ = 1;
struct lean_results_1 _res = {v___y_1193_, v_tag_1220_};
return _res;
}
}
}
v___jp_1224_:
{
uint8_t v___x_1229_; 
v___x_1229_ = l_Lean_Expr_hasMVar(v___y_1169_);
if (v___x_1229_ == 0)
{
v___y_1172_ = v___y_1225_;
v___y_1173_ = v___y_1226_;
v___y_1174_ = v___y_1227_;
v___y_1175_ = v___y_1228_;
goto v___jp_1171_;
}
else
{
lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___y_1237_; uint8_t v___y_1238_; uint8_t v_tag_1239_; 
lean_dec(v_axiomDeclRange_x3f_1096_);
v___x_1230_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__1, &l_Lean_Meta_nativeEqTrue___lam__0___closed__1_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__1);
v___x_1231_ = l_Lean_MessageData_ofName(v_tacticName_1094_);
v___x_1232_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1232_, 0, v___x_1230_);
lean_ctor_set(v___x_1232_, 1, v___x_1231_);
v___x_1233_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___closed__20, &l_Lean_Meta_nativeEqTrue___closed__20_once, _init_l_Lean_Meta_nativeEqTrue___closed__20);
v___x_1234_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1234_, 0, v___x_1232_);
lean_ctor_set(v___x_1234_, 1, v___x_1233_);
v___x_1235_ = l_Lean_indentExpr(v___y_1169_);
v___x_1236_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1236_, 0, v___x_1234_);
lean_ctor_set(v___x_1236_, 1, v___x_1235_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3___redArg(v___x_1236_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_);
v___y_1237_ = _res.v0;
v___y_1238_ = _res.v1;
}
v_tag_1239_ = 1;
struct lean_results_1 _res = {v___y_1237_, v_tag_1239_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_nativeEqTrue___boxed(lean_object* v_tacticName_1251_, lean_object* v_e_1252_, lean_object* v_axiomDeclRange_x3f_1253_, lean_object* v_requireTrustEvalAsAxioms_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_){
_start:
{
uint8_t v_requireTrustEvalAsAxioms_boxed_1260_; lean_object* v_res_1261_; 
v_requireTrustEvalAsAxioms_boxed_1260_ = lean_unbox(v_requireTrustEvalAsAxioms_1254_);
{
struct lean_results_1 _res = l_Lean_Meta_nativeEqTrue(v_tacticName_1251_, v_e_1252_, v_axiomDeclRange_x3f_1253_, v_requireTrustEvalAsAxioms_boxed_1260_, v_a_1255_, v_a_1256_, v_a_1257_, v_a_1258_);
v_res_1261_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1261_, 0, _res.v0);
}
lean_dec(v_a_1258_);
lean_dec_ref(v_a_1257_);
lean_dec(v_a_1256_);
lean_dec_ref(v_a_1255_);
return v_res_1261_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2(lean_object* v_00_u03b1_1262_, lean_object* v_constName_1263_, uint8_t v_checkMeta_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_){
_start:
{
return l_Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2___redArg(v_constName_1263_, v_checkMeta_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_);
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2___boxed(lean_object* v_00_u03b1_1272_, lean_object* v_constName_1273_, lean_object* v_checkMeta_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_){
_start:
{
uint8_t v_checkMeta_boxed_1280_; lean_object* v_res_1281_; 
v_checkMeta_boxed_1280_ = lean_unbox(v_checkMeta_1274_);
{
struct lean_results_1 _res = l_Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2(v_00_u03b1_1272_, v_constName_1273_, v_checkMeta_boxed_1280_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_);
v_res_1281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1281_, 0, _res.v0);
}
lean_dec(v___y_1278_);
lean_dec_ref(v___y_1277_);
lean_dec(v___y_1276_);
lean_dec_ref(v___y_1275_);
return v_res_1281_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3(lean_object* v_00_u03b1_1282_, lean_object* v_msg_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3___redArg(v_msg_1283_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3___boxed(lean_object* v_00_u03b1_1291_, lean_object* v_msg_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_){
_start:
{
lean_object* v_res_1298_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_nativeEqTrue_spec__3(v_00_u03b1_1291_, v_msg_1292_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_);
v_res_1298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1298_, 0, _res.v0);
}
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1295_);
lean_dec(v___y_1294_);
lean_dec_ref(v___y_1293_);
return v_res_1298_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4_spec__7(lean_object* v_00_u03b2_1299_){
_start:
{
lean_object* v___x_1300_; 
v___x_1300_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__9, &l_Lean_Meta_nativeEqTrue___lam__0___closed__9_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__9);
return v___x_1300_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4___redArg(){
_start:
{
lean_object* v___x_1302_; 
v___x_1302_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__9, &l_Lean_Meta_nativeEqTrue___lam__0___closed__9_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__9);
return v___x_1302_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4___redArg___boxed(lean_object* v___dummy_1303_){
_start:
{
lean_object* v_res_1304_; 
v_res_1304_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4___redArg();
return v_res_1304_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_nativeEqTrue_spec__4(lean_object* v_00_u03b2_1305_){
_start:
{
lean_object* v___x_1306_; 
v___x_1306_ = lean_obj_once(&l_Lean_Meta_nativeEqTrue___lam__0___closed__9, &l_Lean_Meta_nativeEqTrue___lam__0___closed__9_once, _init_l_Lean_Meta_nativeEqTrue___lam__0___closed__9);
return v___x_1306_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8(lean_object* v_00_u03b1_1307_, lean_object* v_env_1308_, lean_object* v_x_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_){
_start:
{
return l_Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8___redArg(v_env_1308_, v_x_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_);
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8___boxed(lean_object* v_00_u03b1_1317_, lean_object* v_env_1318_, lean_object* v_x_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_){
_start:
{
lean_object* v_res_1325_; 
{
struct lean_results_1 _res = l_Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8(v_00_u03b1_1317_, v_env_1318_, v_x_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_);
v_res_1325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1325_, 0, _res.v0);
}
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
lean_dec(v___y_1321_);
lean_dec_ref(v___y_1320_);
return v_res_1325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getDeclarationRange_x3f___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__16(lean_object* v_stx_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
return l_Lean_Elab_getDeclarationRange_x3f___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__16___redArg(v_stx_1326_, v___y_1329_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getDeclarationRange_x3f___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__16___boxed(lean_object* v_stx_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_){
_start:
{
lean_object* v_res_1340_; 
{
struct lean_results_1 _res = l_Lean_Elab_getDeclarationRange_x3f___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__16(v_stx_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_);
v_res_1340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1340_, 0, _res.v0);
}
lean_dec(v___y_1338_);
lean_dec_ref(v___y_1337_);
lean_dec(v___y_1336_);
lean_dec_ref(v___y_1335_);
lean_dec(v_stx_1334_);
return v_res_1340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__2(lean_object* v_00_u03b1_1341_, lean_object* v_x_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_){
_start:
{
return l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__2___redArg(v_x_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_);
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__2___boxed(lean_object* v_00_u03b1_1350_, lean_object* v_x_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_){
_start:
{
lean_object* v_res_1357_; 
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__2(v_00_u03b1_1350_, v_x_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_);
v_res_1357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1357_, 0, _res.v0);
}
lean_dec(v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
return v_res_1357_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7(lean_object* v_00_u03b1_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_){
_start:
{
return l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7___boxed(lean_object* v_00_u03b1_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_){
_start:
{
lean_object* v_res_1372_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortCommand___at___00__private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3_spec__7(v_00_u03b1_1366_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_);
v_res_1372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1372_, 0, _res.v0);
}
lean_dec(v___y_1370_);
lean_dec_ref(v___y_1369_);
lean_dec(v___y_1368_);
lean_dec_ref(v___y_1367_);
return v_res_1372_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3(lean_object* v_00_u03b1_1373_, lean_object* v_constName_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_){
_start:
{
return l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___redArg(v_constName_1374_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1382_, lean_object* v_constName_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_){
_start:
{
lean_object* v_res_1389_; 
{
struct lean_results_1 _res = l___private_Lean_MonadEnv_0__Lean_throwCompileError___at___00Lean_evalConst___at___00Lean_Meta_nativeEqTrue_spec__2_spec__3(v_00_u03b1_1382_, v_constName_1383_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_);
v_res_1389_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1389_, 0, _res.v0);
}
lean_dec(v___y_1387_);
lean_dec_ref(v___y_1386_);
lean_dec(v___y_1385_);
lean_dec_ref(v___y_1384_);
return v_res_1389_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8_spec__13(lean_object* v_env_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_){
_start:
{
return l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8_spec__13___redArg(v_env_1390_, v___y_1392_, v___y_1394_);
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8_spec__13___boxed(lean_object* v_env_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_){
_start:
{
lean_object* v_res_1404_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Meta_nativeEqTrue_spec__8_spec__13(v_env_1398_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_);
v_res_1404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1404_, 0, _res.v0);
}
lean_dec(v___y_1402_);
lean_dec_ref(v___y_1401_);
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
return v_res_1404_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17(lean_object* v_declName_1405_, lean_object* v_declRanges_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_){
_start:
{
return l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___redArg(v_declName_1405_, v_declRanges_1406_, v___y_1408_, v___y_1410_);
}
}
LEAN_EXPORT lean_object* l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17___boxed(lean_object* v_declName_1414_, lean_object* v_declRanges_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_){
_start:
{
lean_object* v_res_1421_; 
{
struct lean_results_1 _res = l_Lean_addDeclarationRanges___at___00Lean_Elab_addDeclarationRangesFromSyntax___at___00Lean_Meta_nativeEqTrue_spec__10_spec__17(v_declName_1414_, v_declRanges_1415_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_);
v_res_1421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1421_, 0, _res.v0);
}
lean_dec(v___y_1419_);
lean_dec_ref(v___y_1418_);
lean_dec(v___y_1417_);
lean_dec_ref(v___y_1416_);
return v_res_1421_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_CollectLevelParams(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_DeclarationRange(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_Options(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Native(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectLevelParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_DeclarationRange(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Native(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Util_CollectLevelParams(uint8_t builtin);
lean_object* initialize_Lean_Elab_DeclarationRange(uint8_t builtin);
lean_object* initialize_Lean_Compiler_Options(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Native(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_CollectLevelParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_DeclarationRange(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Native(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Native(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Native(builtin);
}
#ifdef __cplusplus
}
#endif
