// Lean compiler output
// Module: Lean.Compiler.LCNF.InferType
// Imports: public import Lean.Compiler.LCNF.PhaseExt public import Lean.Compiler.LCNF.OtherDecl import Init.Omega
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
lean_object* lean_local_ctx_find(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_getBinderName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getPhase___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getDeclAt_x3f(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Decl_instantiateTypeLevelParams___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getOtherDeclType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_LCNF_erasedExpr;
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* lean_expr_instantiate_rev_range(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_LCNF_anyExpr;
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_mkLevelIMax_x27(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Level_normalize(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_expr_abstract(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* lean_expr_abstract_range(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_mkProj(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getPurity___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
uint8_t l_Lean_Expr_isErased(lean_object*);
uint8_t l_Lean_Expr_isAny(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instantiateRevRangeArgs___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t lean_level_is_equiv(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
extern lean_object* l_Lean_Core_instMonadNameGeneratorCoreM;
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_monadNameGeneratorLift___redArg(lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFreshFVarId___redArg(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkFunDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instInhabitedAlt_default__1___redArg();
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_joinTypes(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_isPredicateType(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_getBinderName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_getBinderName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_getType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallFVars_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallFVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_mkForallFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_mkForallFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallFVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallFVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallParams_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallParams_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__1;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__2;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__3;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1;
static const lean_closure_object l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__2_value;
static const lean_closure_object l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__3_value;
static const lean_closure_object l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__4_value;
static const lean_closure_object l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__5_value;
static const lean_closure_object l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__6_value;
static const lean_closure_object l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__7_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__8;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__9;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__10;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_InferType_Pure_inferConstType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "lcErased"};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferConstType___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferConstType___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_InferType_Pure_inferConstType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferConstType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(171, 218, 234, 194, 194, 57, 75, 5)}};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferConstType___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferConstType___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferConstType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferConstType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__2;
static const lean_string_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "String"};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__3_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__3_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__4_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__5;
static const lean_string_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__6_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__6_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__7_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__8;
static const lean_string_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt16"};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__9 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__9_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__9_value),LEAN_SCALAR_PTR_LITERAL(6, 214, 154, 233, 192, 74, 99, 135)}};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__10 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__10_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__11;
static const lean_string_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt32"};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__12 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__12_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__12_value),LEAN_SCALAR_PTR_LITERAL(98, 192, 58, 241, 186, 14, 255, 186)}};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__13 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__13_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__14;
static const lean_string_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt64"};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__15 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__15_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__15_value),LEAN_SCALAR_PTR_LITERAL(58, 113, 45, 150, 103, 228, 0, 41)}};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__16 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__16_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__17;
static const lean_string_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "USize"};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__18 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__18_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__18_value),LEAN_SCALAR_PTR_LITERAL(109, 217, 26, 131, 232, 198, 207, 245)}};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__19 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__19_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__20;
static const lean_string_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ByteArray"};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__21 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__21_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__21_value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__22 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__22_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__23;
static const lean_string_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Float"};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__24 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__24_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__24_value),LEAN_SCALAR_PTR_LITERAL(56, 69, 114, 85, 163, 177, 220, 67)}};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__25 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__25_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__26;
static const lean_string_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Float32"};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__27 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__27_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__27_value),LEAN_SCALAR_PTR_LITERAL(246, 232, 182, 48, 64, 193, 160, 231)}};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__28 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__28_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__29;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_InferType_Pure_inferType_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_InferType_Pure_inferType_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_InferType_Pure_inferForallType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferForallType___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferForallType___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferAppType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferLambdaType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__2_value;
static const lean_string_object l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "Lean.Compiler.LCNF.InferType.Pure.inferType"};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Compiler.LCNF.InferType"};
static const lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_getLevel_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferForallType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferForallType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLambdaType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_getLevel_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferAppType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferArgType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferArgType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "invalid projection"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__0;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__1 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__1_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__2;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__3 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__3_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__4;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__5 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__5_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__6;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__7 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__7_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__8;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__9 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__9_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__10;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__11 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__11_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__12;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__13 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__13_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__14;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__15 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__15_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__16;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__17 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__17_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__18;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__19 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__19_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__20;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__21 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__21_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__22;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferProjType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferProjType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferLetValueType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLetValueType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_inferType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_inferAppType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_inferAppType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_inferAppType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Compiler.LCNF.inferAppType"};
static const lean_object* l_Lean_Compiler_LCNF_inferAppType___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_inferAppType___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_inferAppType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Infer type for impure unimplemented"};
static const lean_object* l_Lean_Compiler_LCNF_inferAppType___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_inferAppType___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_inferAppType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_inferAppType___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_inferAppType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inferAppType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Arg_inferType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Compiler.LCNF.Arg.inferType"};
static const lean_object* l_Lean_Compiler_LCNF_Arg_inferType___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Arg_inferType___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Arg_inferType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Arg_inferType___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Arg_inferType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_LetValue_inferType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Lean.Compiler.LCNF.LetValue.inferType"};
static const lean_object* l_Lean_Compiler_LCNF_LetValue_inferType___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_LetValue_inferType___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_LetValue_inferType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_LetValue_inferType___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetValue_inferType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Code_inferType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Compiler.LCNF.Code.inferType"};
static const lean_object* l_Lean_Compiler_LCNF_Code_inferType___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Code_inferType___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Code_inferType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Code_inferType___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Code_inferType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Code_inferParamType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_inferParamType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_inferType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkAuxLetDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_mkForallParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Compiler.LCNF.mkForallParams"};
static const lean_object* l_Lean_Compiler_LCNF_mkForallParams___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_mkForallParams___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_mkForallParams___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_mkForallParams___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkForallParams(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkForallParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_mkAuxFunDeclAux(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_mkAuxFunDeclAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxFunDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkAuxFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxJpDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkAuxJpDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxJpDecl_x27(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkAuxJpDecl_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__0___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_mkCasesResultType___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_mkCasesResultType___closed__0;
static const lean_string_object l_Lean_Compiler_LCNF_mkCasesResultType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "`Code.bind` failed, empty `cases` found"};
static const lean_object* l_Lean_Compiler_LCNF_mkCasesResultType___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_mkCasesResultType___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_mkCasesResultType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_mkCasesResultType___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkCasesResultType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkCasesResultType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 81, .m_capacity = 81, .m_length = 80, .m_data = "_private.Lean.Compiler.LCNF.InferType.0.Lean.Compiler.LCNF.isErasedCompatible.go"};
static const lean_object* l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isErasedCompatible(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isErasedCompatible___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_isEqv___at___00Lean_Compiler_LCNF_eqvTypes_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_isEqv___at___00Lean_Compiler_LCNF_eqvTypes_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_eqvTypes(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eqvTypes___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_getBinderName(lean_object* v_fvarId_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = lean_local_ctx_find(v_a_2_, v_fvarId_1_);
if (!lean_is_scalar(v___x_8_))
{
lean_object* v_val_11_; lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec(v_fvarId_1_);
v_val_11_ = lean_ctor_get(v___x_8_, 0);
lean_inc(v_val_11_);
lean_dec_ref_known(v___x_8_, 1);
v___x_12_ = l_Lean_LocalDecl_userName(v_val_11_);
lean_dec(v_val_11_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
else
{
return l_Lean_Compiler_LCNF_getBinderName(v_fvarId_1_, v_a_3_, v_a_4_, v_a_5_, v_a_6_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_getBinderName___boxed(lean_object* v_fvarId_14_, lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_a_20_){
_start:
{
lean_object* v_res_21_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_getBinderName(v_fvarId_14_, v_a_15_, v_a_16_, v_a_17_, v_a_18_, v_a_19_);
v_res_21_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_21_, 0, _res.v0);
}
lean_dec(v_a_19_);
lean_dec_ref(v_a_18_);
lean_dec(v_a_17_);
lean_dec_ref(v_a_16_);
lean_dec_ref(v_a_15_);
return v_res_21_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_getType(lean_object* v_fvarId_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_){
_start:
{
lean_object* v___x_29_; 
v___x_29_ = lean_local_ctx_find(v_a_23_, v_fvarId_22_);
if (!lean_is_scalar(v___x_29_))
{
lean_object* v_val_32_; lean_object* v___x_33_; uint8_t v_tag_34_; 
lean_dec(v_fvarId_22_);
v_val_32_ = lean_ctor_get(v___x_29_, 0);
lean_inc(v_val_32_);
lean_dec_ref_known(v___x_29_, 1);
v___x_33_ = l_Lean_LocalDecl_type(v_val_32_);
lean_dec(v_val_32_);
v_tag_34_ = 0;
struct lean_results_1 _res = {v___x_33_, v_tag_34_};
return _res;
}
else
{
return l_Lean_Compiler_LCNF_getType(v_fvarId_22_, v_a_24_, v_a_25_, v_a_26_, v_a_27_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_getType___boxed(lean_object* v_fvarId_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_){
_start:
{
lean_object* v_res_42_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_getType(v_fvarId_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_, v_a_40_);
v_res_42_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_42_, 0, _res.v0);
}
lean_dec(v_a_40_);
lean_dec_ref(v_a_39_);
lean_dec(v_a_38_);
lean_dec_ref(v_a_37_);
lean_dec_ref(v_a_36_);
return v_res_42_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallFVars_spec__0___redArg(lean_object* v_xs_43_, lean_object* v_i_44_, lean_object* v_a_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_){
_start:
{
lean_object* v_zero_52_; uint8_t v_isZero_53_; 
v_zero_52_ = lean_unsigned_to_nat(0u);
v_isZero_53_ = lean_nat_dec_eq(v_i_44_, v_zero_52_);
if (v_isZero_53_ == 1)
{
uint8_t v_tag_54_; 
lean_dec(v_i_44_);
v_tag_54_ = 0;
struct lean_results_1 _res = {v_a_45_, v_tag_54_};
return _res;
}
else
{
lean_object* v_one_55_; lean_object* v_n_56_; lean_object* v_x_57_; lean_object* v___x_58_; lean_object* v___y_59_; uint8_t v___y_60_; 
v_one_55_ = lean_unsigned_to_nat(1u);
v_n_56_ = lean_nat_sub(v_i_44_, v_one_55_);
lean_dec(v_i_44_);
v_x_57_ = lean_array_fget_borrowed(v_xs_43_, v_n_56_);
v___x_58_ = l_Lean_Expr_fvarId_x21(v_x_57_);
lean_inc(v___x_58_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_getBinderName(v___x_58_, v___y_46_, v___y_47_, v___y_48_, v___y_49_, v___y_50_);
v___y_59_ = _res.v0;
v___y_60_ = _res.v1;
}
if (v___y_60_ == 0)
{
lean_object* v___y_61_; uint8_t v___y_62_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_getType(v___x_58_, v___y_46_, v___y_47_, v___y_48_, v___y_49_, v___y_50_);
v___y_61_ = _res.v0;
v___y_62_ = _res.v1;
}
if (v___y_62_ == 0)
{
lean_object* v___x_63_; uint8_t v___x_64_; lean_object* v___x_65_; 
v___x_63_ = lean_expr_abstract_range(v___y_61_, v_n_56_, v_xs_43_);
lean_dec(v___y_61_);
v___x_64_ = 0;
v___x_65_ = l_Lean_Expr_forallE___override(v___y_59_, v___x_63_, v_a_45_, v___x_64_);
v_i_44_ = v_n_56_;
v_a_45_ = v___x_65_;
goto _start;
}
else
{
lean_dec(v___y_59_);
lean_dec(v_n_56_);
lean_dec_ref(v_a_45_);
struct lean_results_1 _res = {v___y_61_, v___y_62_};
return _res;
}
}
else
{
uint8_t v_tag_68_; 
lean_dec(v___x_58_);
lean_dec(v_n_56_);
lean_dec_ref(v_a_45_);
v_tag_68_ = 1;
struct lean_results_1 _res = {v___y_59_, v_tag_68_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallFVars_spec__0___redArg___boxed(lean_object* v_xs_69_, lean_object* v_i_70_, lean_object* v_a_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_){
_start:
{
lean_object* v_res_78_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallFVars_spec__0___redArg(v_xs_69_, v_i_70_, v_a_71_, v___y_72_, v___y_73_, v___y_74_, v___y_75_, v___y_76_);
v_res_78_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_78_, 0, _res.v0);
}
lean_dec(v___y_76_);
lean_dec_ref(v___y_75_);
lean_dec(v___y_74_);
lean_dec_ref(v___y_73_);
lean_dec_ref(v___y_72_);
lean_dec_ref(v_xs_69_);
return v_res_78_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_mkForallFVars(lean_object* v_xs_79_, lean_object* v_type_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_){
_start:
{
lean_object* v_b_87_; lean_object* v___x_88_; 
v_b_87_ = lean_expr_abstract(v_type_80_, v_xs_79_);
v___x_88_ = lean_array_get_size(v_xs_79_);
return l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallFVars_spec__0___redArg(v_xs_79_, v___x_88_, v_b_87_, v_a_81_, v_a_82_, v_a_83_, v_a_84_, v_a_85_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_mkForallFVars___boxed(lean_object* v_xs_91_, lean_object* v_type_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
lean_object* v_res_99_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_mkForallFVars(v_xs_91_, v_type_92_, v_a_93_, v_a_94_, v_a_95_, v_a_96_, v_a_97_);
v_res_99_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_99_, 0, _res.v0);
}
lean_dec(v_a_97_);
lean_dec_ref(v_a_96_);
lean_dec(v_a_95_);
lean_dec_ref(v_a_94_);
lean_dec_ref(v_a_93_);
lean_dec_ref(v_type_92_);
lean_dec_ref(v_xs_91_);
return v_res_99_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallFVars_spec__0(lean_object* v_xs_100_, lean_object* v_n_101_, lean_object* v_i_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_){
_start:
{
return l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallFVars_spec__0___redArg(v_xs_100_, v_i_102_, v_a_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallFVars_spec__0___boxed(lean_object* v_xs_113_, lean_object* v_n_114_, lean_object* v_i_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_){
_start:
{
lean_object* v_res_124_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_foldRevM_loop___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallFVars_spec__0(v_xs_113_, v_n_114_, v_i_115_, v_a_116_, v_a_117_, v___y_118_, v___y_119_, v___y_120_, v___y_121_, v___y_122_);
v_res_124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_124_, 0, _res.v0);
}
lean_dec(v___y_122_);
lean_dec_ref(v___y_121_);
lean_dec(v___y_120_);
lean_dec_ref(v___y_119_);
lean_dec_ref(v___y_118_);
lean_dec(v_n_114_);
lean_dec_ref(v_xs_113_);
return v_res_124_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallParams_spec__0(size_t v_sz_125_, size_t v_i_126_, lean_object* v_bs_127_){
_start:
{
uint8_t v___x_128_; 
v___x_128_ = lean_usize_dec_lt(v_i_126_, v_sz_125_);
if (v___x_128_ == 0)
{
return v_bs_127_;
}
else
{
lean_object* v_v_129_; lean_object* v_fvarId_130_; lean_object* v___x_131_; lean_object* v_bs_x27_132_; lean_object* v___x_133_; size_t v___x_134_; size_t v___x_135_; lean_object* v___x_136_; 
v_v_129_ = lean_array_uget_borrowed(v_bs_127_, v_i_126_);
v_fvarId_130_ = lean_ctor_get(v_v_129_, 0);
lean_inc(v_fvarId_130_);
v___x_131_ = lean_unsigned_to_nat(0u);
v_bs_x27_132_ = lean_array_uset(v_bs_127_, v_i_126_, v___x_131_);
v___x_133_ = l_Lean_Expr_fvar___override(v_fvarId_130_);
v___x_134_ = ((size_t)1ULL);
v___x_135_ = lean_usize_add(v_i_126_, v___x_134_);
v___x_136_ = lean_array_uset(v_bs_x27_132_, v_i_126_, v___x_133_);
v_i_126_ = v___x_135_;
v_bs_127_ = v___x_136_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallParams_spec__0___boxed(lean_object* v_sz_138_, lean_object* v_i_139_, lean_object* v_bs_140_){
_start:
{
size_t v_sz_boxed_141_; size_t v_i_boxed_142_; lean_object* v_res_143_; 
v_sz_boxed_141_ = lean_unbox_usize(v_sz_138_);
lean_dec(v_sz_138_);
v_i_boxed_142_ = lean_unbox_usize(v_i_139_);
lean_dec(v_i_139_);
v_res_143_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallParams_spec__0(v_sz_boxed_141_, v_i_boxed_142_, v_bs_140_);
return v_res_143_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__0(void){
_start:
{
lean_object* v___x_144_; 
v___x_144_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_144_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__1(void){
_start:
{
lean_object* v___x_145_; lean_object* v___x_146_; 
v___x_145_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__0, &l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__0);
v___x_146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_146_, 0, v___x_145_);
return v___x_146_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__2(void){
_start:
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; 
v___x_147_ = lean_unsigned_to_nat(32u);
v___x_148_ = lean_mk_empty_array_with_capacity(v___x_147_);
v___x_149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_149_, 0, v___x_148_);
return v___x_149_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__3(void){
_start:
{
size_t v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_150_ = ((size_t)5ULL);
v___x_151_ = lean_unsigned_to_nat(0u);
v___x_152_ = lean_unsigned_to_nat(32u);
v___x_153_ = lean_mk_empty_array_with_capacity(v___x_152_);
v___x_154_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__2, &l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__2_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__2);
v___x_155_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_155_, 0, v___x_154_);
lean_ctor_set(v___x_155_, 1, v___x_153_);
lean_ctor_set(v___x_155_, 2, v___x_151_);
lean_ctor_set(v___x_155_, 3, v___x_151_);
lean_ctor_set_usize(v___x_155_, 4, v___x_150_);
return v___x_155_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4(void){
_start:
{
lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_156_ = lean_box(1);
v___x_157_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__3, &l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__3);
v___x_158_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__1, &l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__1);
v___x_159_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_159_, 0, v___x_158_);
lean_ctor_set(v___x_159_, 1, v___x_157_);
lean_ctor_set(v___x_159_, 2, v___x_156_);
return v___x_159_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg(lean_object* v_params_160_, lean_object* v_type_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_){
_start:
{
size_t v_sz_167_; size_t v___x_168_; lean_object* v_xs_169_; lean_object* v___x_170_; lean_object* v___y_171_; uint8_t v___y_172_; 
v_sz_167_ = lean_array_size(v_params_160_);
v___x_168_ = ((size_t)0ULL);
v_xs_169_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallParams_spec__0(v_sz_167_, v___x_168_, v_params_160_);
v___x_170_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4, &l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_mkForallFVars(v_xs_169_, v_type_161_, v___x_170_, v_a_162_, v_a_163_, v_a_164_, v_a_165_);
v___y_171_ = _res.v0;
v___y_172_ = _res.v1;
}
lean_dec_ref(v_xs_169_);
struct lean_results_1 _res = {v___y_171_, v___y_172_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___boxed(lean_object* v_params_173_, lean_object* v_type_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_){
_start:
{
lean_object* v_res_180_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg(v_params_173_, v_type_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_);
v_res_180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_180_, 0, _res.v0);
}
lean_dec(v_a_178_);
lean_dec_ref(v_a_177_);
lean_dec(v_a_176_);
lean_dec_ref(v_a_175_);
lean_dec_ref(v_type_174_);
return v_res_180_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams(lean_object* v_params_181_, lean_object* v_type_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_){
_start:
{
return l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg(v_params_181_, v_type_182_, v_a_184_, v_a_185_, v_a_186_, v_a_187_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___boxed(lean_object* v_params_191_, lean_object* v_type_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_){
_start:
{
lean_object* v_res_199_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams(v_params_191_, v_type_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_);
v_res_199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_199_, 0, _res.v0);
}
lean_dec(v_a_197_);
lean_dec_ref(v_a_196_);
lean_dec(v_a_195_);
lean_dec_ref(v_a_194_);
lean_dec_ref(v_a_193_);
lean_dec_ref(v_type_192_);
return v_res_199_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__0(void){
_start:
{
lean_object* v___x_200_; 
v___x_200_ = l_instMonadEIO___redArg();
return v___x_200_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1(void){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_201_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__0, &l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__0);
v___x_202_ = l_StateRefT_x27_instMonad___redArg(v___x_201_);
return v___x_202_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__8(void){
_start:
{
lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_209_ = l_Lean_Core_instMonadNameGeneratorCoreM;
v___x_210_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__7));
v___x_211_ = l_Lean_monadNameGeneratorLift___redArg(v___x_210_, v___x_209_);
return v___x_211_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__9(void){
_start:
{
lean_object* v___x_212_; lean_object* v___f_213_; lean_object* v___x_214_; 
v___x_212_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__8, &l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__8_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__8);
v___f_213_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__6));
v___x_214_ = l_Lean_monadNameGeneratorLift___redArg(v___f_213_, v___x_212_);
return v___x_214_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__10(void){
_start:
{
lean_object* v___x_215_; lean_object* v___f_216_; lean_object* v___x_217_; 
v___x_215_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__9, &l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__9_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__9);
v___f_216_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__6));
v___x_217_ = l_Lean_monadNameGeneratorLift___redArg(v___f_216_, v___x_215_);
return v___x_217_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg(lean_object* v_binderName_218_, lean_object* v_type_219_, uint8_t v_binderInfo_220_, lean_object* v_k_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_){
_start:
{
lean_object* v___x_228_; lean_object* v_toApplicative_229_; lean_object* v_toFunctor_230_; lean_object* v_toSeq_231_; lean_object* v_toSeqLeft_232_; lean_object* v_toSeqRight_233_; lean_object* v___f_234_; lean_object* v___f_235_; lean_object* v___f_236_; lean_object* v___f_237_; lean_object* v___x_238_; lean_object* v___f_239_; lean_object* v___f_240_; lean_object* v___f_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v_toApplicative_245_; lean_object* v___x_247_; uint8_t v_isShared_248_; uint8_t v_isSharedCheck_283_; 
v___x_228_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1, &l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1);
v_toApplicative_229_ = lean_ctor_get(v___x_228_, 0);
v_toFunctor_230_ = lean_ctor_get(v_toApplicative_229_, 0);
v_toSeq_231_ = lean_ctor_get(v_toApplicative_229_, 2);
v_toSeqLeft_232_ = lean_ctor_get(v_toApplicative_229_, 3);
v_toSeqRight_233_ = lean_ctor_get(v_toApplicative_229_, 4);
v___f_234_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__2));
v___f_235_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_230_, 2);
v___f_236_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_236_, 0, v_toFunctor_230_);
v___f_237_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_237_, 0, v_toFunctor_230_);
v___x_238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_238_, 0, v___f_236_);
lean_ctor_set(v___x_238_, 1, v___f_237_);
lean_inc(v_toSeqRight_233_);
v___f_239_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_239_, 0, v_toSeqRight_233_);
lean_inc(v_toSeqLeft_232_);
v___f_240_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_240_, 0, v_toSeqLeft_232_);
lean_inc(v_toSeq_231_);
v___f_241_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_241_, 0, v_toSeq_231_);
v___x_242_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_242_, 0, v___x_238_);
lean_ctor_set(v___x_242_, 1, v___f_234_);
lean_ctor_set(v___x_242_, 2, v___f_241_);
lean_ctor_set(v___x_242_, 3, v___f_240_);
lean_ctor_set(v___x_242_, 4, v___f_239_);
v___x_243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_243_, 0, v___x_242_);
lean_ctor_set(v___x_243_, 1, v___f_235_);
v___x_244_ = l_StateRefT_x27_instMonad___redArg(v___x_243_);
v_toApplicative_245_ = lean_ctor_get(v___x_244_, 0);
v_isSharedCheck_283_ = !lean_is_exclusive(v___x_244_);
if (v_isSharedCheck_283_ == 0)
{
lean_object* v_unused_284_; 
v_unused_284_ = lean_ctor_get(v___x_244_, 1);
lean_dec(v_unused_284_);
v___x_247_ = v___x_244_;
v_isShared_248_ = v_isSharedCheck_283_;
goto v_resetjp_246_;
}
else
{
lean_inc(v_toApplicative_245_);
lean_dec(v___x_244_);
v___x_247_ = lean_box(0);
v_isShared_248_ = v_isSharedCheck_283_;
goto v_resetjp_246_;
}
v_resetjp_246_:
{
lean_object* v_toFunctor_249_; lean_object* v_toSeq_250_; lean_object* v_toSeqLeft_251_; lean_object* v_toSeqRight_252_; lean_object* v___x_254_; uint8_t v_isShared_255_; uint8_t v_isSharedCheck_281_; 
v_toFunctor_249_ = lean_ctor_get(v_toApplicative_245_, 0);
v_toSeq_250_ = lean_ctor_get(v_toApplicative_245_, 2);
v_toSeqLeft_251_ = lean_ctor_get(v_toApplicative_245_, 3);
v_toSeqRight_252_ = lean_ctor_get(v_toApplicative_245_, 4);
v_isSharedCheck_281_ = !lean_is_exclusive(v_toApplicative_245_);
if (v_isSharedCheck_281_ == 0)
{
lean_object* v_unused_282_; 
v_unused_282_ = lean_ctor_get(v_toApplicative_245_, 1);
lean_dec(v_unused_282_);
v___x_254_ = v_toApplicative_245_;
v_isShared_255_ = v_isSharedCheck_281_;
goto v_resetjp_253_;
}
else
{
lean_inc(v_toSeqRight_252_);
lean_inc(v_toSeqLeft_251_);
lean_inc(v_toSeq_250_);
lean_inc(v_toFunctor_249_);
lean_dec(v_toApplicative_245_);
v___x_254_ = lean_box(0);
v_isShared_255_ = v_isSharedCheck_281_;
goto v_resetjp_253_;
}
v_resetjp_253_:
{
lean_object* v___f_256_; lean_object* v___f_257_; lean_object* v___f_258_; lean_object* v___f_259_; lean_object* v___x_260_; lean_object* v___f_261_; lean_object* v___f_262_; lean_object* v___f_263_; lean_object* v___x_265_; 
v___f_256_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__4));
v___f_257_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__5));
lean_inc_ref(v_toFunctor_249_);
v___f_258_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_258_, 0, v_toFunctor_249_);
v___f_259_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_259_, 0, v_toFunctor_249_);
v___x_260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_260_, 0, v___f_258_);
lean_ctor_set(v___x_260_, 1, v___f_259_);
v___f_261_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_261_, 0, v_toSeqRight_252_);
v___f_262_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_262_, 0, v_toSeqLeft_251_);
v___f_263_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_263_, 0, v_toSeq_250_);
if (v_isShared_255_ == 0)
{
lean_ctor_set(v___x_254_, 4, v___f_261_);
lean_ctor_set(v___x_254_, 3, v___f_262_);
lean_ctor_set(v___x_254_, 2, v___f_263_);
lean_ctor_set(v___x_254_, 1, v___f_256_);
lean_ctor_set(v___x_254_, 0, v___x_260_);
v___x_265_ = v___x_254_;
goto v_reusejp_264_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v___x_260_);
lean_ctor_set(v_reuseFailAlloc_280_, 1, v___f_256_);
lean_ctor_set(v_reuseFailAlloc_280_, 2, v___f_263_);
lean_ctor_set(v_reuseFailAlloc_280_, 3, v___f_262_);
lean_ctor_set(v_reuseFailAlloc_280_, 4, v___f_261_);
v___x_265_ = v_reuseFailAlloc_280_;
goto v_reusejp_264_;
}
v_reusejp_264_:
{
lean_object* v___x_267_; 
if (v_isShared_248_ == 0)
{
lean_ctor_set(v___x_247_, 1, v___f_257_);
lean_ctor_set(v___x_247_, 0, v___x_265_);
v___x_267_ = v___x_247_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v___x_265_);
lean_ctor_set(v_reuseFailAlloc_279_, 1, v___f_257_);
v___x_267_ = v_reuseFailAlloc_279_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_179__overap_270_; lean_object* v___x_271_; 
v___x_268_ = l_ReaderT_instMonad___redArg(v___x_267_);
v___x_269_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__10, &l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__10_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__10);
v___x_179__overap_270_ = l_Lean_mkFreshFVarId___redArg(v___x_268_, v___x_269_);
lean_inc(v_a_226_);
lean_inc_ref(v_a_225_);
lean_inc(v_a_224_);
lean_inc_ref(v_a_223_);
lean_inc_ref(v_a_222_);
v___x_271_ = lean_apply_6(v___x_179__overap_270_, v_a_222_, v_a_223_, v_a_224_, v_a_225_, v_a_226_, lean_box(0));
if (lean_obj_tag(v___x_271_) == 0)
{
lean_object* v_a_272_; lean_object* v___x_273_; uint8_t v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
v_a_272_ = lean_ctor_get(v___x_271_, 0);
lean_inc_n(v_a_272_, 2);
lean_dec_ref_known(v___x_271_, 1);
v___x_273_ = l_Lean_Expr_fvar___override(v_a_272_);
v___x_274_ = 0;
lean_inc_ref(v_a_222_);
v___x_275_ = l_Lean_LocalContext_mkLocalDecl(v_a_222_, v_a_272_, v_binderName_218_, v_type_219_, v_binderInfo_220_, v___x_274_);
lean_inc(v_a_226_);
lean_inc_ref(v_a_225_);
lean_inc(v_a_224_);
lean_inc_ref(v_a_223_);
v___x_276_ = lean_apply_7(v_k_221_, v___x_273_, v___x_275_, v_a_223_, v_a_224_, v_a_225_, v_a_226_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_276_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_276_);
lean_dec_ref(v___x_276_);
return _res;
}
else
{
lean_object* v_a_277_; uint8_t v_tag_278_; 
lean_dec_ref(v_k_221_);
lean_dec_ref(v_type_219_);
lean_dec(v_binderName_218_);
v_a_277_ = lean_ctor_get(v___x_271_, 0);
lean_inc(v_a_277_);
lean_dec_ref_known(v___x_271_, 1);
v_tag_278_ = 1;
struct lean_results_1 _res = {v_a_277_, v_tag_278_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___boxed(lean_object* v_binderName_285_, lean_object* v_type_286_, lean_object* v_binderInfo_287_, lean_object* v_k_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_){
_start:
{
uint8_t v_binderInfo_boxed_295_; lean_object* v_res_296_; 
v_binderInfo_boxed_295_ = lean_unbox(v_binderInfo_287_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg(v_binderName_285_, v_type_286_, v_binderInfo_boxed_295_, v_k_288_, v_a_289_, v_a_290_, v_a_291_, v_a_292_, v_a_293_);
v_res_296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_296_, 0, _res.v0);
}
lean_dec(v_a_293_);
lean_dec_ref(v_a_292_);
lean_dec(v_a_291_);
lean_dec_ref(v_a_290_);
lean_dec_ref(v_a_289_);
return v_res_296_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl(lean_object* v_00_u03b1_297_, lean_object* v_binderName_298_, lean_object* v_type_299_, uint8_t v_binderInfo_300_, lean_object* v_k_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_){
_start:
{
lean_object* v___x_308_; lean_object* v_toApplicative_309_; lean_object* v_toFunctor_310_; lean_object* v_toSeq_311_; lean_object* v_toSeqLeft_312_; lean_object* v_toSeqRight_313_; lean_object* v___f_314_; lean_object* v___f_315_; lean_object* v___f_316_; lean_object* v___f_317_; lean_object* v___x_318_; lean_object* v___f_319_; lean_object* v___f_320_; lean_object* v___f_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v_toApplicative_325_; lean_object* v___x_327_; uint8_t v_isShared_328_; uint8_t v_isSharedCheck_363_; 
v___x_308_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1, &l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1);
v_toApplicative_309_ = lean_ctor_get(v___x_308_, 0);
v_toFunctor_310_ = lean_ctor_get(v_toApplicative_309_, 0);
v_toSeq_311_ = lean_ctor_get(v_toApplicative_309_, 2);
v_toSeqLeft_312_ = lean_ctor_get(v_toApplicative_309_, 3);
v_toSeqRight_313_ = lean_ctor_get(v_toApplicative_309_, 4);
v___f_314_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__2));
v___f_315_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_310_, 2);
v___f_316_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_316_, 0, v_toFunctor_310_);
v___f_317_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_317_, 0, v_toFunctor_310_);
v___x_318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_318_, 0, v___f_316_);
lean_ctor_set(v___x_318_, 1, v___f_317_);
lean_inc(v_toSeqRight_313_);
v___f_319_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_319_, 0, v_toSeqRight_313_);
lean_inc(v_toSeqLeft_312_);
v___f_320_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_320_, 0, v_toSeqLeft_312_);
lean_inc(v_toSeq_311_);
v___f_321_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_321_, 0, v_toSeq_311_);
v___x_322_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_322_, 0, v___x_318_);
lean_ctor_set(v___x_322_, 1, v___f_314_);
lean_ctor_set(v___x_322_, 2, v___f_321_);
lean_ctor_set(v___x_322_, 3, v___f_320_);
lean_ctor_set(v___x_322_, 4, v___f_319_);
v___x_323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_323_, 0, v___x_322_);
lean_ctor_set(v___x_323_, 1, v___f_315_);
v___x_324_ = l_StateRefT_x27_instMonad___redArg(v___x_323_);
v_toApplicative_325_ = lean_ctor_get(v___x_324_, 0);
v_isSharedCheck_363_ = !lean_is_exclusive(v___x_324_);
if (v_isSharedCheck_363_ == 0)
{
lean_object* v_unused_364_; 
v_unused_364_ = lean_ctor_get(v___x_324_, 1);
lean_dec(v_unused_364_);
v___x_327_ = v___x_324_;
v_isShared_328_ = v_isSharedCheck_363_;
goto v_resetjp_326_;
}
else
{
lean_inc(v_toApplicative_325_);
lean_dec(v___x_324_);
v___x_327_ = lean_box(0);
v_isShared_328_ = v_isSharedCheck_363_;
goto v_resetjp_326_;
}
v_resetjp_326_:
{
lean_object* v_toFunctor_329_; lean_object* v_toSeq_330_; lean_object* v_toSeqLeft_331_; lean_object* v_toSeqRight_332_; lean_object* v___x_334_; uint8_t v_isShared_335_; uint8_t v_isSharedCheck_361_; 
v_toFunctor_329_ = lean_ctor_get(v_toApplicative_325_, 0);
v_toSeq_330_ = lean_ctor_get(v_toApplicative_325_, 2);
v_toSeqLeft_331_ = lean_ctor_get(v_toApplicative_325_, 3);
v_toSeqRight_332_ = lean_ctor_get(v_toApplicative_325_, 4);
v_isSharedCheck_361_ = !lean_is_exclusive(v_toApplicative_325_);
if (v_isSharedCheck_361_ == 0)
{
lean_object* v_unused_362_; 
v_unused_362_ = lean_ctor_get(v_toApplicative_325_, 1);
lean_dec(v_unused_362_);
v___x_334_ = v_toApplicative_325_;
v_isShared_335_ = v_isSharedCheck_361_;
goto v_resetjp_333_;
}
else
{
lean_inc(v_toSeqRight_332_);
lean_inc(v_toSeqLeft_331_);
lean_inc(v_toSeq_330_);
lean_inc(v_toFunctor_329_);
lean_dec(v_toApplicative_325_);
v___x_334_ = lean_box(0);
v_isShared_335_ = v_isSharedCheck_361_;
goto v_resetjp_333_;
}
v_resetjp_333_:
{
lean_object* v___f_336_; lean_object* v___f_337_; lean_object* v___f_338_; lean_object* v___f_339_; lean_object* v___x_340_; lean_object* v___f_341_; lean_object* v___f_342_; lean_object* v___f_343_; lean_object* v___x_345_; 
v___f_336_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__4));
v___f_337_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__5));
lean_inc_ref(v_toFunctor_329_);
v___f_338_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_338_, 0, v_toFunctor_329_);
v___f_339_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_339_, 0, v_toFunctor_329_);
v___x_340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_340_, 0, v___f_338_);
lean_ctor_set(v___x_340_, 1, v___f_339_);
v___f_341_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_341_, 0, v_toSeqRight_332_);
v___f_342_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_342_, 0, v_toSeqLeft_331_);
v___f_343_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_343_, 0, v_toSeq_330_);
if (v_isShared_335_ == 0)
{
lean_ctor_set(v___x_334_, 4, v___f_341_);
lean_ctor_set(v___x_334_, 3, v___f_342_);
lean_ctor_set(v___x_334_, 2, v___f_343_);
lean_ctor_set(v___x_334_, 1, v___f_336_);
lean_ctor_set(v___x_334_, 0, v___x_340_);
v___x_345_ = v___x_334_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_360_, 1, v___f_336_);
lean_ctor_set(v_reuseFailAlloc_360_, 2, v___f_343_);
lean_ctor_set(v_reuseFailAlloc_360_, 3, v___f_342_);
lean_ctor_set(v_reuseFailAlloc_360_, 4, v___f_341_);
v___x_345_ = v_reuseFailAlloc_360_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
lean_object* v___x_347_; 
if (v_isShared_328_ == 0)
{
lean_ctor_set(v___x_327_, 1, v___f_337_);
lean_ctor_set(v___x_327_, 0, v___x_345_);
v___x_347_ = v___x_327_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v___x_345_);
lean_ctor_set(v_reuseFailAlloc_359_, 1, v___f_337_);
v___x_347_ = v_reuseFailAlloc_359_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_213__overap_350_; lean_object* v___x_351_; 
v___x_348_ = l_ReaderT_instMonad___redArg(v___x_347_);
v___x_349_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__10, &l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__10_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__10);
v___x_213__overap_350_ = l_Lean_mkFreshFVarId___redArg(v___x_348_, v___x_349_);
lean_inc(v_a_306_);
lean_inc_ref(v_a_305_);
lean_inc(v_a_304_);
lean_inc_ref(v_a_303_);
lean_inc_ref(v_a_302_);
v___x_351_ = lean_apply_6(v___x_213__overap_350_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_, lean_box(0));
if (lean_obj_tag(v___x_351_) == 0)
{
lean_object* v_a_352_; lean_object* v___x_353_; uint8_t v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; 
v_a_352_ = lean_ctor_get(v___x_351_, 0);
lean_inc_n(v_a_352_, 2);
lean_dec_ref_known(v___x_351_, 1);
v___x_353_ = l_Lean_Expr_fvar___override(v_a_352_);
v___x_354_ = 0;
lean_inc_ref(v_a_302_);
v___x_355_ = l_Lean_LocalContext_mkLocalDecl(v_a_302_, v_a_352_, v_binderName_298_, v_type_299_, v_binderInfo_300_, v___x_354_);
lean_inc(v_a_306_);
lean_inc_ref(v_a_305_);
lean_inc(v_a_304_);
lean_inc_ref(v_a_303_);
v___x_356_ = lean_apply_7(v_k_301_, v___x_353_, v___x_355_, v_a_303_, v_a_304_, v_a_305_, v_a_306_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_356_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_356_);
lean_dec_ref(v___x_356_);
return _res;
}
else
{
lean_object* v_a_357_; uint8_t v_tag_358_; 
lean_dec_ref(v_k_301_);
lean_dec_ref(v_type_299_);
lean_dec(v_binderName_298_);
v_a_357_ = lean_ctor_get(v___x_351_, 0);
lean_inc(v_a_357_);
lean_dec_ref_known(v___x_351_, 1);
v_tag_358_ = 1;
struct lean_results_1 _res = {v_a_357_, v_tag_358_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___boxed(lean_object* v_00_u03b1_365_, lean_object* v_binderName_366_, lean_object* v_type_367_, lean_object* v_binderInfo_368_, lean_object* v_k_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_){
_start:
{
uint8_t v_binderInfo_boxed_376_; lean_object* v_res_377_; 
v_binderInfo_boxed_376_ = lean_unbox(v_binderInfo_368_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl(v_00_u03b1_365_, v_binderName_366_, v_type_367_, v_binderInfo_boxed_376_, v_k_369_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_);
v_res_377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_377_, 0, _res.v0);
}
lean_dec(v_a_374_);
lean_dec_ref(v_a_373_);
lean_dec(v_a_372_);
lean_dec_ref(v_a_371_);
lean_dec_ref(v_a_370_);
return v_res_377_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferConstType(lean_object* v_declName_381_, lean_object* v_us_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_){
_start:
{
lean_object* v___x_388_; uint8_t v___x_389_; 
v___x_388_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferConstType___closed__1));
v___x_389_ = lean_name_eq(v_declName_381_, v___x_388_);
if (v___x_389_ == 0)
{
lean_object* v___y_390_; uint8_t v___y_391_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_383_);
v___y_390_ = _res.v0;
v___y_391_ = _res.v1;
}
if (v___y_391_ == 0)
{
uint8_t v___x_392_; lean_object* v___y_393_; uint8_t v___y_394_; 
v___x_392_ = lean_unbox(v___y_390_);
lean_dec(v___y_390_);
lean_inc(v_declName_381_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getDeclAt_x3f(v_declName_381_, v___x_392_, v_a_385_, v_a_386_);
v___y_393_ = _res.v0;
v___y_394_ = _res.v1;
}
if (v___y_394_ == 0)
{
if (lean_obj_tag(v___y_393_) == 1)
{
lean_object* v_val_395_; lean_object* v___x_396_; uint8_t v_tag_397_; 
lean_dec(v_declName_381_);
v_val_395_ = lean_ctor_get(v___y_393_, 0);
lean_inc(v_val_395_);
lean_dec_ref_known(v___y_393_, 1);
v___x_396_ = l_Lean_Compiler_LCNF_Decl_instantiateTypeLevelParams___redArg(v_val_395_, v_us_382_);
v_tag_397_ = 0;
struct lean_results_1 _res = {v___x_396_, v_tag_397_};
return _res;
}
else
{
lean_dec(v___y_393_);
return l_Lean_Compiler_LCNF_getOtherDeclType(v_declName_381_, v_us_382_, v_a_383_, v_a_384_, v_a_385_, v_a_386_);
}
}
else
{
uint8_t v_tag_400_; 
lean_dec(v_declName_381_);
v_tag_400_ = 1;
struct lean_results_1 _res = {v___y_393_, v_tag_400_};
return _res;
}
}
else
{
uint8_t v_tag_401_; 
lean_dec(v_declName_381_);
v_tag_401_ = 1;
struct lean_results_1 _res = {v___y_390_, v_tag_401_};
return _res;
}
}
else
{
lean_object* v___x_402_; uint8_t v_tag_403_; 
lean_dec(v_declName_381_);
v___x_402_ = l_Lean_Compiler_LCNF_erasedExpr;
v_tag_403_ = 0;
struct lean_results_1 _res = {v___x_402_, v_tag_403_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferConstType___boxed(lean_object* v_declName_404_, lean_object* v_us_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_){
_start:
{
lean_object* v_res_411_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferConstType(v_declName_404_, v_us_405_, v_a_406_, v_a_407_, v_a_408_, v_a_409_);
v_res_411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_411_, 0, _res.v0);
}
lean_dec(v_a_409_);
lean_dec_ref(v_a_408_);
lean_dec(v_a_407_);
lean_dec_ref(v_a_406_);
lean_dec(v_us_405_);
return v_res_411_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__2(void){
_start:
{
lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; 
v___x_415_ = lean_box(0);
v___x_416_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__1));
v___x_417_ = l_Lean_mkConst(v___x_416_, v___x_415_);
return v___x_417_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__5(void){
_start:
{
lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_421_ = lean_box(0);
v___x_422_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__4));
v___x_423_ = l_Lean_mkConst(v___x_422_, v___x_421_);
return v___x_423_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__8(void){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_427_ = lean_box(0);
v___x_428_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__7));
v___x_429_ = l_Lean_mkConst(v___x_428_, v___x_427_);
return v___x_429_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__11(void){
_start:
{
lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; 
v___x_433_ = lean_box(0);
v___x_434_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__10));
v___x_435_ = l_Lean_mkConst(v___x_434_, v___x_433_);
return v___x_435_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__14(void){
_start:
{
lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; 
v___x_439_ = lean_box(0);
v___x_440_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__13));
v___x_441_ = l_Lean_mkConst(v___x_440_, v___x_439_);
return v___x_441_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__17(void){
_start:
{
lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_445_ = lean_box(0);
v___x_446_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__16));
v___x_447_ = l_Lean_mkConst(v___x_446_, v___x_445_);
return v___x_447_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__20(void){
_start:
{
lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; 
v___x_451_ = lean_box(0);
v___x_452_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__19));
v___x_453_ = l_Lean_mkConst(v___x_452_, v___x_451_);
return v___x_453_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__23(void){
_start:
{
lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
v___x_457_ = lean_box(0);
v___x_458_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__22));
v___x_459_ = l_Lean_mkConst(v___x_458_, v___x_457_);
return v___x_459_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__26(void){
_start:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_463_ = lean_box(0);
v___x_464_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__25));
v___x_465_ = l_Lean_mkConst(v___x_464_, v___x_463_);
return v___x_465_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__29(void){
_start:
{
lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; 
v___x_469_ = lean_box(0);
v___x_470_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__28));
v___x_471_ = l_Lean_mkConst(v___x_470_, v___x_469_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType(lean_object* v_value_472_){
_start:
{
switch(lean_ptr_tag(v_value_472_))
{
case 0:
{
lean_object* v___x_473_; 
v___x_473_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__2, &l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__2_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__2);
return v___x_473_;
}
case 1:
{
lean_object* v___x_474_; 
v___x_474_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__5, &l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__5_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__5);
return v___x_474_;
}
case 2:
{
lean_object* v___x_475_; 
v___x_475_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__8, &l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__8_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__8);
return v___x_475_;
}
case 3:
{
lean_object* v___x_476_; 
v___x_476_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__11, &l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__11_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__11);
return v___x_476_;
}
case 4:
{
lean_object* v___x_477_; 
v___x_477_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__14, &l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__14_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__14);
return v___x_477_;
}
case 5:
{
lean_object* v___x_478_; 
v___x_478_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__17, &l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__17_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__17);
return v___x_478_;
}
case 6:
{
lean_object* v___x_479_; 
v___x_479_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__20, &l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__20_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__20);
return v___x_479_;
}
case 7:
{
lean_object* v___x_480_; 
v___x_480_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__23, &l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__23_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__23);
return v___x_480_;
}
case 8:
{
lean_object* v___x_481_; 
v___x_481_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__26, &l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__26_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__26);
return v___x_481_;
}
case 9:
{
lean_object* v___x_482_; 
v___x_482_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__29, &l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__29_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___closed__29);
return v___x_482_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType___boxed(lean_object* v_value_483_){
_start:
{
lean_object* v_res_484_; 
v_res_484_ = l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType(v_value_483_);
lean_dec_ref(v_value_483_);
return v_res_484_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0_spec__3___redArg(lean_object* v___y_485_){
_start:
{
lean_object* v___x_487_; lean_object* v_ngen_488_; lean_object* v_namePrefix_489_; lean_object* v_idx_490_; lean_object* v___x_492_; uint8_t v_isShared_493_; uint8_t v_isSharedCheck_520_; 
v___x_487_ = lean_st_ref_get(v___y_485_);
v_ngen_488_ = lean_ctor_get(v___x_487_, 2);
lean_inc_ref(v_ngen_488_);
lean_dec(v___x_487_);
v_namePrefix_489_ = lean_ctor_get(v_ngen_488_, 0);
v_idx_490_ = lean_ctor_get(v_ngen_488_, 1);
v_isSharedCheck_520_ = !lean_is_exclusive(v_ngen_488_);
if (v_isSharedCheck_520_ == 0)
{
v___x_492_ = v_ngen_488_;
v_isShared_493_ = v_isSharedCheck_520_;
goto v_resetjp_491_;
}
else
{
lean_inc(v_idx_490_);
lean_inc(v_namePrefix_489_);
lean_dec(v_ngen_488_);
v___x_492_ = lean_box(0);
v_isShared_493_ = v_isSharedCheck_520_;
goto v_resetjp_491_;
}
v_resetjp_491_:
{
lean_object* v_r_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_498_; 
lean_inc(v_idx_490_);
lean_inc(v_namePrefix_489_);
v_r_494_ = l_Lean_Name_num___override(v_namePrefix_489_, v_idx_490_);
v___x_495_ = lean_unsigned_to_nat(1u);
v___x_496_ = lean_nat_add(v_idx_490_, v___x_495_);
lean_dec(v_idx_490_);
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 1, v___x_496_);
v___x_498_ = v___x_492_;
goto v_reusejp_497_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v_namePrefix_489_);
lean_ctor_set(v_reuseFailAlloc_519_, 1, v___x_496_);
v___x_498_ = v_reuseFailAlloc_519_;
goto v_reusejp_497_;
}
v_reusejp_497_:
{
lean_object* v___x_499_; lean_object* v_env_500_; lean_object* v_nextMacroScope_501_; lean_object* v_auxDeclNGen_502_; lean_object* v_traceState_503_; lean_object* v_cache_504_; lean_object* v_recordedDeps_505_; lean_object* v_messages_506_; lean_object* v_infoState_507_; lean_object* v_snapshotTasks_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_517_; 
v___x_499_ = lean_st_ref_take(v___y_485_);
v_env_500_ = lean_ctor_get(v___x_499_, 0);
v_nextMacroScope_501_ = lean_ctor_get(v___x_499_, 1);
v_auxDeclNGen_502_ = lean_ctor_get(v___x_499_, 3);
v_traceState_503_ = lean_ctor_get(v___x_499_, 4);
v_cache_504_ = lean_ctor_get(v___x_499_, 5);
v_recordedDeps_505_ = lean_ctor_get(v___x_499_, 6);
v_messages_506_ = lean_ctor_get(v___x_499_, 7);
v_infoState_507_ = lean_ctor_get(v___x_499_, 8);
v_snapshotTasks_508_ = lean_ctor_get(v___x_499_, 9);
v_isSharedCheck_517_ = !lean_is_exclusive(v___x_499_);
if (v_isSharedCheck_517_ == 0)
{
lean_object* v_unused_518_; 
v_unused_518_ = lean_ctor_get(v___x_499_, 2);
lean_dec(v_unused_518_);
v___x_510_ = v___x_499_;
v_isShared_511_ = v_isSharedCheck_517_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_snapshotTasks_508_);
lean_inc(v_infoState_507_);
lean_inc(v_messages_506_);
lean_inc(v_recordedDeps_505_);
lean_inc(v_cache_504_);
lean_inc(v_traceState_503_);
lean_inc(v_auxDeclNGen_502_);
lean_inc(v_nextMacroScope_501_);
lean_inc(v_env_500_);
lean_dec(v___x_499_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_517_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v___x_513_; 
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 2, v___x_498_);
v___x_513_ = v___x_510_;
goto v_reusejp_512_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v_env_500_);
lean_ctor_set(v_reuseFailAlloc_516_, 1, v_nextMacroScope_501_);
lean_ctor_set(v_reuseFailAlloc_516_, 2, v___x_498_);
lean_ctor_set(v_reuseFailAlloc_516_, 3, v_auxDeclNGen_502_);
lean_ctor_set(v_reuseFailAlloc_516_, 4, v_traceState_503_);
lean_ctor_set(v_reuseFailAlloc_516_, 5, v_cache_504_);
lean_ctor_set(v_reuseFailAlloc_516_, 6, v_recordedDeps_505_);
lean_ctor_set(v_reuseFailAlloc_516_, 7, v_messages_506_);
lean_ctor_set(v_reuseFailAlloc_516_, 8, v_infoState_507_);
lean_ctor_set(v_reuseFailAlloc_516_, 9, v_snapshotTasks_508_);
v___x_513_ = v_reuseFailAlloc_516_;
goto v_reusejp_512_;
}
v_reusejp_512_:
{
lean_object* v___x_514_; uint8_t v_tag_515_; 
v___x_514_ = lean_st_ref_put(v___y_485_, v___x_513_);
v_tag_515_ = 0;
struct lean_results_1 _res = {v_r_494_, v_tag_515_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0_spec__3___redArg___boxed(lean_object* v___y_521_, lean_object* v___y_522_){
_start:
{
lean_object* v_res_523_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0_spec__3___redArg(v___y_521_);
v_res_523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_523_, 0, _res.v0);
}
lean_dec(v___y_521_);
return v_res_523_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0(lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_){
_start:
{
lean_object* v___y_530_; uint8_t v___y_531_; uint8_t v_tag_532_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0_spec__3___redArg(v___y_528_);
v___y_530_ = _res.v0;
v___y_531_ = _res.v1;
}
v_tag_532_ = 0;
struct lean_results_1 _res = {v___y_530_, v_tag_532_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0___boxed(lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_){
_start:
{
lean_object* v_res_539_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0(v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_);
v_res_539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_539_, 0, _res.v0);
}
lean_dec(v___y_537_);
lean_dec_ref(v___y_536_);
lean_dec(v___y_535_);
lean_dec_ref(v___y_534_);
lean_dec_ref(v___y_533_);
return v_res_539_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_InferType_Pure_inferType_spec__2(lean_object* v_msg_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_){
_start:
{
lean_object* v___x_547_; lean_object* v_toApplicative_548_; lean_object* v_toFunctor_549_; lean_object* v_toSeq_550_; lean_object* v_toSeqLeft_551_; lean_object* v_toSeqRight_552_; lean_object* v___f_553_; lean_object* v___f_554_; lean_object* v___f_555_; lean_object* v___f_556_; lean_object* v___x_557_; lean_object* v___f_558_; lean_object* v___f_559_; lean_object* v___f_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___f_566_; lean_object* v___f_567_; lean_object* v___x_4837__overap_568_; lean_object* v___x_569_; 
v___x_547_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1, &l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1);
v_toApplicative_548_ = lean_ctor_get(v___x_547_, 0);
v_toFunctor_549_ = lean_ctor_get(v_toApplicative_548_, 0);
v_toSeq_550_ = lean_ctor_get(v_toApplicative_548_, 2);
v_toSeqLeft_551_ = lean_ctor_get(v_toApplicative_548_, 3);
v_toSeqRight_552_ = lean_ctor_get(v_toApplicative_548_, 4);
v___f_553_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__2));
v___f_554_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_549_, 2);
v___f_555_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_555_, 0, v_toFunctor_549_);
v___f_556_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_556_, 0, v_toFunctor_549_);
v___x_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_557_, 0, v___f_555_);
lean_ctor_set(v___x_557_, 1, v___f_556_);
lean_inc(v_toSeqRight_552_);
v___f_558_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_558_, 0, v_toSeqRight_552_);
lean_inc(v_toSeqLeft_551_);
v___f_559_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_559_, 0, v_toSeqLeft_551_);
lean_inc(v_toSeq_550_);
v___f_560_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_560_, 0, v_toSeq_550_);
v___x_561_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_561_, 0, v___x_557_);
lean_ctor_set(v___x_561_, 1, v___f_553_);
lean_ctor_set(v___x_561_, 2, v___f_560_);
lean_ctor_set(v___x_561_, 3, v___f_559_);
lean_ctor_set(v___x_561_, 4, v___f_558_);
v___x_562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_562_, 0, v___x_561_);
lean_ctor_set(v___x_562_, 1, v___f_554_);
v___x_563_ = l_StateRefT_x27_instMonad___redArg(v___x_562_);
v___x_564_ = l_Lean_instInhabitedExpr;
v___x_565_ = l_instInhabitedOfMonad___redArg(v___x_563_, v___x_564_);
v___f_566_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_566_, 0, v___x_565_);
v___f_567_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_567_, 0, v___f_566_);
v___x_4837__overap_568_ = lean_panic_fn_borrowed(v___f_567_, v_msg_540_);
lean_dec_ref(v___f_567_);
lean_inc(v___y_545_);
lean_inc_ref(v___y_544_);
lean_inc(v___y_543_);
lean_inc_ref(v___y_542_);
lean_inc_ref(v___y_541_);
v___x_569_ = lean_apply_6(v___x_4837__overap_568_, v___y_541_, v___y_542_, v___y_543_, v___y_544_, v___y_545_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_569_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_569_);
lean_dec_ref(v___x_569_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_InferType_Pure_inferType_spec__2___boxed(lean_object* v_msg_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_){
_start:
{
lean_object* v_res_577_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_InferType_Pure_inferType_spec__2(v_msg_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_);
v_res_577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_577_, 0, _res.v0);
}
lean_dec(v___y_575_);
lean_dec_ref(v___y_574_);
lean_dec(v___y_573_);
lean_dec_ref(v___y_572_);
lean_dec_ref(v___y_571_);
return v_res_577_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_578_; lean_object* v___x_579_; 
v___x_578_ = l_Lean_Compiler_LCNF_anyExpr;
v___x_579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_579_, 0, v___x_578_);
return v___x_579_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___redArg(lean_object* v_upperBound_580_, lean_object* v___y_581_, lean_object* v_a_582_, lean_object* v_b_583_){
_start:
{
lean_object* v_a_586_; uint8_t v___x_591_; 
v___x_591_ = lean_nat_dec_lt(v_a_582_, v_upperBound_580_);
if (v___x_591_ == 0)
{
uint8_t v_tag_592_; 
lean_dec(v_a_582_);
v_tag_592_ = 0;
struct lean_results_1 _res = {v_b_583_, v_tag_592_};
return _res;
}
else
{
lean_object* v_snd_593_; lean_object* v___x_595_; uint8_t v_isShared_596_; uint8_t v_isSharedCheck_629_; 
v_snd_593_ = lean_ctor_get(v_b_583_, 1);
v_isSharedCheck_629_ = !lean_is_exclusive(v_b_583_);
if (v_isSharedCheck_629_ == 0)
{
lean_object* v_unused_630_; 
v_unused_630_ = lean_ctor_get(v_b_583_, 0);
lean_dec(v_unused_630_);
v___x_595_ = v_b_583_;
v_isShared_596_ = v_isSharedCheck_629_;
goto v_resetjp_594_;
}
else
{
lean_inc(v_snd_593_);
lean_dec(v_b_583_);
v___x_595_ = lean_box(0);
v_isShared_596_ = v_isSharedCheck_629_;
goto v_resetjp_594_;
}
v_resetjp_594_:
{
lean_object* v_fst_597_; lean_object* v_snd_598_; lean_object* v___x_600_; uint8_t v_isShared_601_; uint8_t v_isSharedCheck_628_; 
v_fst_597_ = lean_ctor_get(v_snd_593_, 0);
v_snd_598_ = lean_ctor_get(v_snd_593_, 1);
v_isSharedCheck_628_ = !lean_is_exclusive(v_snd_593_);
if (v_isSharedCheck_628_ == 0)
{
v___x_600_ = v_snd_593_;
v_isShared_601_ = v_isSharedCheck_628_;
goto v_resetjp_599_;
}
else
{
lean_inc(v_snd_598_);
lean_inc(v_fst_597_);
lean_dec(v_snd_593_);
v___x_600_ = lean_box(0);
v_isShared_601_ = v_isSharedCheck_628_;
goto v_resetjp_599_;
}
v_resetjp_599_:
{
lean_object* v___x_602_; lean_object* v___x_603_; 
v___x_602_ = lean_box(0);
v___x_603_ = l_Lean_Expr_headBeta(v_snd_598_);
lean_dec(v_snd_598_);
if (lean_ptr_tag(v___x_603_) == 7)
{
lean_object* v_body_604_; lean_object* v___x_606_; 
v_body_604_ = lean_ctor_get(v___x_603_, 2);
lean_inc_ref(v_body_604_);
lean_dec_ref_known(v___x_603_, 3);
if (v_isShared_601_ == 0)
{
lean_ctor_set(v___x_600_, 1, v_body_604_);
v___x_606_ = v___x_600_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v_fst_597_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v_body_604_);
v___x_606_ = v_reuseFailAlloc_610_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
lean_object* v___x_608_; 
if (v_isShared_596_ == 0)
{
lean_ctor_set(v___x_595_, 1, v___x_606_);
lean_ctor_set(v___x_595_, 0, v___x_602_);
v___x_608_ = v___x_595_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v___x_602_);
lean_ctor_set(v_reuseFailAlloc_609_, 1, v___x_606_);
v___x_608_ = v_reuseFailAlloc_609_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
v_a_586_ = v___x_608_;
goto v___jp_585_;
}
}
}
else
{
lean_object* v___x_611_; lean_object* v___x_612_; 
v___x_611_ = lean_expr_instantiate_rev_range(v___x_603_, v_fst_597_, v_a_582_, v___y_581_);
lean_dec_ref(v___x_603_);
v___x_612_ = l_Lean_Expr_headBeta(v___x_611_);
lean_dec_ref(v___x_611_);
if (lean_ptr_tag(v___x_612_) == 7)
{
lean_object* v_body_613_; lean_object* v___x_615_; 
lean_dec(v_fst_597_);
v_body_613_ = lean_ctor_get(v___x_612_, 2);
lean_inc_ref(v_body_613_);
lean_dec_ref_known(v___x_612_, 3);
lean_inc(v_a_582_);
if (v_isShared_601_ == 0)
{
lean_ctor_set(v___x_600_, 1, v_body_613_);
lean_ctor_set(v___x_600_, 0, v_a_582_);
v___x_615_ = v___x_600_;
goto v_reusejp_614_;
}
else
{
lean_object* v_reuseFailAlloc_619_; 
v_reuseFailAlloc_619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_619_, 0, v_a_582_);
lean_ctor_set(v_reuseFailAlloc_619_, 1, v_body_613_);
v___x_615_ = v_reuseFailAlloc_619_;
goto v_reusejp_614_;
}
v_reusejp_614_:
{
lean_object* v___x_617_; 
if (v_isShared_596_ == 0)
{
lean_ctor_set(v___x_595_, 1, v___x_615_);
lean_ctor_set(v___x_595_, 0, v___x_602_);
v___x_617_ = v___x_595_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_618_; 
v_reuseFailAlloc_618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_618_, 0, v___x_602_);
lean_ctor_set(v_reuseFailAlloc_618_, 1, v___x_615_);
v___x_617_ = v_reuseFailAlloc_618_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
v_a_586_ = v___x_617_;
goto v___jp_585_;
}
}
}
else
{
lean_object* v___x_620_; lean_object* v___x_622_; 
lean_dec(v_a_582_);
v___x_620_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___redArg___closed__0);
if (v_isShared_601_ == 0)
{
lean_ctor_set(v___x_600_, 1, v___x_612_);
v___x_622_ = v___x_600_;
goto v_reusejp_621_;
}
else
{
lean_object* v_reuseFailAlloc_627_; 
v_reuseFailAlloc_627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_627_, 0, v_fst_597_);
lean_ctor_set(v_reuseFailAlloc_627_, 1, v___x_612_);
v___x_622_ = v_reuseFailAlloc_627_;
goto v_reusejp_621_;
}
v_reusejp_621_:
{
lean_object* v___x_624_; 
if (v_isShared_596_ == 0)
{
lean_ctor_set(v___x_595_, 1, v___x_622_);
lean_ctor_set(v___x_595_, 0, v___x_620_);
v___x_624_ = v___x_595_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_626_; 
v_reuseFailAlloc_626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_626_, 0, v___x_620_);
lean_ctor_set(v_reuseFailAlloc_626_, 1, v___x_622_);
v___x_624_ = v_reuseFailAlloc_626_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
uint8_t v_tag_625_; 
v_tag_625_ = 0;
struct lean_results_1 _res = {v___x_624_, v_tag_625_};
return _res;
}
}
}
}
}
}
}
v___jp_585_:
{
lean_object* v___x_587_; lean_object* v___x_588_; 
v___x_587_ = lean_unsigned_to_nat(1u);
v___x_588_ = lean_nat_add(v_a_582_, v___x_587_);
lean_dec(v_a_582_);
v_a_582_ = v___x_588_;
v_b_583_ = v_a_586_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___redArg___boxed(lean_object* v_upperBound_631_, lean_object* v___y_632_, lean_object* v_a_633_, lean_object* v_b_634_, lean_object* v___y_635_){
_start:
{
lean_object* v_res_636_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___redArg(v_upperBound_631_, v___y_632_, v_a_633_, v_b_634_);
v_res_636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_636_, 0, _res.v0);
}
lean_dec_ref(v___y_632_);
lean_dec(v_upperBound_631_);
return v_res_636_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferAppType(lean_object* v_e_639_, lean_object* v_a_640_, lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_){
_start:
{
lean_object* v_j_646_; lean_object* v___x_647_; lean_object* v___y_648_; uint8_t v___y_649_; 
v_j_646_ = lean_unsigned_to_nat(0u);
v___x_647_ = l_Lean_Expr_getAppFn(v_e_639_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferType(v___x_647_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_);
v___y_648_ = _res.v0;
v___y_649_ = _res.v1;
}
if (v___y_649_ == 0)
{
lean_object* v___y_651_; uint8_t v___x_668_; 
v___x_668_ = l_Lean_Expr_isApp(v_e_639_);
if (v___x_668_ == 0)
{
lean_object* v___x_669_; 
v___x_669_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferForallType___closed__0));
v___y_651_ = v___x_669_;
goto v___jp_650_;
}
else
{
lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_670_ = l_Lean_Expr_getAppNumArgs(v_e_639_);
v___x_671_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_670_, v_e_639_);
lean_dec(v___x_670_);
v___y_651_ = v___x_671_;
goto v___jp_650_;
}
v___jp_650_:
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___y_656_; uint8_t v___y_657_; 
v___x_652_ = lean_array_get_size(v___y_651_);
v___x_653_ = lean_box(0);
v___x_654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_654_, 0, v_j_646_);
lean_ctor_set(v___x_654_, 1, v___y_648_);
v___x_655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_655_, 0, v___x_653_);
lean_ctor_set(v___x_655_, 1, v___x_654_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___redArg(v___x_652_, v___y_651_, v_j_646_, v___x_655_);
v___y_656_ = _res.v0;
v___y_657_ = _res.v1;
}
if (v___y_657_ == 0)
{
lean_object* v_fst_658_; 
v_fst_658_ = lean_ctor_get(v___y_656_, 0);
if (!lean_is_scalar(v_fst_658_))
{
lean_object* v_val_665_; uint8_t v_tag_666_; 
lean_inc_ref(v_fst_658_);
lean_dec(v___y_656_);
lean_dec_ref(v___y_651_);
v_val_665_ = lean_ctor_get(v_fst_658_, 0);
lean_inc(v_val_665_);
lean_dec_ref_known(v_fst_658_, 1);
v_tag_666_ = 0;
struct lean_results_1 _res = {v_val_665_, v_tag_666_};
return _res;
}
else
{
lean_object* v_snd_659_; lean_object* v_fst_660_; lean_object* v_snd_661_; lean_object* v___x_662_; lean_object* v___x_663_; uint8_t v_tag_664_; 
v_snd_659_ = lean_ctor_get(v___y_656_, 1);
lean_inc(v_snd_659_);
lean_dec(v___y_656_);
v_fst_660_ = lean_ctor_get(v_snd_659_, 0);
lean_inc(v_fst_660_);
v_snd_661_ = lean_ctor_get(v_snd_659_, 1);
lean_inc(v_snd_661_);
lean_dec(v_snd_659_);
v___x_662_ = lean_expr_instantiate_rev_range(v_snd_661_, v_fst_660_, v___x_652_, v___y_651_);
lean_dec_ref(v___y_651_);
lean_dec(v_fst_660_);
lean_dec(v_snd_661_);
v___x_663_ = l_Lean_Expr_headBeta(v___x_662_);
lean_dec_ref(v___x_662_);
v_tag_664_ = 0;
struct lean_results_1 _res = {v___x_663_, v_tag_664_};
return _res;
}
}
else
{
uint8_t v_tag_667_; 
lean_dec_ref(v___y_651_);
v_tag_667_ = 1;
struct lean_results_1 _res = {v___y_656_, v_tag_667_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_648_, v___y_649_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go(lean_object* v_e_672_, lean_object* v_fvars_673_, lean_object* v_all_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_){
_start:
{
switch(lean_ptr_tag(v_e_672_))
{
case 6:
{
lean_object* v_binderName_681_; lean_object* v_binderType_682_; lean_object* v_body_683_; uint8_t v_binderInfo_684_; lean_object* v___x_685_; lean_object* v___y_686_; uint8_t v___y_687_; 
v_binderName_681_ = lean_ctor_get(v_e_672_, 0);
lean_inc(v_binderName_681_);
v_binderType_682_ = lean_ctor_get(v_e_672_, 1);
lean_inc_ref(v_binderType_682_);
v_body_683_ = lean_ctor_get(v_e_672_, 2);
lean_inc_ref(v_body_683_);
v_binderInfo_684_ = lean_ctor_get_uint8(v_e_672_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_672_, 3);
v___x_685_ = lean_expr_instantiate_rev(v_binderType_682_, v_all_674_);
lean_dec_ref(v_binderType_682_);
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0(v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_);
v___y_686_ = _res.v0;
v___y_687_ = _res.v1;
}
if (v___y_687_ == 0)
{
lean_object* v___x_688_; uint8_t v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; 
lean_inc(v___y_686_);
v___x_688_ = l_Lean_Expr_fvar___override(v___y_686_);
v___x_689_ = 0;
v___x_690_ = l_Lean_LocalContext_mkLocalDecl(v_a_675_, v___y_686_, v_binderName_681_, v___x_685_, v_binderInfo_684_, v___x_689_);
lean_inc_ref(v___x_688_);
v___x_691_ = lean_array_push(v_fvars_673_, v___x_688_);
v___x_692_ = lean_array_push(v_all_674_, v___x_688_);
v_e_672_ = v_body_683_;
v_fvars_673_ = v___x_691_;
v_all_674_ = v___x_692_;
v_a_675_ = v___x_690_;
goto _start;
}
else
{
uint8_t v_tag_695_; 
lean_dec_ref(v___x_685_);
lean_dec_ref(v_body_683_);
lean_dec(v_binderName_681_);
lean_dec_ref(v_a_675_);
lean_dec_ref(v_all_674_);
lean_dec_ref(v_fvars_673_);
v_tag_695_ = 1;
struct lean_results_1 _res = {v___y_686_, v_tag_695_};
return _res;
}
}
case 8:
{
lean_object* v_declName_696_; lean_object* v_type_697_; lean_object* v_body_698_; lean_object* v___x_699_; uint8_t v___x_700_; lean_object* v___y_701_; uint8_t v___y_702_; 
v_declName_696_ = lean_ctor_get(v_e_672_, 0);
lean_inc(v_declName_696_);
v_type_697_ = lean_ctor_get(v_e_672_, 1);
lean_inc_ref(v_type_697_);
v_body_698_ = lean_ctor_get(v_e_672_, 3);
lean_inc_ref(v_body_698_);
lean_dec_ref_known(v_e_672_, 4);
v___x_699_ = lean_expr_instantiate_rev(v_type_697_, v_all_674_);
lean_dec_ref(v_type_697_);
v___x_700_ = 0;
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0(v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_);
v___y_701_ = _res.v0;
v___y_702_ = _res.v1;
}
if (v___y_702_ == 0)
{
lean_object* v___x_703_; uint8_t v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; 
lean_inc(v___y_701_);
v___x_703_ = l_Lean_Expr_fvar___override(v___y_701_);
v___x_704_ = 0;
v___x_705_ = l_Lean_LocalContext_mkLocalDecl(v_a_675_, v___y_701_, v_declName_696_, v___x_699_, v___x_700_, v___x_704_);
v___x_706_ = lean_array_push(v_all_674_, v___x_703_);
v_e_672_ = v_body_698_;
v_all_674_ = v___x_706_;
v_a_675_ = v___x_705_;
goto _start;
}
else
{
uint8_t v_tag_709_; 
lean_dec_ref(v___x_699_);
lean_dec_ref(v_body_698_);
lean_dec(v_declName_696_);
lean_dec_ref(v_a_675_);
lean_dec_ref(v_all_674_);
lean_dec_ref(v_fvars_673_);
v_tag_709_ = 1;
struct lean_results_1 _res = {v___y_701_, v_tag_709_};
return _res;
}
}
default: 
{
lean_object* v___x_710_; lean_object* v___y_711_; uint8_t v___y_712_; 
v___x_710_ = lean_expr_instantiate_rev(v_e_672_, v_all_674_);
lean_dec_ref(v_all_674_);
lean_dec_ref(v_e_672_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferType(v___x_710_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_);
v___y_711_ = _res.v0;
v___y_712_ = _res.v1;
}
if (v___y_712_ == 0)
{
lean_object* v___y_713_; uint8_t v___y_714_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_mkForallFVars(v_fvars_673_, v___y_711_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_);
v___y_713_ = _res.v0;
v___y_714_ = _res.v1;
}
lean_dec_ref(v_a_675_);
lean_dec(v___y_711_);
lean_dec_ref(v_fvars_673_);
struct lean_results_1 _res = {v___y_713_, v___y_714_};
return _res;
}
else
{
lean_dec_ref(v_a_675_);
lean_dec_ref(v_fvars_673_);
struct lean_results_1 _res = {v___y_711_, v___y_712_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferLambdaType(lean_object* v_e_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_){
_start:
{
lean_object* v___x_722_; 
v___x_722_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferForallType___closed__0));
lean_inc_ref(v_a_716_);
return l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go(v_e_715_, v___x_722_, v___x_722_, v_a_716_, v_a_717_, v_a_718_, v_a_719_, v_a_720_);
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__3(void){
_start:
{
lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_728_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__2));
v___x_729_ = lean_unsigned_to_nat(73u);
v___x_730_ = lean_unsigned_to_nat(138u);
v___x_731_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__1));
v___x_732_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__0));
v___x_733_ = l_mkPanicMessageWithDecl(v___x_732_, v___x_731_, v___x_730_, v___x_729_, v___x_728_);
return v___x_733_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferType(lean_object* v_e_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_, lean_object* v_a_739_){
_start:
{
switch(lean_ptr_tag(v_e_734_))
{
case 1:
{
lean_object* v_fvarId_741_; 
v_fvarId_741_ = lean_ctor_get(v_e_734_, 0);
lean_inc(v_fvarId_741_);
lean_dec_ref_known(v_e_734_, 1);
return l_Lean_Compiler_LCNF_InferType_Pure_getType(v_fvarId_741_, v_a_735_, v_a_736_, v_a_737_, v_a_738_, v_a_739_);
}
case 3:
{
lean_object* v_u_744_; lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v_tag_747_; 
v_u_744_ = lean_ctor_get(v_e_734_, 0);
lean_inc(v_u_744_);
lean_dec_ref_known(v_e_734_, 1);
v___x_745_ = l_Lean_Level_succ___override(v_u_744_);
v___x_746_ = l_Lean_Expr_sort___override(v___x_745_);
v_tag_747_ = 0;
struct lean_results_1 _res = {v___x_746_, v_tag_747_};
return _res;
}
case 4:
{
lean_object* v_declName_748_; lean_object* v_us_749_; lean_object* v___y_750_; uint8_t v___y_751_; 
v_declName_748_ = lean_ctor_get(v_e_734_, 0);
lean_inc(v_declName_748_);
v_us_749_ = lean_ctor_get(v_e_734_, 1);
lean_inc(v_us_749_);
lean_dec_ref_known(v_e_734_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferConstType(v_declName_748_, v_us_749_, v_a_736_, v_a_737_, v_a_738_, v_a_739_);
v___y_750_ = _res.v0;
v___y_751_ = _res.v1;
}
lean_dec(v_us_749_);
struct lean_results_1 _res = {v___y_750_, v___y_751_};
return _res;
}
case 5:
{
lean_object* v___y_752_; uint8_t v___y_753_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferAppType(v_e_734_, v_a_735_, v_a_736_, v_a_737_, v_a_738_, v_a_739_);
v___y_752_ = _res.v0;
v___y_753_ = _res.v1;
}
lean_dec_ref_known(v_e_734_, 2);
struct lean_results_1 _res = {v___y_752_, v___y_753_};
return _res;
}
case 6:
{
return l_Lean_Compiler_LCNF_InferType_Pure_inferLambdaType(v_e_734_, v_a_735_, v_a_736_, v_a_737_, v_a_738_, v_a_739_);
}
case 7:
{
return l_Lean_Compiler_LCNF_InferType_Pure_inferForallType(v_e_734_, v_a_735_, v_a_736_, v_a_737_, v_a_738_, v_a_739_);
}
default: 
{
lean_object* v___x_758_; 
lean_dec_ref(v_e_734_);
v___x_758_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__3, &l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__3_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__3);
return l_panic___at___00Lean_Compiler_LCNF_InferType_Pure_inferType_spec__2(v___x_758_, v_a_735_, v_a_736_, v_a_737_, v_a_738_, v_a_739_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_getLevel_x3f(lean_object* v_type_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_){
_start:
{
lean_object* v___y_768_; uint8_t v___y_769_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferType(v_type_761_, v_a_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_);
v___y_768_ = _res.v0;
v___y_769_ = _res.v1;
}
if (v___y_769_ == 0)
{
if (lean_obj_tag(v___y_768_) == 3)
{
lean_object* v_u_770_; lean_object* v___x_771_; uint8_t v_tag_772_; 
v_u_770_ = lean_ctor_get(v___y_768_, 0);
lean_inc(v_u_770_);
lean_dec_ref_known(v___y_768_, 1);
v___x_771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_771_, 0, v_u_770_);
v_tag_772_ = 0;
struct lean_results_1 _res = {v___x_771_, v_tag_772_};
return _res;
}
else
{
lean_object* v___x_773_; uint8_t v_tag_774_; 
lean_dec(v___y_768_);
v___x_773_ = lean_box(0);
v_tag_774_ = 0;
struct lean_results_1 _res = {v___x_773_, v_tag_774_};
return _res;
}
}
else
{
uint8_t v_tag_775_; 
v_tag_775_ = 1;
struct lean_results_1 _res = {v___y_768_, v_tag_775_};
return _res;
}
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6___closed__0(void){
_start:
{
lean_object* v___x_776_; lean_object* v___x_777_; 
v___x_776_ = l_Lean_Compiler_LCNF_erasedExpr;
v___x_777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_777_, 0, v___x_776_);
return v___x_777_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6(lean_object* v_as_778_, size_t v_sz_779_, size_t v_i_780_, lean_object* v_b_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_){
_start:
{
uint8_t v___x_788_; 
v___x_788_ = lean_usize_dec_lt(v_i_780_, v_sz_779_);
if (v___x_788_ == 0)
{
uint8_t v_tag_789_; 
v_tag_789_ = 0;
struct lean_results_1 _res = {v_b_781_, v_tag_789_};
return _res;
}
else
{
lean_object* v_snd_790_; lean_object* v___x_792_; uint8_t v_isShared_793_; uint8_t v_isSharedCheck_816_; 
v_snd_790_ = lean_ctor_get(v_b_781_, 1);
v_isSharedCheck_816_ = !lean_is_exclusive(v_b_781_);
if (v_isSharedCheck_816_ == 0)
{
lean_object* v_unused_817_; 
v_unused_817_ = lean_ctor_get(v_b_781_, 0);
lean_dec(v_unused_817_);
v___x_792_ = v_b_781_;
v_isShared_793_ = v_isSharedCheck_816_;
goto v_resetjp_791_;
}
else
{
lean_inc(v_snd_790_);
lean_dec(v_b_781_);
v___x_792_ = lean_box(0);
v_isShared_793_ = v_isSharedCheck_816_;
goto v_resetjp_791_;
}
v_resetjp_791_:
{
lean_object* v___x_794_; lean_object* v_a_795_; lean_object* v___y_796_; uint8_t v___y_797_; 
v___x_794_ = lean_box(0);
v_a_795_ = lean_array_uget_borrowed(v_as_778_, v_i_780_);
lean_inc(v_a_795_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferType(v_a_795_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_);
v___y_796_ = _res.v0;
v___y_797_ = _res.v1;
}
if (v___y_797_ == 0)
{
lean_object* v___y_798_; uint8_t v___y_799_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_getLevel_x3f(v___y_796_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_);
v___y_798_ = _res.v0;
v___y_799_ = _res.v1;
}
if (v___y_799_ == 0)
{
if (lean_obj_tag(v___y_798_) == 1)
{
lean_object* v_val_800_; lean_object* v___x_801_; lean_object* v___x_803_; 
v_val_800_ = lean_ctor_get(v___y_798_, 0);
lean_inc(v_val_800_);
lean_dec_ref_known(v___y_798_, 1);
v___x_801_ = l_Lean_mkLevelIMax_x27(v_val_800_, v_snd_790_);
if (v_isShared_793_ == 0)
{
lean_ctor_set(v___x_792_, 1, v___x_801_);
lean_ctor_set(v___x_792_, 0, v___x_794_);
v___x_803_ = v___x_792_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v___x_794_);
lean_ctor_set(v_reuseFailAlloc_808_, 1, v___x_801_);
v___x_803_ = v_reuseFailAlloc_808_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
size_t v___x_804_; size_t v___x_805_; 
v___x_804_ = ((size_t)1ULL);
v___x_805_ = lean_usize_add(v_i_780_, v___x_804_);
v_i_780_ = v___x_805_;
v_b_781_ = v___x_803_;
goto _start;
}
}
else
{
lean_object* v___x_809_; lean_object* v___x_811_; 
lean_dec(v___y_798_);
v___x_809_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6___closed__0);
if (v_isShared_793_ == 0)
{
lean_ctor_set(v___x_792_, 0, v___x_809_);
v___x_811_ = v___x_792_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_813_; 
v_reuseFailAlloc_813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_813_, 0, v___x_809_);
lean_ctor_set(v_reuseFailAlloc_813_, 1, v_snd_790_);
v___x_811_ = v_reuseFailAlloc_813_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
uint8_t v_tag_812_; 
v_tag_812_ = 0;
struct lean_results_1 _res = {v___x_811_, v_tag_812_};
return _res;
}
}
}
else
{
uint8_t v_tag_814_; 
lean_del_object(v___x_792_);
lean_dec(v_snd_790_);
v_tag_814_ = 1;
struct lean_results_1 _res = {v___y_798_, v_tag_814_};
return _res;
}
}
else
{
uint8_t v_tag_815_; 
lean_del_object(v___x_792_);
lean_dec(v_snd_790_);
v_tag_815_ = 1;
struct lean_results_1 _res = {v___y_796_, v_tag_815_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go(lean_object* v_e_818_, lean_object* v_fvars_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_){
_start:
{
if (lean_ptr_tag(v_e_818_) == 7)
{
lean_object* v_binderName_826_; lean_object* v_binderType_827_; lean_object* v_body_828_; uint8_t v_binderInfo_829_; lean_object* v___x_830_; lean_object* v___y_831_; uint8_t v___y_832_; 
v_binderName_826_ = lean_ctor_get(v_e_818_, 0);
lean_inc(v_binderName_826_);
v_binderType_827_ = lean_ctor_get(v_e_818_, 1);
lean_inc_ref(v_binderType_827_);
v_body_828_ = lean_ctor_get(v_e_818_, 2);
lean_inc_ref(v_body_828_);
v_binderInfo_829_ = lean_ctor_get_uint8(v_e_818_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_818_, 3);
v___x_830_ = lean_expr_instantiate_rev(v_binderType_827_, v_fvars_819_);
lean_dec_ref(v_binderType_827_);
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0(v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_);
v___y_831_ = _res.v0;
v___y_832_ = _res.v1;
}
if (v___y_832_ == 0)
{
lean_object* v___x_833_; uint8_t v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
lean_inc(v___y_831_);
v___x_833_ = l_Lean_Expr_fvar___override(v___y_831_);
v___x_834_ = 0;
v___x_835_ = l_Lean_LocalContext_mkLocalDecl(v_a_820_, v___y_831_, v_binderName_826_, v___x_830_, v_binderInfo_829_, v___x_834_);
v___x_836_ = lean_array_push(v_fvars_819_, v___x_833_);
v_e_818_ = v_body_828_;
v_fvars_819_ = v___x_836_;
v_a_820_ = v___x_835_;
goto _start;
}
else
{
uint8_t v_tag_839_; 
lean_dec_ref(v___x_830_);
lean_dec_ref(v_body_828_);
lean_dec(v_binderName_826_);
lean_dec_ref(v_a_820_);
lean_dec_ref(v_fvars_819_);
v_tag_839_ = 1;
struct lean_results_1 _res = {v___y_831_, v_tag_839_};
return _res;
}
}
else
{
lean_object* v_e_840_; lean_object* v___y_841_; uint8_t v___y_842_; 
v_e_840_ = lean_expr_instantiate_rev(v_e_818_, v_fvars_819_);
lean_dec_ref(v_e_818_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_getLevel_x3f(v_e_840_, v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_);
v___y_841_ = _res.v0;
v___y_842_ = _res.v1;
}
if (v___y_842_ == 0)
{
if (lean_obj_tag(v___y_841_) == 1)
{
lean_object* v_val_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; size_t v_sz_847_; size_t v___x_848_; lean_object* v___y_849_; uint8_t v___y_850_; 
v_val_843_ = lean_ctor_get(v___y_841_, 0);
lean_inc(v_val_843_);
lean_dec_ref_known(v___y_841_, 1);
v___x_844_ = l_Array_reverse___redArg(v_fvars_819_);
v___x_845_ = lean_box(0);
v___x_846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_846_, 0, v___x_845_);
lean_ctor_set(v___x_846_, 1, v_val_843_);
v_sz_847_ = lean_array_size(v___x_844_);
v___x_848_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6(v___x_844_, v_sz_847_, v___x_848_, v___x_846_, v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_);
v___y_849_ = _res.v0;
v___y_850_ = _res.v1;
}
lean_dec_ref(v_a_820_);
lean_dec_ref(v___x_844_);
if (v___y_850_ == 0)
{
lean_object* v_fst_851_; 
v_fst_851_ = lean_ctor_get(v___y_849_, 0);
if (!lean_is_scalar(v_fst_851_))
{
lean_object* v_val_856_; uint8_t v_tag_857_; 
lean_inc_ref(v_fst_851_);
lean_dec(v___y_849_);
v_val_856_ = lean_ctor_get(v_fst_851_, 0);
lean_inc(v_val_856_);
lean_dec_ref_known(v_fst_851_, 1);
v_tag_857_ = 0;
struct lean_results_1 _res = {v_val_856_, v_tag_857_};
return _res;
}
else
{
lean_object* v_snd_852_; lean_object* v___x_853_; lean_object* v___x_854_; uint8_t v_tag_855_; 
v_snd_852_ = lean_ctor_get(v___y_849_, 1);
lean_inc(v_snd_852_);
lean_dec(v___y_849_);
v___x_853_ = l_Lean_Level_normalize(v_snd_852_);
lean_dec(v_snd_852_);
v___x_854_ = l_Lean_Expr_sort___override(v___x_853_);
v_tag_855_ = 0;
struct lean_results_1 _res = {v___x_854_, v_tag_855_};
return _res;
}
}
else
{
uint8_t v_tag_858_; 
v_tag_858_ = 1;
struct lean_results_1 _res = {v___y_849_, v_tag_858_};
return _res;
}
}
else
{
lean_object* v___x_859_; uint8_t v_tag_860_; 
lean_dec(v___y_841_);
lean_dec_ref(v_a_820_);
lean_dec_ref(v_fvars_819_);
v___x_859_ = l_Lean_Compiler_LCNF_erasedExpr;
v_tag_860_ = 0;
struct lean_results_1 _res = {v___x_859_, v_tag_860_};
return _res;
}
}
else
{
uint8_t v_tag_861_; 
lean_dec_ref(v_a_820_);
lean_dec_ref(v_fvars_819_);
v_tag_861_ = 1;
struct lean_results_1 _res = {v___y_841_, v_tag_861_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferForallType(lean_object* v_e_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_){
_start:
{
lean_object* v___x_869_; 
v___x_869_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferForallType___closed__0));
lean_inc_ref(v_a_863_);
return l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go(v_e_862_, v___x_869_, v_a_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferForallType___boxed(lean_object* v_e_872_, lean_object* v_a_873_, lean_object* v_a_874_, lean_object* v_a_875_, lean_object* v_a_876_, lean_object* v_a_877_, lean_object* v_a_878_){
_start:
{
lean_object* v_res_879_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferForallType(v_e_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, v_a_877_);
v_res_879_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_879_, 0, _res.v0);
}
lean_dec(v_a_877_);
lean_dec_ref(v_a_876_);
lean_dec(v_a_875_);
lean_dec_ref(v_a_874_);
lean_dec_ref(v_a_873_);
return v_res_879_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLambdaType___boxed(lean_object* v_e_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_){
_start:
{
lean_object* v_res_887_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferLambdaType(v_e_880_, v_a_881_, v_a_882_, v_a_883_, v_a_884_, v_a_885_);
v_res_887_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_887_, 0, _res.v0);
}
lean_dec(v_a_885_);
lean_dec_ref(v_a_884_);
lean_dec(v_a_883_);
lean_dec_ref(v_a_882_);
lean_dec_ref(v_a_881_);
return v_res_887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_getLevel_x3f___boxed(lean_object* v_type_888_, lean_object* v_a_889_, lean_object* v_a_890_, lean_object* v_a_891_, lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_){
_start:
{
lean_object* v_res_895_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_getLevel_x3f(v_type_888_, v_a_889_, v_a_890_, v_a_891_, v_a_892_, v_a_893_);
v_res_895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_895_, 0, _res.v0);
}
lean_dec(v_a_893_);
lean_dec_ref(v_a_892_);
lean_dec(v_a_891_);
lean_dec_ref(v_a_890_);
lean_dec_ref(v_a_889_);
return v_res_895_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferType___boxed(lean_object* v_e_896_, lean_object* v_a_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_){
_start:
{
lean_object* v_res_903_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferType(v_e_896_, v_a_897_, v_a_898_, v_a_899_, v_a_900_, v_a_901_);
v_res_903_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_903_, 0, _res.v0);
}
lean_dec(v_a_901_);
lean_dec_ref(v_a_900_);
lean_dec(v_a_899_);
lean_dec_ref(v_a_898_);
lean_dec_ref(v_a_897_);
return v_res_903_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6___boxed(lean_object* v_as_904_, lean_object* v_sz_905_, lean_object* v_i_906_, lean_object* v_b_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_){
_start:
{
size_t v_sz_boxed_914_; size_t v_i_boxed_915_; lean_object* v_res_916_; 
v_sz_boxed_914_ = lean_unbox_usize(v_sz_905_);
lean_dec(v_sz_905_);
v_i_boxed_915_ = lean_unbox_usize(v_i_906_);
lean_dec(v_i_906_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6(v_as_904_, v_sz_boxed_914_, v_i_boxed_915_, v_b_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_);
v_res_916_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_916_, 0, _res.v0);
}
lean_dec(v___y_912_);
lean_dec_ref(v___y_911_);
lean_dec(v___y_910_);
lean_dec_ref(v___y_909_);
lean_dec_ref(v___y_908_);
lean_dec_ref(v_as_904_);
return v_res_916_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go___boxed(lean_object* v_e_917_, lean_object* v_fvars_918_, lean_object* v_all_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_, lean_object* v_a_925_){
_start:
{
lean_object* v_res_926_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go(v_e_917_, v_fvars_918_, v_all_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_, v_a_924_);
v_res_926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_926_, 0, _res.v0);
}
lean_dec(v_a_924_);
lean_dec_ref(v_a_923_);
lean_dec(v_a_922_);
lean_dec_ref(v_a_921_);
return v_res_926_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferAppType___boxed(lean_object* v_e_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_){
_start:
{
lean_object* v_res_934_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferAppType(v_e_927_, v_a_928_, v_a_929_, v_a_930_, v_a_931_, v_a_932_);
v_res_934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_934_, 0, _res.v0);
}
lean_dec(v_a_932_);
lean_dec_ref(v_a_931_);
lean_dec(v_a_930_);
lean_dec_ref(v_a_929_);
lean_dec_ref(v_a_928_);
lean_dec_ref(v_e_927_);
return v_res_934_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go___boxed(lean_object* v_e_935_, lean_object* v_fvars_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_){
_start:
{
lean_object* v_res_943_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go(v_e_935_, v_fvars_936_, v_a_937_, v_a_938_, v_a_939_, v_a_940_, v_a_941_);
v_res_943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_943_, 0, _res.v0);
}
lean_dec(v_a_941_);
lean_dec_ref(v_a_940_);
lean_dec(v_a_939_);
lean_dec_ref(v_a_938_);
return v_res_943_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0_spec__3(lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0_spec__3___redArg(v___y_948_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0_spec__3___boxed(lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_){
_start:
{
lean_object* v_res_958_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferLambdaType_go_spec__0_spec__3(v___y_952_, v___y_953_, v___y_954_, v___y_955_, v___y_956_);
v_res_958_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_958_, 0, _res.v0);
}
lean_dec(v___y_956_);
lean_dec_ref(v___y_955_);
lean_dec(v___y_954_);
lean_dec_ref(v___y_953_);
lean_dec_ref(v___y_952_);
return v_res_958_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9(lean_object* v_upperBound_959_, lean_object* v___y_960_, lean_object* v_inst_961_, lean_object* v_R_962_, lean_object* v_a_963_, lean_object* v_b_964_, lean_object* v_c_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___redArg(v_upperBound_959_, v___y_960_, v_a_963_, v_b_964_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___boxed(lean_object* v_upperBound_974_, lean_object* v___y_975_, lean_object* v_inst_976_, lean_object* v_R_977_, lean_object* v_a_978_, lean_object* v_b_979_, lean_object* v_c_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_){
_start:
{
lean_object* v_res_987_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9(v_upperBound_974_, v___y_975_, v_inst_976_, v_R_977_, v_a_978_, v_b_979_, v_c_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_);
v_res_987_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_987_, 0, _res.v0);
}
lean_dec(v___y_985_);
lean_dec_ref(v___y_984_);
lean_dec(v___y_983_);
lean_dec_ref(v___y_982_);
lean_dec_ref(v___y_981_);
lean_dec_ref(v___y_975_);
lean_dec(v_upperBound_974_);
return v_res_987_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferArgType(lean_object* v_arg_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_, lean_object* v_a_993_){
_start:
{
switch(lean_obj_tag(v_arg_988_))
{
case 0:
{
lean_object* v___x_995_; uint8_t v_tag_996_; 
v___x_995_ = l_Lean_Compiler_LCNF_erasedExpr;
v_tag_996_ = 0;
struct lean_results_1 _res = {v___x_995_, v_tag_996_};
return _res;
}
case 1:
{
lean_object* v_fvarId_997_; 
v_fvarId_997_ = lean_ctor_get(v_arg_988_, 0);
lean_inc(v_fvarId_997_);
lean_dec_ref_known(v_arg_988_, 1);
return l_Lean_Compiler_LCNF_getType(v_fvarId_997_, v_a_990_, v_a_991_, v_a_992_, v_a_993_);
}
case 2:
{
lean_object* v_expr_1000_; 
v_expr_1000_ = lean_ctor_get(v_arg_988_, 0);
lean_inc_ref(v_expr_1000_);
lean_dec_ref_known(v_arg_988_, 1);
return l_Lean_Compiler_LCNF_InferType_Pure_inferType(v_expr_1000_, v_a_989_, v_a_990_, v_a_991_, v_a_992_, v_a_993_);
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferArgType___boxed(lean_object* v_arg_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_, lean_object* v_a_1006_, lean_object* v_a_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_){
_start:
{
lean_object* v_res_1010_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferArgType(v_arg_1003_, v_a_1004_, v_a_1005_, v_a_1006_, v_a_1007_, v_a_1008_);
v_res_1010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1010_, 0, _res.v0);
}
lean_dec(v_a_1008_);
lean_dec_ref(v_a_1007_);
lean_dec(v_a_1006_);
lean_dec_ref(v_a_1005_);
lean_dec_ref(v_a_1004_);
return v_res_1010_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore_spec__0___redArg(lean_object* v_upperBound_1011_, lean_object* v_args_1012_, lean_object* v_a_1013_, lean_object* v_b_1014_){
_start:
{
lean_object* v_a_1017_; uint8_t v___x_1022_; 
v___x_1022_ = lean_nat_dec_lt(v_a_1013_, v_upperBound_1011_);
if (v___x_1022_ == 0)
{
uint8_t v_tag_1023_; 
lean_dec(v_a_1013_);
lean_dec_ref(v_args_1012_);
v_tag_1023_ = 0;
struct lean_results_1 _res = {v_b_1014_, v_tag_1023_};
return _res;
}
else
{
lean_object* v_snd_1024_; lean_object* v___x_1026_; uint8_t v_isShared_1027_; uint8_t v_isSharedCheck_1060_; 
v_snd_1024_ = lean_ctor_get(v_b_1014_, 1);
v_isSharedCheck_1060_ = !lean_is_exclusive(v_b_1014_);
if (v_isSharedCheck_1060_ == 0)
{
lean_object* v_unused_1061_; 
v_unused_1061_ = lean_ctor_get(v_b_1014_, 0);
lean_dec(v_unused_1061_);
v___x_1026_ = v_b_1014_;
v_isShared_1027_ = v_isSharedCheck_1060_;
goto v_resetjp_1025_;
}
else
{
lean_inc(v_snd_1024_);
lean_dec(v_b_1014_);
v___x_1026_ = lean_box(0);
v_isShared_1027_ = v_isSharedCheck_1060_;
goto v_resetjp_1025_;
}
v_resetjp_1025_:
{
lean_object* v_fst_1028_; lean_object* v_snd_1029_; lean_object* v___x_1031_; uint8_t v_isShared_1032_; uint8_t v_isSharedCheck_1059_; 
v_fst_1028_ = lean_ctor_get(v_snd_1024_, 0);
v_snd_1029_ = lean_ctor_get(v_snd_1024_, 1);
v_isSharedCheck_1059_ = !lean_is_exclusive(v_snd_1024_);
if (v_isSharedCheck_1059_ == 0)
{
v___x_1031_ = v_snd_1024_;
v_isShared_1032_ = v_isSharedCheck_1059_;
goto v_resetjp_1030_;
}
else
{
lean_inc(v_snd_1029_);
lean_inc(v_fst_1028_);
lean_dec(v_snd_1024_);
v___x_1031_ = lean_box(0);
v_isShared_1032_ = v_isSharedCheck_1059_;
goto v_resetjp_1030_;
}
v_resetjp_1030_:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; 
v___x_1033_ = lean_box(0);
v___x_1034_ = l_Lean_Expr_headBeta(v_snd_1029_);
lean_dec(v_snd_1029_);
if (lean_ptr_tag(v___x_1034_) == 7)
{
lean_object* v_body_1035_; lean_object* v___x_1037_; 
v_body_1035_ = lean_ctor_get(v___x_1034_, 2);
lean_inc_ref(v_body_1035_);
lean_dec_ref_known(v___x_1034_, 3);
if (v_isShared_1032_ == 0)
{
lean_ctor_set(v___x_1031_, 1, v_body_1035_);
v___x_1037_ = v___x_1031_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1041_; 
v_reuseFailAlloc_1041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1041_, 0, v_fst_1028_);
lean_ctor_set(v_reuseFailAlloc_1041_, 1, v_body_1035_);
v___x_1037_ = v_reuseFailAlloc_1041_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
lean_object* v___x_1039_; 
if (v_isShared_1027_ == 0)
{
lean_ctor_set(v___x_1026_, 1, v___x_1037_);
lean_ctor_set(v___x_1026_, 0, v___x_1033_);
v___x_1039_ = v___x_1026_;
goto v_reusejp_1038_;
}
else
{
lean_object* v_reuseFailAlloc_1040_; 
v_reuseFailAlloc_1040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1040_, 0, v___x_1033_);
lean_ctor_set(v_reuseFailAlloc_1040_, 1, v___x_1037_);
v___x_1039_ = v_reuseFailAlloc_1040_;
goto v_reusejp_1038_;
}
v_reusejp_1038_:
{
v_a_1017_ = v___x_1039_;
goto v___jp_1016_;
}
}
}
else
{
lean_object* v___x_1042_; lean_object* v___x_1043_; 
lean_inc_ref(v_args_1012_);
v___x_1042_ = l_Lean_Compiler_LCNF_instantiateRevRangeArgs___redArg(v___x_1034_, v_fst_1028_, v_a_1013_, v_args_1012_);
lean_dec_ref(v___x_1034_);
v___x_1043_ = l_Lean_Expr_headBeta(v___x_1042_);
lean_dec_ref(v___x_1042_);
if (lean_ptr_tag(v___x_1043_) == 7)
{
lean_object* v_body_1044_; lean_object* v___x_1046_; 
lean_dec(v_fst_1028_);
v_body_1044_ = lean_ctor_get(v___x_1043_, 2);
lean_inc_ref(v_body_1044_);
lean_dec_ref_known(v___x_1043_, 3);
lean_inc(v_a_1013_);
if (v_isShared_1032_ == 0)
{
lean_ctor_set(v___x_1031_, 1, v_body_1044_);
lean_ctor_set(v___x_1031_, 0, v_a_1013_);
v___x_1046_ = v___x_1031_;
goto v_reusejp_1045_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v_a_1013_);
lean_ctor_set(v_reuseFailAlloc_1050_, 1, v_body_1044_);
v___x_1046_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1045_;
}
v_reusejp_1045_:
{
lean_object* v___x_1048_; 
if (v_isShared_1027_ == 0)
{
lean_ctor_set(v___x_1026_, 1, v___x_1046_);
lean_ctor_set(v___x_1026_, 0, v___x_1033_);
v___x_1048_ = v___x_1026_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1049_; 
v_reuseFailAlloc_1049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1049_, 0, v___x_1033_);
lean_ctor_set(v_reuseFailAlloc_1049_, 1, v___x_1046_);
v___x_1048_ = v_reuseFailAlloc_1049_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
v_a_1017_ = v___x_1048_;
goto v___jp_1016_;
}
}
}
else
{
lean_object* v___x_1051_; lean_object* v___x_1053_; 
lean_dec(v_a_1013_);
lean_dec_ref(v_args_1012_);
v___x_1051_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppType_spec__9___redArg___closed__0);
if (v_isShared_1032_ == 0)
{
lean_ctor_set(v___x_1031_, 1, v___x_1043_);
v___x_1053_ = v___x_1031_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1058_; 
v_reuseFailAlloc_1058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1058_, 0, v_fst_1028_);
lean_ctor_set(v_reuseFailAlloc_1058_, 1, v___x_1043_);
v___x_1053_ = v_reuseFailAlloc_1058_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
lean_object* v___x_1055_; 
if (v_isShared_1027_ == 0)
{
lean_ctor_set(v___x_1026_, 1, v___x_1053_);
lean_ctor_set(v___x_1026_, 0, v___x_1051_);
v___x_1055_ = v___x_1026_;
goto v_reusejp_1054_;
}
else
{
lean_object* v_reuseFailAlloc_1057_; 
v_reuseFailAlloc_1057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1057_, 0, v___x_1051_);
lean_ctor_set(v_reuseFailAlloc_1057_, 1, v___x_1053_);
v___x_1055_ = v_reuseFailAlloc_1057_;
goto v_reusejp_1054_;
}
v_reusejp_1054_:
{
uint8_t v_tag_1056_; 
v_tag_1056_ = 0;
struct lean_results_1 _res = {v___x_1055_, v_tag_1056_};
return _res;
}
}
}
}
}
}
}
v___jp_1016_:
{
lean_object* v___x_1018_; lean_object* v___x_1019_; 
v___x_1018_ = lean_unsigned_to_nat(1u);
v___x_1019_ = lean_nat_add(v_a_1013_, v___x_1018_);
lean_dec(v_a_1013_);
v_a_1013_ = v___x_1019_;
v_b_1014_ = v_a_1017_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore_spec__0___redArg___boxed(lean_object* v_upperBound_1062_, lean_object* v_args_1063_, lean_object* v_a_1064_, lean_object* v_b_1065_, lean_object* v___y_1066_){
_start:
{
lean_object* v_res_1067_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore_spec__0___redArg(v_upperBound_1062_, v_args_1063_, v_a_1064_, v_b_1065_);
v_res_1067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1067_, 0, _res.v0);
}
lean_dec(v_upperBound_1062_);
return v_res_1067_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore(lean_object* v_fType_1068_, lean_object* v_args_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_){
_start:
{
lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___y_1081_; uint8_t v___y_1082_; 
v___x_1076_ = lean_array_get_size(v_args_1069_);
v___x_1077_ = lean_unsigned_to_nat(0u);
v___x_1078_ = lean_box(0);
v___x_1079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1079_, 0, v___x_1077_);
lean_ctor_set(v___x_1079_, 1, v_fType_1068_);
v___x_1080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1080_, 0, v___x_1078_);
lean_ctor_set(v___x_1080_, 1, v___x_1079_);
lean_inc_ref(v_args_1069_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore_spec__0___redArg(v___x_1076_, v_args_1069_, v___x_1077_, v___x_1080_);
v___y_1081_ = _res.v0;
v___y_1082_ = _res.v1;
}
if (v___y_1082_ == 0)
{
lean_object* v_fst_1083_; 
v_fst_1083_ = lean_ctor_get(v___y_1081_, 0);
if (!lean_is_scalar(v_fst_1083_))
{
lean_object* v_val_1090_; uint8_t v_tag_1091_; 
lean_inc_ref(v_fst_1083_);
lean_dec(v___y_1081_);
lean_dec_ref(v_args_1069_);
v_val_1090_ = lean_ctor_get(v_fst_1083_, 0);
lean_inc(v_val_1090_);
lean_dec_ref_known(v_fst_1083_, 1);
v_tag_1091_ = 0;
struct lean_results_1 _res = {v_val_1090_, v_tag_1091_};
return _res;
}
else
{
lean_object* v_snd_1084_; lean_object* v_fst_1085_; lean_object* v_snd_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; uint8_t v_tag_1089_; 
v_snd_1084_ = lean_ctor_get(v___y_1081_, 1);
lean_inc(v_snd_1084_);
lean_dec(v___y_1081_);
v_fst_1085_ = lean_ctor_get(v_snd_1084_, 0);
lean_inc(v_fst_1085_);
v_snd_1086_ = lean_ctor_get(v_snd_1084_, 1);
lean_inc(v_snd_1086_);
lean_dec(v_snd_1084_);
v___x_1087_ = l_Lean_Compiler_LCNF_instantiateRevRangeArgs___redArg(v_snd_1086_, v_fst_1085_, v___x_1076_, v_args_1069_);
lean_dec(v_fst_1085_);
lean_dec(v_snd_1086_);
v___x_1088_ = l_Lean_Expr_headBeta(v___x_1087_);
lean_dec_ref(v___x_1087_);
v_tag_1089_ = 0;
struct lean_results_1 _res = {v___x_1088_, v_tag_1089_};
return _res;
}
}
else
{
uint8_t v_tag_1092_; 
lean_dec_ref(v_args_1069_);
v_tag_1092_ = 1;
struct lean_results_1 _res = {v___y_1081_, v_tag_1092_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore___boxed(lean_object* v_fType_1093_, lean_object* v_args_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_){
_start:
{
lean_object* v_res_1101_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore(v_fType_1093_, v_args_1094_, v_a_1095_, v_a_1096_, v_a_1097_, v_a_1098_, v_a_1099_);
v_res_1101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1101_, 0, _res.v0);
}
lean_dec(v_a_1099_);
lean_dec_ref(v_a_1098_);
lean_dec(v_a_1097_);
lean_dec_ref(v_a_1096_);
lean_dec_ref(v_a_1095_);
return v_res_1101_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore_spec__0(lean_object* v_upperBound_1102_, lean_object* v_args_1103_, lean_object* v_inst_1104_, lean_object* v_R_1105_, lean_object* v_a_1106_, lean_object* v_b_1107_, lean_object* v_c_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore_spec__0___redArg(v_upperBound_1102_, v_args_1103_, v_a_1106_, v_b_1107_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore_spec__0___boxed(lean_object* v_upperBound_1117_, lean_object* v_args_1118_, lean_object* v_inst_1119_, lean_object* v_R_1120_, lean_object* v_a_1121_, lean_object* v_b_1122_, lean_object* v_c_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_){
_start:
{
lean_object* v_res_1130_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore_spec__0(v_upperBound_1117_, v_args_1118_, v_inst_1119_, v_R_1120_, v_a_1121_, v_b_1122_, v_c_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_);
v_res_1130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1130_, 0, _res.v0);
}
lean_dec(v___y_1128_);
lean_dec_ref(v___y_1127_);
lean_dec(v___y_1126_);
lean_dec_ref(v___y_1125_);
lean_dec_ref(v___y_1124_);
lean_dec(v_upperBound_1117_);
return v_res_1130_;
}
}
static lean_object* _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1131_; lean_object* v___x_1132_; 
v___x_1131_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__0, &l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__0);
v___x_1132_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1132_, 0, v___x_1131_);
return v___x_1132_;
}
}
static lean_object* _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; 
v___x_1133_ = lean_obj_once(&l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__0, &l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__0_once, _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__0);
v___x_1134_ = lean_unsigned_to_nat(0u);
v___x_1135_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1135_, 0, v___x_1134_);
lean_ctor_set(v___x_1135_, 1, v___x_1134_);
lean_ctor_set(v___x_1135_, 2, v___x_1134_);
lean_ctor_set(v___x_1135_, 3, v___x_1134_);
lean_ctor_set(v___x_1135_, 4, v___x_1133_);
lean_ctor_set(v___x_1135_, 5, v___x_1133_);
lean_ctor_set(v___x_1135_, 6, v___x_1133_);
lean_ctor_set(v___x_1135_, 7, v___x_1133_);
lean_ctor_set(v___x_1135_, 8, v___x_1133_);
lean_ctor_set(v___x_1135_, 9, v___x_1133_);
lean_ctor_set(v___x_1135_, 10, v___x_1133_);
return v___x_1135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg(lean_object* v_msg_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_){
_start:
{
lean_object* v_ref_1142_; lean_object* v___x_1143_; lean_object* v_env_1144_; lean_object* v___x_1145_; lean_object* v___y_1146_; uint8_t v___y_1147_; 
v_ref_1142_ = lean_ctor_get(v___y_1139_, 2);
v___x_1143_ = lean_st_ref_get(v___y_1140_);
v_env_1144_ = lean_ctor_get(v___x_1143_, 0);
lean_inc_ref(v_env_1144_);
lean_dec(v___x_1143_);
v___x_1145_ = lean_st_ref_get(v___y_1138_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_1137_);
v___y_1146_ = _res.v0;
v___y_1147_ = _res.v1;
}
if (v___y_1147_ == 0)
{
lean_object* v_lctx_1148_; lean_object* v___x_1150_; uint8_t v_isShared_1151_; uint8_t v_isSharedCheck_1162_; 
v_lctx_1148_ = lean_ctor_get(v___x_1145_, 0);
v_isSharedCheck_1162_ = !lean_is_exclusive(v___x_1145_);
if (v_isSharedCheck_1162_ == 0)
{
lean_object* v_unused_1163_; 
v_unused_1163_ = lean_ctor_get(v___x_1145_, 1);
lean_dec(v_unused_1163_);
v___x_1150_ = v___x_1145_;
v_isShared_1151_ = v_isSharedCheck_1162_;
goto v_resetjp_1149_;
}
else
{
lean_inc(v_lctx_1148_);
lean_dec(v___x_1145_);
v___x_1150_ = lean_box(0);
v_isShared_1151_ = v_isSharedCheck_1162_;
goto v_resetjp_1149_;
}
v_resetjp_1149_:
{
uint8_t v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1158_; 
v___x_1152_ = lean_unbox(v___y_1146_);
lean_dec(v___y_1146_);
v___x_1153_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_1148_, v___x_1152_);
lean_dec_ref(v_lctx_1148_);
v___x_1154_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1139_);
v___x_1155_ = lean_obj_once(&l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__1, &l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__1_once, _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__1);
v___x_1156_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1156_, 0, v_env_1144_);
lean_ctor_set(v___x_1156_, 1, v___x_1155_);
lean_ctor_set(v___x_1156_, 2, v___x_1153_);
lean_ctor_set(v___x_1156_, 3, v___x_1154_);
if (v_isShared_1151_ == 0)
{
lean_ctor_set_tag(v___x_1150_, 4);
lean_ctor_set(v___x_1150_, 1, v_msg_1136_);
lean_ctor_set(v___x_1150_, 0, v___x_1156_);
v___x_1158_ = v___x_1150_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1161_; 
v_reuseFailAlloc_1161_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1161_, 0, v___x_1156_);
lean_ctor_set(v_reuseFailAlloc_1161_, 1, v_msg_1136_);
v___x_1158_ = v_reuseFailAlloc_1161_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
lean_object* v___x_1159_; uint8_t v_tag_1160_; 
lean_inc(v_ref_1142_);
v___x_1159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1159_, 0, v_ref_1142_);
lean_ctor_set(v___x_1159_, 1, v___x_1158_);
v_tag_1160_ = 1;
struct lean_results_1 _res = {v___x_1159_, v_tag_1160_};
return _res;
}
}
}
else
{
uint8_t v_tag_1164_; 
lean_dec(v___x_1145_);
lean_dec_ref(v_env_1144_);
lean_dec_ref(v_msg_1136_);
v_tag_1164_ = 1;
struct lean_results_1 _res = {v___y_1146_, v_tag_1164_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___boxed(lean_object* v_msg_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_){
_start:
{
lean_object* v_res_1171_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg(v_msg_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_);
v_res_1171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1171_, 0, _res.v0);
}
lean_dec(v___y_1169_);
lean_dec_ref(v___y_1168_);
lean_dec(v___y_1167_);
lean_dec_ref(v___y_1166_);
return v_res_1171_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0(lean_object* v_00_u03b1_1172_, lean_object* v_msg_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_){
_start:
{
return l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg(v_msg_1173_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___boxed(lean_object* v_00_u03b1_1182_, lean_object* v_msg_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_){
_start:
{
lean_object* v_res_1190_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0(v_00_u03b1_1182_, v_msg_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_);
v_res_1190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1190_, 0, _res.v0);
}
lean_dec(v___y_1188_);
lean_dec_ref(v___y_1187_);
lean_dec(v___y_1186_);
lean_dec_ref(v___y_1185_);
lean_dec_ref(v___y_1184_);
return v_res_1190_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_1192_; lean_object* v___x_1193_; 
v___x_1192_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___closed__0));
v___x_1193_ = l_Lean_stringToMessageData(v___x_1192_);
return v___x_1193_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg(lean_object* v_upperBound_1194_, lean_object* v_s_1195_, lean_object* v_structName_1196_, lean_object* v_idx_1197_, lean_object* v_a_1198_, lean_object* v_b_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_){
_start:
{
lean_object* v_a_1207_; uint8_t v___x_1212_; 
v___x_1212_ = lean_nat_dec_lt(v_a_1198_, v_upperBound_1194_);
if (v___x_1212_ == 0)
{
uint8_t v_tag_1213_; 
lean_dec(v_a_1198_);
lean_dec(v_idx_1197_);
lean_dec(v_structName_1196_);
lean_dec(v_s_1195_);
v_tag_1213_ = 0;
struct lean_results_1 _res = {v_b_1199_, v_tag_1213_};
return _res;
}
else
{
lean_object* v_snd_1214_; lean_object* v___x_1216_; uint8_t v_isShared_1217_; uint8_t v_isSharedCheck_1246_; 
v_snd_1214_ = lean_ctor_get(v_b_1199_, 1);
v_isSharedCheck_1246_ = !lean_is_exclusive(v_b_1199_);
if (v_isSharedCheck_1246_ == 0)
{
lean_object* v_unused_1247_; 
v_unused_1247_ = lean_ctor_get(v_b_1199_, 0);
lean_dec(v_unused_1247_);
v___x_1216_ = v_b_1199_;
v_isShared_1217_ = v_isSharedCheck_1246_;
goto v_resetjp_1215_;
}
else
{
lean_inc(v_snd_1214_);
lean_dec(v_b_1199_);
v___x_1216_ = lean_box(0);
v_isShared_1217_ = v_isSharedCheck_1246_;
goto v_resetjp_1215_;
}
v_resetjp_1215_:
{
lean_object* v___x_1218_; 
v___x_1218_ = lean_box(0);
if (lean_obj_tag(v_snd_1214_) == 7)
{
lean_object* v_body_1219_; uint8_t v___x_1220_; 
v_body_1219_ = lean_ctor_get(v_snd_1214_, 2);
lean_inc_ref(v_body_1219_);
lean_dec_ref_known(v_snd_1214_, 3);
v___x_1220_ = l_Lean_Expr_hasLooseBVars(v_body_1219_);
if (v___x_1220_ == 0)
{
lean_object* v___x_1222_; 
if (v_isShared_1217_ == 0)
{
lean_ctor_set(v___x_1216_, 1, v_body_1219_);
lean_ctor_set(v___x_1216_, 0, v___x_1218_);
v___x_1222_ = v___x_1216_;
goto v_reusejp_1221_;
}
else
{
lean_object* v_reuseFailAlloc_1223_; 
v_reuseFailAlloc_1223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1223_, 0, v___x_1218_);
lean_ctor_set(v_reuseFailAlloc_1223_, 1, v_body_1219_);
v___x_1222_ = v_reuseFailAlloc_1223_;
goto v_reusejp_1221_;
}
v_reusejp_1221_:
{
v_a_1207_ = v___x_1222_;
goto v___jp_1206_;
}
}
else
{
lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1227_; 
v___x_1224_ = l_Lean_Compiler_LCNF_anyExpr;
v___x_1225_ = lean_expr_instantiate1(v_body_1219_, v___x_1224_);
lean_dec_ref(v_body_1219_);
if (v_isShared_1217_ == 0)
{
lean_ctor_set(v___x_1216_, 1, v___x_1225_);
lean_ctor_set(v___x_1216_, 0, v___x_1218_);
v___x_1227_ = v___x_1216_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v___x_1218_);
lean_ctor_set(v_reuseFailAlloc_1228_, 1, v___x_1225_);
v___x_1227_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
v_a_1207_ = v___x_1227_;
goto v___jp_1206_;
}
}
}
else
{
uint8_t v___x_1229_; 
v___x_1229_ = l_Lean_Expr_isErased(v_snd_1214_);
if (v___x_1229_ == 0)
{
lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___y_1235_; uint8_t v___y_1236_; 
v___x_1230_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___closed__1);
lean_inc(v_s_1195_);
v___x_1231_ = l_Lean_mkFVar(v_s_1195_);
lean_inc(v_idx_1197_);
lean_inc(v_structName_1196_);
v___x_1232_ = l_Lean_mkProj(v_structName_1196_, v_idx_1197_, v___x_1231_);
v___x_1233_ = l_Lean_indentExpr(v___x_1232_);
v___x_1234_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1234_, 0, v___x_1230_);
lean_ctor_set(v___x_1234_, 1, v___x_1233_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg(v___x_1234_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_);
v___y_1235_ = _res.v0;
v___y_1236_ = _res.v1;
}
if (v___y_1236_ == 0)
{
lean_object* v___x_1238_; 
lean_dec(v___y_1235_);
if (v_isShared_1217_ == 0)
{
lean_ctor_set(v___x_1216_, 0, v___x_1218_);
v___x_1238_ = v___x_1216_;
goto v_reusejp_1237_;
}
else
{
lean_object* v_reuseFailAlloc_1239_; 
v_reuseFailAlloc_1239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1239_, 0, v___x_1218_);
lean_ctor_set(v_reuseFailAlloc_1239_, 1, v_snd_1214_);
v___x_1238_ = v_reuseFailAlloc_1239_;
goto v_reusejp_1237_;
}
v_reusejp_1237_:
{
v_a_1207_ = v___x_1238_;
goto v___jp_1206_;
}
}
else
{
uint8_t v_tag_1240_; 
lean_del_object(v___x_1216_);
lean_dec(v_snd_1214_);
lean_dec(v_a_1198_);
lean_dec(v_idx_1197_);
lean_dec(v_structName_1196_);
lean_dec(v_s_1195_);
v_tag_1240_ = 1;
struct lean_results_1 _res = {v___y_1235_, v_tag_1240_};
return _res;
}
}
else
{
lean_object* v___x_1241_; lean_object* v___x_1243_; 
lean_dec(v_a_1198_);
lean_dec(v_idx_1197_);
lean_dec(v_structName_1196_);
lean_dec(v_s_1195_);
v___x_1241_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6___closed__0);
if (v_isShared_1217_ == 0)
{
lean_ctor_set(v___x_1216_, 0, v___x_1241_);
v___x_1243_ = v___x_1216_;
goto v_reusejp_1242_;
}
else
{
lean_object* v_reuseFailAlloc_1245_; 
v_reuseFailAlloc_1245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1245_, 0, v___x_1241_);
lean_ctor_set(v_reuseFailAlloc_1245_, 1, v_snd_1214_);
v___x_1243_ = v_reuseFailAlloc_1245_;
goto v_reusejp_1242_;
}
v_reusejp_1242_:
{
uint8_t v_tag_1244_; 
v_tag_1244_ = 0;
struct lean_results_1 _res = {v___x_1243_, v_tag_1244_};
return _res;
}
}
}
}
}
v___jp_1206_:
{
lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___x_1208_ = lean_unsigned_to_nat(1u);
v___x_1209_ = lean_nat_add(v_a_1198_, v___x_1208_);
lean_dec(v_a_1198_);
v_a_1198_ = v___x_1209_;
v_b_1199_ = v_a_1207_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___boxed(lean_object* v_upperBound_1248_, lean_object* v_s_1249_, lean_object* v_structName_1250_, lean_object* v_idx_1251_, lean_object* v_a_1252_, lean_object* v_b_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_){
_start:
{
lean_object* v_res_1260_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg(v_upperBound_1248_, v_s_1249_, v_structName_1250_, v_idx_1251_, v_a_1252_, v_b_1253_, v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_, v___y_1258_);
v_res_1260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1260_, 0, _res.v0);
}
lean_dec(v___y_1258_);
lean_dec_ref(v___y_1257_);
lean_dec(v___y_1256_);
lean_dec_ref(v___y_1255_);
lean_dec_ref(v___y_1254_);
lean_dec(v_upperBound_1248_);
return v_res_1260_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2___redArg(lean_object* v_upperBound_1261_, lean_object* v_s_1262_, lean_object* v_structName_1263_, lean_object* v_idx_1264_, lean_object* v_a_1265_, lean_object* v_b_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_){
_start:
{
lean_object* v_a_1274_; uint8_t v___x_1279_; 
v___x_1279_ = lean_nat_dec_lt(v_a_1265_, v_upperBound_1261_);
if (v___x_1279_ == 0)
{
uint8_t v_tag_1280_; 
lean_dec(v_idx_1264_);
lean_dec(v_structName_1263_);
lean_dec(v_s_1262_);
v_tag_1280_ = 0;
struct lean_results_1 _res = {v_b_1266_, v_tag_1280_};
return _res;
}
else
{
lean_object* v_snd_1281_; lean_object* v___x_1283_; uint8_t v_isShared_1284_; uint8_t v_isSharedCheck_1313_; 
v_snd_1281_ = lean_ctor_get(v_b_1266_, 1);
v_isSharedCheck_1313_ = !lean_is_exclusive(v_b_1266_);
if (v_isSharedCheck_1313_ == 0)
{
lean_object* v_unused_1314_; 
v_unused_1314_ = lean_ctor_get(v_b_1266_, 0);
lean_dec(v_unused_1314_);
v___x_1283_ = v_b_1266_;
v_isShared_1284_ = v_isSharedCheck_1313_;
goto v_resetjp_1282_;
}
else
{
lean_inc(v_snd_1281_);
lean_dec(v_b_1266_);
v___x_1283_ = lean_box(0);
v_isShared_1284_ = v_isSharedCheck_1313_;
goto v_resetjp_1282_;
}
v_resetjp_1282_:
{
lean_object* v___x_1285_; 
v___x_1285_ = lean_box(0);
if (lean_obj_tag(v_snd_1281_) == 7)
{
lean_object* v_body_1286_; uint8_t v___x_1287_; 
v_body_1286_ = lean_ctor_get(v_snd_1281_, 2);
lean_inc_ref(v_body_1286_);
lean_dec_ref_known(v_snd_1281_, 3);
v___x_1287_ = l_Lean_Expr_hasLooseBVars(v_body_1286_);
if (v___x_1287_ == 0)
{
lean_object* v___x_1289_; 
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 1, v_body_1286_);
lean_ctor_set(v___x_1283_, 0, v___x_1285_);
v___x_1289_ = v___x_1283_;
goto v_reusejp_1288_;
}
else
{
lean_object* v_reuseFailAlloc_1290_; 
v_reuseFailAlloc_1290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1290_, 0, v___x_1285_);
lean_ctor_set(v_reuseFailAlloc_1290_, 1, v_body_1286_);
v___x_1289_ = v_reuseFailAlloc_1290_;
goto v_reusejp_1288_;
}
v_reusejp_1288_:
{
v_a_1274_ = v___x_1289_;
goto v___jp_1273_;
}
}
else
{
lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1294_; 
v___x_1291_ = l_Lean_Compiler_LCNF_anyExpr;
v___x_1292_ = lean_expr_instantiate1(v_body_1286_, v___x_1291_);
lean_dec_ref(v_body_1286_);
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 1, v___x_1292_);
lean_ctor_set(v___x_1283_, 0, v___x_1285_);
v___x_1294_ = v___x_1283_;
goto v_reusejp_1293_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v___x_1285_);
lean_ctor_set(v_reuseFailAlloc_1295_, 1, v___x_1292_);
v___x_1294_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1293_;
}
v_reusejp_1293_:
{
v_a_1274_ = v___x_1294_;
goto v___jp_1273_;
}
}
}
else
{
uint8_t v___x_1296_; 
v___x_1296_ = l_Lean_Expr_isErased(v_snd_1281_);
if (v___x_1296_ == 0)
{
lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___y_1302_; uint8_t v___y_1303_; 
v___x_1297_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___closed__1);
lean_inc(v_s_1262_);
v___x_1298_ = l_Lean_mkFVar(v_s_1262_);
lean_inc(v_idx_1264_);
lean_inc(v_structName_1263_);
v___x_1299_ = l_Lean_mkProj(v_structName_1263_, v_idx_1264_, v___x_1298_);
v___x_1300_ = l_Lean_indentExpr(v___x_1299_);
v___x_1301_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1301_, 0, v___x_1297_);
lean_ctor_set(v___x_1301_, 1, v___x_1300_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg(v___x_1301_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_);
v___y_1302_ = _res.v0;
v___y_1303_ = _res.v1;
}
if (v___y_1303_ == 0)
{
lean_object* v___x_1305_; 
lean_dec(v___y_1302_);
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 0, v___x_1285_);
v___x_1305_ = v___x_1283_;
goto v_reusejp_1304_;
}
else
{
lean_object* v_reuseFailAlloc_1306_; 
v_reuseFailAlloc_1306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1306_, 0, v___x_1285_);
lean_ctor_set(v_reuseFailAlloc_1306_, 1, v_snd_1281_);
v___x_1305_ = v_reuseFailAlloc_1306_;
goto v_reusejp_1304_;
}
v_reusejp_1304_:
{
v_a_1274_ = v___x_1305_;
goto v___jp_1273_;
}
}
else
{
uint8_t v_tag_1307_; 
lean_del_object(v___x_1283_);
lean_dec(v_snd_1281_);
lean_dec(v_idx_1264_);
lean_dec(v_structName_1263_);
lean_dec(v_s_1262_);
v_tag_1307_ = 1;
struct lean_results_1 _res = {v___y_1302_, v_tag_1307_};
return _res;
}
}
else
{
lean_object* v___x_1308_; lean_object* v___x_1310_; 
lean_dec(v_idx_1264_);
lean_dec(v_structName_1263_);
lean_dec(v_s_1262_);
v___x_1308_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_InferType_Pure_inferForallType_go_spec__6___closed__0);
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 0, v___x_1308_);
v___x_1310_ = v___x_1283_;
goto v_reusejp_1309_;
}
else
{
lean_object* v_reuseFailAlloc_1312_; 
v_reuseFailAlloc_1312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1312_, 0, v___x_1308_);
lean_ctor_set(v_reuseFailAlloc_1312_, 1, v_snd_1281_);
v___x_1310_ = v_reuseFailAlloc_1312_;
goto v_reusejp_1309_;
}
v_reusejp_1309_:
{
uint8_t v_tag_1311_; 
v_tag_1311_ = 0;
struct lean_results_1 _res = {v___x_1310_, v_tag_1311_};
return _res;
}
}
}
}
}
v___jp_1273_:
{
lean_object* v___x_1275_; lean_object* v___x_1276_; 
v___x_1275_ = lean_unsigned_to_nat(1u);
v___x_1276_ = lean_nat_add(v_a_1265_, v___x_1275_);
return l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg(v_upperBound_1261_, v_s_1262_, v_structName_1263_, v_idx_1264_, v___x_1276_, v_a_1274_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_);
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2___redArg___boxed(lean_object* v_upperBound_1315_, lean_object* v_s_1316_, lean_object* v_structName_1317_, lean_object* v_idx_1318_, lean_object* v_a_1319_, lean_object* v_b_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_){
_start:
{
lean_object* v_res_1327_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2___redArg(v_upperBound_1315_, v_s_1316_, v_structName_1317_, v_idx_1318_, v_a_1319_, v_b_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v_res_1327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1327_, 0, _res.v0);
}
lean_dec(v___y_1325_);
lean_dec_ref(v___y_1324_);
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
lean_dec_ref(v___y_1321_);
lean_dec(v_a_1319_);
lean_dec(v_upperBound_1315_);
return v_res_1327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__7___redArg(lean_object* v_ref_1328_, lean_object* v_msg_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_){
_start:
{
lean_object* v_toCold_1336_; lean_object* v_currRecDepth_1337_; lean_object* v_ref_1338_; uint16_t v_optionFlags_1339_; uint8_t v_suppressElabErrors_1340_; uint8_t v_checkDeprecated_1341_; uint8_t v_isRecordingDeps_1342_; lean_object* v_ref_1343_; lean_object* v___x_1344_; lean_object* v___y_1345_; uint8_t v___y_1346_; 
v_toCold_1336_ = lean_ctor_get(v___y_1333_, 0);
v_currRecDepth_1337_ = lean_ctor_get(v___y_1333_, 1);
v_ref_1338_ = lean_ctor_get(v___y_1333_, 2);
v_optionFlags_1339_ = lean_ctor_get_uint16(v___y_1333_, sizeof(void*)*3);
v_suppressElabErrors_1340_ = lean_ctor_get_uint8(v___y_1333_, sizeof(void*)*3 + 2);
v_checkDeprecated_1341_ = lean_ctor_get_uint8(v___y_1333_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1342_ = lean_ctor_get_uint8(v___y_1333_, sizeof(void*)*3 + 4);
v_ref_1343_ = l_Lean_replaceRef(v_ref_1328_, v_ref_1338_);
lean_inc(v_currRecDepth_1337_);
lean_inc_ref(v_toCold_1336_);
v___x_1344_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1344_, 0, v_toCold_1336_);
lean_ctor_set(v___x_1344_, 1, v_currRecDepth_1337_);
lean_ctor_set(v___x_1344_, 2, v_ref_1343_);
lean_ctor_set_uint16(v___x_1344_, sizeof(void*)*3, v_optionFlags_1339_);
lean_ctor_set_uint8(v___x_1344_, sizeof(void*)*3 + 2, v_suppressElabErrors_1340_);
lean_ctor_set_uint8(v___x_1344_, sizeof(void*)*3 + 3, v_checkDeprecated_1341_);
lean_ctor_set_uint8(v___x_1344_, sizeof(void*)*3 + 4, v_isRecordingDeps_1342_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg(v_msg_1329_, v___y_1331_, v___y_1332_, v___x_1344_, v___y_1334_);
v___y_1345_ = _res.v0;
v___y_1346_ = _res.v1;
}
lean_dec_ref_known(v___x_1344_, 3);
struct lean_results_1 _res = {v___y_1345_, v___y_1346_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object* v_ref_1347_, lean_object* v_msg_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_){
_start:
{
lean_object* v_res_1355_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__7___redArg(v_ref_1347_, v_msg_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_);
v_res_1355_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1355_, 0, _res.v0);
}
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
lean_dec(v___y_1351_);
lean_dec_ref(v___y_1350_);
lean_dec_ref(v___y_1349_);
lean_dec(v_ref_1347_);
return v_res_1355_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1356_ = lean_box(1);
v___x_1357_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__3, &l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__3_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__3);
v___x_1358_ = lean_obj_once(&l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__0, &l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__0_once, _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__0);
v___x_1359_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1359_, 0, v___x_1358_);
lean_ctor_set(v___x_1359_, 1, v___x_1357_);
lean_ctor_set(v___x_1359_, 2, v___x_1356_);
return v___x_1359_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__2(void){
_start:
{
lean_object* v___x_1361_; lean_object* v___x_1362_; 
v___x_1361_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__1));
v___x_1362_ = l_Lean_stringToMessageData(v___x_1361_);
return v___x_1362_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__4(void){
_start:
{
lean_object* v___x_1364_; lean_object* v___x_1365_; 
v___x_1364_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__3));
v___x_1365_ = l_Lean_stringToMessageData(v___x_1364_);
return v___x_1365_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__6(void){
_start:
{
lean_object* v___x_1367_; lean_object* v___x_1368_; 
v___x_1367_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__5));
v___x_1368_ = l_Lean_stringToMessageData(v___x_1367_);
return v___x_1368_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__8(void){
_start:
{
lean_object* v___x_1370_; lean_object* v___x_1371_; 
v___x_1370_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__7));
v___x_1371_ = l_Lean_stringToMessageData(v___x_1370_);
return v___x_1371_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__10(void){
_start:
{
lean_object* v___x_1373_; lean_object* v___x_1374_; 
v___x_1373_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__9));
v___x_1374_ = l_Lean_stringToMessageData(v___x_1373_);
return v___x_1374_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__12(void){
_start:
{
lean_object* v___x_1376_; lean_object* v___x_1377_; 
v___x_1376_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__11));
v___x_1377_ = l_Lean_stringToMessageData(v___x_1376_);
return v___x_1377_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__14(void){
_start:
{
lean_object* v___x_1379_; lean_object* v___x_1380_; 
v___x_1379_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__13));
v___x_1380_ = l_Lean_stringToMessageData(v___x_1379_);
return v___x_1380_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__16(void){
_start:
{
lean_object* v___x_1382_; lean_object* v___x_1383_; 
v___x_1382_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__15));
v___x_1383_ = l_Lean_stringToMessageData(v___x_1382_);
return v___x_1383_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__18(void){
_start:
{
lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1385_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__17));
v___x_1386_ = l_Lean_stringToMessageData(v___x_1385_);
return v___x_1386_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__20(void){
_start:
{
lean_object* v___x_1388_; lean_object* v___x_1389_; 
v___x_1388_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__19));
v___x_1389_ = l_Lean_stringToMessageData(v___x_1388_);
return v___x_1389_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__22(void){
_start:
{
lean_object* v___x_1391_; lean_object* v___x_1392_; 
v___x_1391_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__21));
v___x_1392_ = l_Lean_stringToMessageData(v___x_1391_);
return v___x_1392_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg(lean_object* v_msg_1393_, lean_object* v_declHint_1394_, lean_object* v___y_1395_){
_start:
{
lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v_env_1399_; uint8_t v___x_1400_; 
v___x_1397_ = lean_box(0);
v___x_1398_ = lean_st_ref_get(v___y_1395_);
v_env_1399_ = lean_ctor_get(v___x_1398_, 0);
lean_inc_ref(v_env_1399_);
lean_dec(v___x_1398_);
v___x_1400_ = l_Lean_Name_isAnonymous(v_declHint_1394_);
if (v___x_1400_ == 0)
{
uint8_t v_isExporting_1401_; 
v_isExporting_1401_ = lean_ctor_get_uint8(v_env_1399_, sizeof(void*)*13);
if (v_isExporting_1401_ == 0)
{
uint8_t v_tag_1402_; 
lean_dec_ref(v_env_1399_);
lean_dec(v_declHint_1394_);
v_tag_1402_ = 0;
struct lean_results_1 _res = {v_msg_1393_, v_tag_1402_};
return _res;
}
else
{
lean_object* v___x_1403_; uint8_t v___x_1404_; 
lean_inc_ref(v_env_1399_);
v___x_1403_ = l_Lean_Environment_setExporting(v_env_1399_, v___x_1400_);
v___x_1404_ = l_Lean_Environment_contains(v___x_1403_, v_declHint_1394_, v_isExporting_1401_);
if (v___x_1404_ == 0)
{
uint8_t v_tag_1405_; 
lean_dec_ref(v___x_1403_);
lean_dec_ref(v_env_1399_);
lean_dec(v_declHint_1394_);
v_tag_1405_ = 0;
struct lean_results_1 _res = {v_msg_1393_, v_tag_1405_};
return _res;
}
else
{
lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v_c_1411_; lean_object* v___x_1412_; 
v___x_1406_ = lean_obj_once(&l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__1, &l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__1_once, _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__1);
v___x_1407_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__0);
v___x_1408_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1403_);
v___x_1409_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1409_, 0, v___x_1403_);
lean_ctor_set(v___x_1409_, 1, v___x_1406_);
lean_ctor_set(v___x_1409_, 2, v___x_1407_);
lean_ctor_set(v___x_1409_, 3, v___x_1408_);
lean_inc(v_declHint_1394_);
v___x_1410_ = l_Lean_MessageData_ofConstName(v_declHint_1394_, v___x_1400_);
v_c_1411_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1411_, 0, v___x_1409_);
lean_ctor_set(v_c_1411_, 1, v___x_1410_);
v___x_1412_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1403_, v_declHint_1394_);
lean_dec_ref(v___x_1403_);
if (!lean_is_scalar(v___x_1412_))
{
lean_object* v_val_1420_; lean_object* v___x_1421_; lean_object* v_modules_1422_; lean_object* v_moduleNames_1423_; lean_object* v_mod_1424_; uint8_t v___x_1437_; 
v_val_1420_ = lean_ctor_get(v___x_1412_, 0);
lean_inc(v_val_1420_);
lean_dec_ref_known(v___x_1412_, 1);
v___x_1421_ = l_Lean_Environment_header(v_env_1399_);
lean_dec_ref(v_env_1399_);
v_modules_1422_ = lean_ctor_get(v___x_1421_, 3);
lean_inc_ref(v_modules_1422_);
v_moduleNames_1423_ = lean_ctor_get(v___x_1421_, 4);
lean_inc_ref(v_moduleNames_1423_);
lean_dec_ref(v___x_1421_);
v_mod_1424_ = lean_array_get(v___x_1397_, v_moduleNames_1423_, v_val_1420_);
lean_dec_ref(v_moduleNames_1423_);
v___x_1437_ = l_Lean_isPrivateName(v_declHint_1394_);
lean_dec(v_declHint_1394_);
if (v___x_1437_ == 0)
{
lean_object* v___x_1438_; uint8_t v___x_1439_; 
v___x_1438_ = lean_array_get_size(v_modules_1422_);
v___x_1439_ = lean_nat_dec_lt(v_val_1420_, v___x_1438_);
if (v___x_1439_ == 0)
{
lean_dec_ref(v_modules_1422_);
lean_dec(v_val_1420_);
goto v___jp_1425_;
}
else
{
lean_object* v___x_1440_; lean_object* v_toImport_1441_; uint8_t v_isExported_1442_; 
v___x_1440_ = lean_array_fget(v_modules_1422_, v_val_1420_);
lean_dec(v_val_1420_);
lean_dec_ref(v_modules_1422_);
v_toImport_1441_ = lean_ctor_get(v___x_1440_, 0);
lean_inc_ref(v_toImport_1441_);
lean_dec(v___x_1440_);
v_isExported_1442_ = lean_ctor_get_uint8(v_toImport_1441_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1441_);
if (v_isExported_1442_ == 0)
{
goto v___jp_1425_;
}
else
{
lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; uint8_t v_tag_1456_; 
v___x_1443_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__12);
v___x_1444_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1444_, 0, v___x_1443_);
lean_ctor_set(v___x_1444_, 1, v_c_1411_);
v___x_1445_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__14);
v___x_1446_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1446_, 0, v___x_1444_);
lean_ctor_set(v___x_1446_, 1, v___x_1445_);
v___x_1447_ = l_Lean_MessageData_ofName(v_mod_1424_);
lean_inc_ref(v___x_1447_);
v___x_1448_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1448_, 0, v___x_1446_);
lean_ctor_set(v___x_1448_, 1, v___x_1447_);
v___x_1449_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__16);
v___x_1450_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1450_, 0, v___x_1448_);
lean_ctor_set(v___x_1450_, 1, v___x_1449_);
v___x_1451_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1451_, 0, v___x_1450_);
lean_ctor_set(v___x_1451_, 1, v___x_1447_);
v___x_1452_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__18);
v___x_1453_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1453_, 0, v___x_1451_);
lean_ctor_set(v___x_1453_, 1, v___x_1452_);
v___x_1454_ = l_Lean_MessageData_note(v___x_1453_);
v___x_1455_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1455_, 0, v_msg_1393_);
lean_ctor_set(v___x_1455_, 1, v___x_1454_);
v_tag_1456_ = 0;
struct lean_results_1 _res = {v___x_1455_, v_tag_1456_};
return _res;
}
}
}
else
{
lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; uint8_t v_tag_1467_; 
lean_dec_ref(v_modules_1422_);
lean_dec(v_val_1420_);
v___x_1457_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__2);
v___x_1458_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1458_, 0, v___x_1457_);
lean_ctor_set(v___x_1458_, 1, v_c_1411_);
v___x_1459_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__20);
v___x_1460_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1458_);
lean_ctor_set(v___x_1460_, 1, v___x_1459_);
v___x_1461_ = l_Lean_MessageData_ofName(v_mod_1424_);
v___x_1462_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1462_, 0, v___x_1460_);
lean_ctor_set(v___x_1462_, 1, v___x_1461_);
v___x_1463_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__22);
v___x_1464_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1464_, 0, v___x_1462_);
lean_ctor_set(v___x_1464_, 1, v___x_1463_);
v___x_1465_ = l_Lean_MessageData_note(v___x_1464_);
v___x_1466_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1466_, 0, v_msg_1393_);
lean_ctor_set(v___x_1466_, 1, v___x_1465_);
v_tag_1467_ = 0;
struct lean_results_1 _res = {v___x_1466_, v_tag_1467_};
return _res;
}
v___jp_1425_:
{
lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; uint8_t v_tag_1436_; 
v___x_1426_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__6);
v___x_1427_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1427_, 0, v___x_1426_);
lean_ctor_set(v___x_1427_, 1, v_c_1411_);
v___x_1428_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__8);
v___x_1429_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1429_, 0, v___x_1427_);
lean_ctor_set(v___x_1429_, 1, v___x_1428_);
v___x_1430_ = l_Lean_MessageData_ofName(v_mod_1424_);
v___x_1431_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1431_, 0, v___x_1429_);
lean_ctor_set(v___x_1431_, 1, v___x_1430_);
v___x_1432_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__10);
v___x_1433_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1433_, 0, v___x_1431_);
lean_ctor_set(v___x_1433_, 1, v___x_1432_);
v___x_1434_ = l_Lean_MessageData_note(v___x_1433_);
v___x_1435_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1435_, 0, v_msg_1393_);
lean_ctor_set(v___x_1435_, 1, v___x_1434_);
v_tag_1436_ = 0;
struct lean_results_1 _res = {v___x_1435_, v_tag_1436_};
return _res;
}
}
else
{
lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; uint8_t v_tag_1419_; 
lean_dec_ref(v_env_1399_);
lean_dec(v_declHint_1394_);
v___x_1413_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__2);
v___x_1414_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1414_, 0, v___x_1413_);
lean_ctor_set(v___x_1414_, 1, v_c_1411_);
v___x_1415_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___closed__4);
v___x_1416_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1416_, 0, v___x_1414_);
lean_ctor_set(v___x_1416_, 1, v___x_1415_);
v___x_1417_ = l_Lean_MessageData_note(v___x_1416_);
v___x_1418_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1418_, 0, v_msg_1393_);
lean_ctor_set(v___x_1418_, 1, v___x_1417_);
v_tag_1419_ = 0;
struct lean_results_1 _res = {v___x_1418_, v_tag_1419_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1468_; 
lean_dec_ref(v_env_1399_);
lean_dec(v_declHint_1394_);
v_tag_1468_ = 0;
struct lean_results_1 _res = {v_msg_1393_, v_tag_1468_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg___boxed(lean_object* v_msg_1469_, lean_object* v_declHint_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_){
_start:
{
lean_object* v_res_1473_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg(v_msg_1469_, v_declHint_1470_, v___y_1471_);
v_res_1473_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1473_, 0, _res.v0);
}
lean_dec(v___y_1471_);
return v_res_1473_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6(lean_object* v_msg_1474_, lean_object* v_declHint_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_){
_start:
{
lean_object* v___y_1482_; uint8_t v___y_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; uint8_t v_tag_1486_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg(v_msg_1474_, v_declHint_1475_, v___y_1480_);
v___y_1482_ = _res.v0;
v___y_1483_ = _res.v1;
}
v___x_1484_ = l_Lean_unknownIdentifierMessageTag;
v___x_1485_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1484_);
lean_ctor_set(v___x_1485_, 1, v___y_1482_);
v_tag_1486_ = 0;
struct lean_results_1 _res = {v___x_1485_, v_tag_1486_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6___boxed(lean_object* v_msg_1487_, lean_object* v_declHint_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_){
_start:
{
lean_object* v_res_1495_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6(v_msg_1487_, v_declHint_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_);
v_res_1495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1495_, 0, _res.v0);
}
lean_dec(v___y_1493_);
lean_dec_ref(v___y_1492_);
lean_dec(v___y_1491_);
lean_dec_ref(v___y_1490_);
lean_dec_ref(v___y_1489_);
return v_res_1495_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4___redArg(lean_object* v_ref_1496_, lean_object* v_msg_1497_, lean_object* v_declHint_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_){
_start:
{
lean_object* v___y_1505_; uint8_t v___y_1506_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6(v_msg_1497_, v_declHint_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_);
v___y_1505_ = _res.v0;
v___y_1506_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__7___redArg(v_ref_1496_, v___y_1505_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_ref_1509_, lean_object* v_msg_1510_, lean_object* v_declHint_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_){
_start:
{
lean_object* v_res_1518_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4___redArg(v_ref_1509_, v_msg_1510_, v_declHint_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_, v___y_1516_);
v_res_1518_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1518_, 0, _res.v0);
}
lean_dec(v___y_1516_);
lean_dec_ref(v___y_1515_);
lean_dec(v___y_1514_);
lean_dec_ref(v___y_1513_);
lean_dec_ref(v___y_1512_);
lean_dec(v_ref_1509_);
return v_res_1518_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_1520_; lean_object* v___x_1521_; 
v___x_1520_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__0));
v___x_1521_ = l_Lean_stringToMessageData(v___x_1520_);
return v___x_1521_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_1523_; lean_object* v___x_1524_; 
v___x_1523_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__2));
v___x_1524_ = l_Lean_stringToMessageData(v___x_1523_);
return v___x_1524_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg(lean_object* v_ref_1525_, lean_object* v_constName_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_){
_start:
{
lean_object* v___x_1533_; uint8_t v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; 
v___x_1533_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__1);
v___x_1534_ = 0;
lean_inc(v_constName_1526_);
v___x_1535_ = l_Lean_MessageData_ofConstName(v_constName_1526_, v___x_1534_);
v___x_1536_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1536_, 0, v___x_1533_);
lean_ctor_set(v___x_1536_, 1, v___x_1535_);
v___x_1537_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___closed__3);
v___x_1538_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1538_, 0, v___x_1536_);
lean_ctor_set(v___x_1538_, 1, v___x_1537_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4___redArg(v_ref_1525_, v___x_1538_, v_constName_1526_, v___y_1527_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_ref_1541_, lean_object* v_constName_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_){
_start:
{
lean_object* v_res_1549_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg(v_ref_1541_, v_constName_1542_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_, v___y_1547_);
v_res_1549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1549_, 0, _res.v0);
}
lean_dec(v___y_1547_);
lean_dec_ref(v___y_1546_);
lean_dec(v___y_1545_);
lean_dec_ref(v___y_1544_);
lean_dec_ref(v___y_1543_);
lean_dec(v_ref_1541_);
return v_res_1549_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1___redArg(lean_object* v_constName_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_){
_start:
{
lean_object* v_ref_1557_; 
v_ref_1557_ = lean_ctor_get(v___y_1554_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg(v_ref_1557_, v_constName_1550_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1___redArg___boxed(lean_object* v_constName_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_){
_start:
{
lean_object* v_res_1567_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1___redArg(v_constName_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
v_res_1567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1567_, 0, _res.v0);
}
lean_dec(v___y_1565_);
lean_dec_ref(v___y_1564_);
lean_dec(v___y_1563_);
lean_dec_ref(v___y_1562_);
lean_dec_ref(v___y_1561_);
return v_res_1567_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1(lean_object* v_constName_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_){
_start:
{
lean_object* v___x_1575_; lean_object* v_env_1576_; uint8_t v___x_1577_; lean_object* v___x_1578_; 
v___x_1575_ = lean_st_ref_get(v___y_1573_);
v_env_1576_ = lean_ctor_get(v___x_1575_, 0);
lean_inc_ref(v_env_1576_);
lean_dec(v___x_1575_);
v___x_1577_ = 0;
v___x_1578_ = l_Lean_Environment_find_x3f(v_env_1576_, v_constName_1568_, v___x_1577_);
lean_dec_ref(v_env_1576_);
if (!lean_is_scalar(v___x_1578_))
{
lean_object* v_val_1581_; uint8_t v_tag_1582_; 
lean_dec(v_constName_1568_);
v_val_1581_ = lean_ctor_get(v___x_1578_, 0);
lean_inc(v_val_1581_);
lean_dec_ref_known(v___x_1578_, 1);
v_tag_1582_ = 0;
struct lean_results_1 _res = {v_val_1581_, v_tag_1582_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1___redArg(v_constName_1568_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1___boxed(lean_object* v_constName_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_){
_start:
{
lean_object* v_res_1590_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1(v_constName_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_);
v_res_1590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1590_, 0, _res.v0);
}
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
lean_dec(v___y_1586_);
lean_dec_ref(v___y_1585_);
lean_dec_ref(v___y_1584_);
return v_res_1590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferProjType(lean_object* v_structName_1591_, lean_object* v_idx_1592_, lean_object* v_s_1593_, lean_object* v_a_1594_, lean_object* v_a_1595_, lean_object* v_a_1596_, lean_object* v_a_1597_, lean_object* v_a_1598_){
_start:
{
lean_object* v___y_1601_; lean_object* v___y_1602_; lean_object* v___y_1603_; lean_object* v___y_1604_; lean_object* v___y_1605_; lean_object* v___y_1613_; uint8_t v___y_1614_; 
lean_inc(v_s_1593_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_getType(v_s_1593_, v_a_1594_, v_a_1595_, v_a_1596_, v_a_1597_, v_a_1598_);
v___y_1613_ = _res.v0;
v___y_1614_ = _res.v1;
}
if (v___y_1614_ == 0)
{
lean_object* v___x_1615_; uint8_t v___x_1616_; 
v___x_1615_ = l_Lean_Expr_headBeta(v___y_1613_);
lean_dec(v___y_1613_);
v___x_1616_ = l_Lean_Expr_isErased(v___x_1615_);
if (v___x_1616_ == 0)
{
uint8_t v___x_1617_; 
v___x_1617_ = l_Lean_Expr_isAny(v___x_1615_);
if (v___x_1617_ == 0)
{
lean_object* v___x_1618_; 
v___x_1618_ = l_Lean_Expr_getAppFn(v___x_1615_);
if (lean_ptr_tag(v___x_1618_) == 4)
{
lean_object* v_declName_1619_; lean_object* v_us_1620_; lean_object* v___x_1621_; lean_object* v_env_1622_; lean_object* v___x_1623_; 
v_declName_1619_ = lean_ctor_get(v___x_1618_, 0);
lean_inc(v_declName_1619_);
v_us_1620_ = lean_ctor_get(v___x_1618_, 1);
lean_inc(v_us_1620_);
lean_dec_ref_known(v___x_1618_, 2);
v___x_1621_ = lean_st_ref_get(v_a_1598_);
v_env_1622_ = lean_ctor_get(v___x_1621_, 0);
lean_inc_ref(v_env_1622_);
lean_dec(v___x_1621_);
v___x_1623_ = l_Lean_Environment_find_x3f(v_env_1622_, v_declName_1619_, v___x_1617_);
lean_dec(v_declName_1619_);
lean_dec_ref(v_env_1622_);
if (!lean_is_scalar(v___x_1623_))
{
lean_object* v_val_1624_; 
v_val_1624_ = lean_ctor_get(v___x_1623_, 0);
lean_inc(v_val_1624_);
lean_dec_ref_known(v___x_1623_, 1);
if (lean_obj_tag(v_val_1624_) == 5)
{
lean_object* v_val_1625_; lean_object* v_ctors_1626_; 
v_val_1625_ = lean_ctor_get(v_val_1624_, 0);
lean_inc_ref(v_val_1625_);
lean_dec_ref_known(v_val_1624_, 1);
v_ctors_1626_ = lean_ctor_get(v_val_1625_, 4);
lean_inc(v_ctors_1626_);
if (lean_obj_tag(v_ctors_1626_) == 1)
{
lean_object* v_tail_1627_; 
v_tail_1627_ = lean_ctor_get(v_ctors_1626_, 1);
if (lean_obj_tag(v_tail_1627_) == 0)
{
lean_object* v_numParams_1628_; lean_object* v_numIndices_1629_; lean_object* v_head_1630_; lean_object* v___x_1632_; uint8_t v_isShared_1633_; uint8_t v_isSharedCheck_1672_; 
v_numParams_1628_ = lean_ctor_get(v_val_1625_, 1);
lean_inc(v_numParams_1628_);
v_numIndices_1629_ = lean_ctor_get(v_val_1625_, 2);
lean_inc(v_numIndices_1629_);
lean_dec_ref(v_val_1625_);
v_head_1630_ = lean_ctor_get(v_ctors_1626_, 0);
v_isSharedCheck_1672_ = !lean_is_exclusive(v_ctors_1626_);
if (v_isSharedCheck_1672_ == 0)
{
lean_object* v_unused_1673_; 
v_unused_1673_ = lean_ctor_get(v_ctors_1626_, 1);
lean_dec(v_unused_1673_);
v___x_1632_ = v_ctors_1626_;
v_isShared_1633_ = v_isSharedCheck_1672_;
goto v_resetjp_1631_;
}
else
{
lean_inc(v_head_1630_);
lean_dec(v_ctors_1626_);
v___x_1632_ = lean_box(0);
v_isShared_1633_ = v_isSharedCheck_1672_;
goto v_resetjp_1631_;
}
v_resetjp_1631_:
{
lean_object* v___y_1634_; uint8_t v___y_1635_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1(v_head_1630_, v_a_1594_, v_a_1595_, v_a_1596_, v_a_1597_, v_a_1598_);
v___y_1634_ = _res.v0;
v___y_1635_ = _res.v1;
}
if (v___y_1635_ == 0)
{
if (lean_obj_tag(v___y_1634_) == 6)
{
lean_object* v_val_1636_; lean_object* v___y_1638_; uint8_t v___x_1667_; 
v_val_1636_ = lean_ctor_get(v___y_1634_, 0);
lean_inc_ref(v_val_1636_);
lean_dec_ref_known(v___y_1634_, 1);
v___x_1667_ = l_Lean_Expr_isApp(v___x_1615_);
if (v___x_1667_ == 0)
{
lean_object* v___x_1668_; 
lean_dec_ref(v___x_1615_);
v___x_1668_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferForallType___closed__0));
v___y_1638_ = v___x_1668_;
goto v___jp_1637_;
}
else
{
lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1669_ = l_Lean_Expr_getAppNumArgs(v___x_1615_);
v___x_1670_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1669_, v___x_1615_);
lean_dec_ref(v___x_1615_);
lean_dec(v___x_1669_);
v___y_1638_ = v___x_1670_;
goto v___jp_1637_;
}
v___jp_1637_:
{
lean_object* v___x_1639_; lean_object* v___x_1640_; uint8_t v___x_1641_; 
v___x_1639_ = lean_nat_add(v_numParams_1628_, v_numIndices_1629_);
lean_dec(v_numIndices_1629_);
v___x_1640_ = lean_array_get_size(v___y_1638_);
v___x_1641_ = lean_nat_dec_eq(v___x_1639_, v___x_1640_);
lean_dec(v___x_1639_);
if (v___x_1641_ == 0)
{
lean_dec_ref(v___y_1638_);
lean_dec_ref(v_val_1636_);
lean_del_object(v___x_1632_);
lean_dec(v_numParams_1628_);
lean_dec(v_us_1620_);
v___y_1601_ = v_a_1594_;
v___y_1602_ = v_a_1595_;
v___y_1603_ = v_a_1596_;
v___y_1604_ = v_a_1597_;
v___y_1605_ = v_a_1598_;
goto v___jp_1600_;
}
else
{
lean_object* v_toConstantVal_1642_; lean_object* v_name_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___y_1649_; uint8_t v___y_1650_; 
v_toConstantVal_1642_ = lean_ctor_get(v_val_1636_, 0);
lean_inc_ref(v_toConstantVal_1642_);
lean_dec_ref(v_val_1636_);
v_name_1643_ = lean_ctor_get(v_toConstantVal_1642_, 0);
lean_inc(v_name_1643_);
lean_dec_ref(v_toConstantVal_1642_);
v___x_1644_ = l_Lean_mkConst(v_name_1643_, v_us_1620_);
v___x_1645_ = lean_unsigned_to_nat(0u);
v___x_1646_ = l_Array_toSubarray___redArg(v___y_1638_, v___x_1645_, v_numParams_1628_);
v___x_1647_ = l_Subarray_copy___redArg(v___x_1646_);
v___x_1648_ = l_Lean_mkAppN(v___x_1644_, v___x_1647_);
lean_dec_ref(v___x_1647_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferAppType(v___x_1648_, v_a_1594_, v_a_1595_, v_a_1596_, v_a_1597_, v_a_1598_);
v___y_1649_ = _res.v0;
v___y_1650_ = _res.v1;
}
lean_dec_ref(v___x_1648_);
if (v___y_1650_ == 0)
{
lean_object* v___x_1651_; lean_object* v___x_1653_; 
v___x_1651_ = lean_box(0);
if (v_isShared_1633_ == 0)
{
lean_ctor_set_tag(v___x_1632_, 0);
lean_ctor_set(v___x_1632_, 1, v___y_1649_);
lean_ctor_set(v___x_1632_, 0, v___x_1651_);
v___x_1653_ = v___x_1632_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v___x_1651_);
lean_ctor_set(v_reuseFailAlloc_1666_, 1, v___y_1649_);
v___x_1653_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
lean_object* v___y_1654_; uint8_t v___y_1655_; 
lean_inc(v_structName_1591_);
lean_inc(v_s_1593_);
lean_inc(v_idx_1592_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2___redArg(v_idx_1592_, v_s_1593_, v_structName_1591_, v_idx_1592_, v___x_1645_, v___x_1653_, v_a_1594_, v_a_1595_, v_a_1596_, v_a_1597_, v_a_1598_);
v___y_1654_ = _res.v0;
v___y_1655_ = _res.v1;
}
if (v___y_1655_ == 0)
{
lean_object* v_fst_1656_; 
v_fst_1656_ = lean_ctor_get(v___y_1654_, 0);
if (!lean_is_scalar(v_fst_1656_))
{
lean_object* v_val_1663_; uint8_t v_tag_1664_; 
lean_inc_ref(v_fst_1656_);
lean_dec(v___y_1654_);
lean_dec(v_s_1593_);
lean_dec(v_idx_1592_);
lean_dec(v_structName_1591_);
v_val_1663_ = lean_ctor_get(v_fst_1656_, 0);
lean_inc(v_val_1663_);
lean_dec_ref_known(v_fst_1656_, 1);
v_tag_1664_ = 0;
struct lean_results_1 _res = {v_val_1663_, v_tag_1664_};
return _res;
}
else
{
lean_object* v_snd_1657_; 
v_snd_1657_ = lean_ctor_get(v___y_1654_, 1);
lean_inc(v_snd_1657_);
lean_dec(v___y_1654_);
if (lean_obj_tag(v_snd_1657_) == 7)
{
lean_object* v_binderType_1658_; uint8_t v_tag_1659_; 
lean_dec(v_s_1593_);
lean_dec(v_idx_1592_);
lean_dec(v_structName_1591_);
v_binderType_1658_ = lean_ctor_get(v_snd_1657_, 1);
lean_inc_ref(v_binderType_1658_);
lean_dec_ref_known(v_snd_1657_, 3);
v_tag_1659_ = 0;
struct lean_results_1 _res = {v_binderType_1658_, v_tag_1659_};
return _res;
}
else
{
uint8_t v___x_1660_; 
v___x_1660_ = l_Lean_Expr_isErased(v_snd_1657_);
lean_dec(v_snd_1657_);
if (v___x_1660_ == 0)
{
v___y_1601_ = v_a_1594_;
v___y_1602_ = v_a_1595_;
v___y_1603_ = v_a_1596_;
v___y_1604_ = v_a_1597_;
v___y_1605_ = v_a_1598_;
goto v___jp_1600_;
}
else
{
lean_object* v___x_1661_; uint8_t v_tag_1662_; 
lean_dec(v_s_1593_);
lean_dec(v_idx_1592_);
lean_dec(v_structName_1591_);
v___x_1661_ = l_Lean_Compiler_LCNF_erasedExpr;
v_tag_1662_ = 0;
struct lean_results_1 _res = {v___x_1661_, v_tag_1662_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1665_; 
lean_dec(v_s_1593_);
lean_dec(v_idx_1592_);
lean_dec(v_structName_1591_);
v_tag_1665_ = 1;
struct lean_results_1 _res = {v___y_1654_, v_tag_1665_};
return _res;
}
}
}
else
{
lean_del_object(v___x_1632_);
lean_dec(v_s_1593_);
lean_dec(v_idx_1592_);
lean_dec(v_structName_1591_);
struct lean_results_1 _res = {v___y_1649_, v___y_1650_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_1634_);
lean_del_object(v___x_1632_);
lean_dec(v_numIndices_1629_);
lean_dec(v_numParams_1628_);
lean_dec(v_us_1620_);
lean_dec_ref(v___x_1615_);
v___y_1601_ = v_a_1594_;
v___y_1602_ = v_a_1595_;
v___y_1603_ = v_a_1596_;
v___y_1604_ = v_a_1597_;
v___y_1605_ = v_a_1598_;
goto v___jp_1600_;
}
}
else
{
uint8_t v_tag_1671_; 
lean_del_object(v___x_1632_);
lean_dec(v_numIndices_1629_);
lean_dec(v_numParams_1628_);
lean_dec(v_us_1620_);
lean_dec_ref(v___x_1615_);
lean_dec(v_s_1593_);
lean_dec(v_idx_1592_);
lean_dec(v_structName_1591_);
v_tag_1671_ = 1;
struct lean_results_1 _res = {v___y_1634_, v_tag_1671_};
return _res;
}
}
}
else
{
lean_dec_ref_known(v_ctors_1626_, 2);
lean_dec_ref(v_val_1625_);
lean_dec(v_us_1620_);
lean_dec_ref(v___x_1615_);
v___y_1601_ = v_a_1594_;
v___y_1602_ = v_a_1595_;
v___y_1603_ = v_a_1596_;
v___y_1604_ = v_a_1597_;
v___y_1605_ = v_a_1598_;
goto v___jp_1600_;
}
}
else
{
lean_dec(v_ctors_1626_);
lean_dec_ref(v_val_1625_);
lean_dec(v_us_1620_);
lean_dec_ref(v___x_1615_);
v___y_1601_ = v_a_1594_;
v___y_1602_ = v_a_1595_;
v___y_1603_ = v_a_1596_;
v___y_1604_ = v_a_1597_;
v___y_1605_ = v_a_1598_;
goto v___jp_1600_;
}
}
else
{
lean_dec(v_val_1624_);
lean_dec(v_us_1620_);
lean_dec_ref(v___x_1615_);
v___y_1601_ = v_a_1594_;
v___y_1602_ = v_a_1595_;
v___y_1603_ = v_a_1596_;
v___y_1604_ = v_a_1597_;
v___y_1605_ = v_a_1598_;
goto v___jp_1600_;
}
}
else
{
lean_dec(v_us_1620_);
lean_dec_ref(v___x_1615_);
v___y_1601_ = v_a_1594_;
v___y_1602_ = v_a_1595_;
v___y_1603_ = v_a_1596_;
v___y_1604_ = v_a_1597_;
v___y_1605_ = v_a_1598_;
goto v___jp_1600_;
}
}
else
{
lean_dec_ref(v___x_1618_);
lean_dec_ref(v___x_1615_);
v___y_1601_ = v_a_1594_;
v___y_1602_ = v_a_1595_;
v___y_1603_ = v_a_1596_;
v___y_1604_ = v_a_1597_;
v___y_1605_ = v_a_1598_;
goto v___jp_1600_;
}
}
else
{
lean_object* v___x_1674_; uint8_t v_tag_1675_; 
lean_dec_ref(v___x_1615_);
lean_dec(v_s_1593_);
lean_dec(v_idx_1592_);
lean_dec(v_structName_1591_);
v___x_1674_ = l_Lean_Compiler_LCNF_anyExpr;
v_tag_1675_ = 0;
struct lean_results_1 _res = {v___x_1674_, v_tag_1675_};
return _res;
}
}
else
{
lean_object* v___x_1676_; uint8_t v_tag_1677_; 
lean_dec_ref(v___x_1615_);
lean_dec(v_s_1593_);
lean_dec(v_idx_1592_);
lean_dec(v_structName_1591_);
v___x_1676_ = l_Lean_Compiler_LCNF_erasedExpr;
v_tag_1677_ = 0;
struct lean_results_1 _res = {v___x_1676_, v_tag_1677_};
return _res;
}
}
else
{
lean_dec(v_s_1593_);
lean_dec(v_idx_1592_);
lean_dec(v_structName_1591_);
struct lean_results_1 _res = {v___y_1613_, v___y_1614_};
return _res;
}
v___jp_1600_:
{
lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; 
v___x_1606_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg___closed__1);
v___x_1607_ = l_Lean_mkFVar(v_s_1593_);
v___x_1608_ = l_Lean_mkProj(v_structName_1591_, v_idx_1592_, v___x_1607_);
v___x_1609_ = l_Lean_indentExpr(v___x_1608_);
v___x_1610_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1610_, 0, v___x_1606_);
lean_ctor_set(v___x_1610_, 1, v___x_1609_);
return l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg(v___x_1610_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferProjType___boxed(lean_object* v_structName_1678_, lean_object* v_idx_1679_, lean_object* v_s_1680_, lean_object* v_a_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_, lean_object* v_a_1684_, lean_object* v_a_1685_, lean_object* v_a_1686_){
_start:
{
lean_object* v_res_1687_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferProjType(v_structName_1678_, v_idx_1679_, v_s_1680_, v_a_1681_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_);
v_res_1687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1687_, 0, _res.v0);
}
lean_dec(v_a_1685_);
lean_dec_ref(v_a_1684_);
lean_dec(v_a_1683_);
lean_dec_ref(v_a_1682_);
lean_dec_ref(v_a_1681_);
return v_res_1687_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2(lean_object* v_upperBound_1688_, lean_object* v_s_1689_, lean_object* v_structName_1690_, lean_object* v_idx_1691_, lean_object* v_inst_1692_, lean_object* v_R_1693_, lean_object* v_a_1694_, lean_object* v_b_1695_, lean_object* v_c_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2___redArg(v_upperBound_1688_, v_s_1689_, v_structName_1690_, v_idx_1691_, v_a_1694_, v_b_1695_, v___y_1697_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2___boxed(lean_object* v_upperBound_1705_, lean_object* v_s_1706_, lean_object* v_structName_1707_, lean_object* v_idx_1708_, lean_object* v_inst_1709_, lean_object* v_R_1710_, lean_object* v_a_1711_, lean_object* v_b_1712_, lean_object* v_c_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_){
_start:
{
lean_object* v_res_1720_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2(v_upperBound_1705_, v_s_1706_, v_structName_1707_, v_idx_1708_, v_inst_1709_, v_R_1710_, v_a_1711_, v_b_1712_, v_c_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_);
v_res_1720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1720_, 0, _res.v0);
}
lean_dec(v___y_1718_);
lean_dec_ref(v___y_1717_);
lean_dec(v___y_1716_);
lean_dec_ref(v___y_1715_);
lean_dec_ref(v___y_1714_);
lean_dec(v_a_1711_);
lean_dec(v_upperBound_1705_);
return v_res_1720_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1(lean_object* v_00_u03b1_1721_, lean_object* v_constName_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1___redArg(v_constName_1722_, v___y_1723_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1___boxed(lean_object* v_00_u03b1_1731_, lean_object* v_constName_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_){
_start:
{
lean_object* v_res_1739_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1(v_00_u03b1_1731_, v_constName_1732_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_);
v_res_1739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1739_, 0, _res.v0);
}
lean_dec(v___y_1737_);
lean_dec_ref(v___y_1736_);
lean_dec(v___y_1735_);
lean_dec_ref(v___y_1734_);
lean_dec_ref(v___y_1733_);
return v_res_1739_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3(lean_object* v_upperBound_1740_, lean_object* v_s_1741_, lean_object* v_structName_1742_, lean_object* v_idx_1743_, lean_object* v_inst_1744_, lean_object* v_R_1745_, lean_object* v_a_1746_, lean_object* v_b_1747_, lean_object* v_c_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___redArg(v_upperBound_1740_, v_s_1741_, v_structName_1742_, v_idx_1743_, v_a_1746_, v_b_1747_, v___y_1749_, v___y_1750_, v___y_1751_, v___y_1752_, v___y_1753_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3___boxed(lean_object* v_upperBound_1757_, lean_object* v_s_1758_, lean_object* v_structName_1759_, lean_object* v_idx_1760_, lean_object* v_inst_1761_, lean_object* v_R_1762_, lean_object* v_a_1763_, lean_object* v_b_1764_, lean_object* v_c_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_){
_start:
{
lean_object* v_res_1772_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__2_spec__3(v_upperBound_1757_, v_s_1758_, v_structName_1759_, v_idx_1760_, v_inst_1761_, v_R_1762_, v_a_1763_, v_b_1764_, v_c_1765_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_);
v_res_1772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1772_, 0, _res.v0);
}
lean_dec(v___y_1770_);
lean_dec_ref(v___y_1769_);
lean_dec(v___y_1768_);
lean_dec_ref(v___y_1767_);
lean_dec_ref(v___y_1766_);
lean_dec(v_upperBound_1757_);
return v_res_1772_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2(lean_object* v_00_u03b1_1773_, lean_object* v_ref_1774_, lean_object* v_constName_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___redArg(v_ref_1774_, v_constName_1775_, v___y_1776_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1784_, lean_object* v_ref_1785_, lean_object* v_constName_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_){
_start:
{
lean_object* v_res_1793_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2(v_00_u03b1_1784_, v_ref_1785_, v_constName_1786_, v___y_1787_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v_res_1793_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1793_, 0, _res.v0);
}
lean_dec(v___y_1791_);
lean_dec_ref(v___y_1790_);
lean_dec(v___y_1789_);
lean_dec_ref(v___y_1788_);
lean_dec_ref(v___y_1787_);
lean_dec(v_ref_1785_);
return v_res_1793_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4(lean_object* v_00_u03b1_1794_, lean_object* v_ref_1795_, lean_object* v_msg_1796_, lean_object* v_declHint_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4___redArg(v_ref_1795_, v_msg_1796_, v_declHint_1797_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b1_1806_, lean_object* v_ref_1807_, lean_object* v_msg_1808_, lean_object* v_declHint_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_){
_start:
{
lean_object* v_res_1816_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4(v_00_u03b1_1806_, v_ref_1807_, v_msg_1808_, v_declHint_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_, v___y_1814_);
v_res_1816_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1816_, 0, _res.v0);
}
lean_dec(v___y_1814_);
lean_dec_ref(v___y_1813_);
lean_dec(v___y_1812_);
lean_dec_ref(v___y_1811_);
lean_dec_ref(v___y_1810_);
lean_dec(v_ref_1807_);
return v_res_1816_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7(lean_object* v_msg_1817_, lean_object* v_declHint_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___redArg(v_msg_1817_, v_declHint_1818_, v___y_1823_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7___boxed(lean_object* v_msg_1827_, lean_object* v_declHint_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_){
_start:
{
lean_object* v_res_1835_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__6_spec__7(v_msg_1827_, v_declHint_1828_, v___y_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
v_res_1835_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1835_, 0, _res.v0);
}
lean_dec(v___y_1833_);
lean_dec_ref(v___y_1832_);
lean_dec(v___y_1831_);
lean_dec_ref(v___y_1830_);
lean_dec_ref(v___y_1829_);
return v_res_1835_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__7(lean_object* v_00_u03b1_1836_, lean_object* v_ref_1837_, lean_object* v_msg_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__7___redArg(v_ref_1837_, v_msg_1838_, v___y_1839_, v___y_1840_, v___y_1841_, v___y_1842_, v___y_1843_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__7___boxed(lean_object* v_00_u03b1_1847_, lean_object* v_ref_1848_, lean_object* v_msg_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_){
_start:
{
lean_object* v_res_1856_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__1_spec__1_spec__2_spec__4_spec__7(v_00_u03b1_1847_, v_ref_1848_, v_msg_1849_, v___y_1850_, v___y_1851_, v___y_1852_, v___y_1853_, v___y_1854_);
v_res_1856_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1856_, 0, _res.v0);
}
lean_dec(v___y_1854_);
lean_dec_ref(v___y_1853_);
lean_dec(v___y_1852_);
lean_dec_ref(v___y_1851_);
lean_dec_ref(v___y_1850_);
lean_dec(v_ref_1848_);
return v_res_1856_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_InferType_Pure_inferLetValueType(lean_object* v_e_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_){
_start:
{
switch(lean_obj_tag(v_e_1857_))
{
case 0:
{
lean_object* v_value_1864_; lean_object* v___x_1865_; uint8_t v_tag_1866_; 
v_value_1864_ = lean_ctor_get(v_e_1857_, 0);
lean_inc_ref(v_value_1864_);
lean_dec_ref_known(v_e_1857_, 1);
v___x_1865_ = l_Lean_Compiler_LCNF_InferType_Pure_inferLitValueType(v_value_1864_);
lean_dec_ref(v_value_1864_);
v_tag_1866_ = 0;
struct lean_results_1 _res = {v___x_1865_, v_tag_1866_};
return _res;
}
case 1:
{
lean_object* v___x_1867_; uint8_t v_tag_1868_; 
v___x_1867_ = l_Lean_Compiler_LCNF_erasedExpr;
v_tag_1868_ = 0;
struct lean_results_1 _res = {v___x_1867_, v_tag_1868_};
return _res;
}
case 2:
{
lean_object* v_typeName_1869_; lean_object* v_idx_1870_; lean_object* v_struct_1871_; 
v_typeName_1869_ = lean_ctor_get(v_e_1857_, 0);
lean_inc(v_typeName_1869_);
v_idx_1870_ = lean_ctor_get(v_e_1857_, 1);
lean_inc(v_idx_1870_);
v_struct_1871_ = lean_ctor_get(v_e_1857_, 2);
lean_inc(v_struct_1871_);
lean_dec_ref_known(v_e_1857_, 3);
return l_Lean_Compiler_LCNF_InferType_Pure_inferProjType(v_typeName_1869_, v_idx_1870_, v_struct_1871_, v_a_1858_, v_a_1859_, v_a_1860_, v_a_1861_, v_a_1862_);
}
case 3:
{
lean_object* v_declName_1874_; lean_object* v_us_1875_; lean_object* v_args_1876_; lean_object* v___y_1877_; uint8_t v___y_1878_; 
v_declName_1874_ = lean_ctor_get(v_e_1857_, 0);
lean_inc(v_declName_1874_);
v_us_1875_ = lean_ctor_get(v_e_1857_, 1);
lean_inc(v_us_1875_);
v_args_1876_ = lean_ctor_get(v_e_1857_, 2);
lean_inc_ref(v_args_1876_);
lean_dec_ref_known(v_e_1857_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferConstType(v_declName_1874_, v_us_1875_, v_a_1859_, v_a_1860_, v_a_1861_, v_a_1862_);
v___y_1877_ = _res.v0;
v___y_1878_ = _res.v1;
}
lean_dec(v_us_1875_);
if (v___y_1878_ == 0)
{
return l_Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore(v___y_1877_, v_args_1876_, v_a_1858_, v_a_1859_, v_a_1860_, v_a_1861_, v_a_1862_);
}
else
{
lean_dec_ref(v_args_1876_);
struct lean_results_1 _res = {v___y_1877_, v___y_1878_};
return _res;
}
}
case 4:
{
lean_object* v_fvarId_1881_; lean_object* v_args_1882_; lean_object* v___y_1883_; uint8_t v___y_1884_; 
v_fvarId_1881_ = lean_ctor_get(v_e_1857_, 0);
lean_inc(v_fvarId_1881_);
v_args_1882_ = lean_ctor_get(v_e_1857_, 1);
lean_inc_ref(v_args_1882_);
lean_dec_ref_known(v_e_1857_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_getType(v_fvarId_1881_, v_a_1858_, v_a_1859_, v_a_1860_, v_a_1861_, v_a_1862_);
v___y_1883_ = _res.v0;
v___y_1884_ = _res.v1;
}
if (v___y_1884_ == 0)
{
return l_Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore(v___y_1883_, v_args_1882_, v_a_1858_, v_a_1859_, v_a_1860_, v_a_1861_, v_a_1862_);
}
else
{
lean_dec_ref(v_args_1882_);
struct lean_results_1 _res = {v___y_1883_, v___y_1884_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_InferType_Pure_inferLetValueType___boxed(lean_object* v_e_1887_, lean_object* v_a_1888_, lean_object* v_a_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_){
_start:
{
lean_object* v_res_1894_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_inferLetValueType(v_e_1887_, v_a_1888_, v_a_1889_, v_a_1890_, v_a_1891_, v_a_1892_);
v_res_1894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1894_, 0, _res.v0);
}
lean_dec(v_a_1892_);
lean_dec_ref(v_a_1891_);
lean_dec(v_a_1890_);
lean_dec_ref(v_a_1889_);
lean_dec_ref(v_a_1888_);
return v_res_1894_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_inferType(lean_object* v_e_1895_, lean_object* v_a_1896_, lean_object* v_a_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_){
_start:
{
lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; 
v___x_1901_ = lean_unsigned_to_nat(32u);
v___x_1902_ = lean_mk_empty_array_with_capacity(v___x_1901_);
lean_dec_ref(v___x_1902_);
v___x_1903_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4, &l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4);
return l_Lean_Compiler_LCNF_InferType_Pure_inferType(v_e_1895_, v___x_1903_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inferType___boxed(lean_object* v_e_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_, lean_object* v_a_1909_, lean_object* v_a_1910_, lean_object* v_a_1911_){
_start:
{
lean_object* v_res_1912_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_inferType(v_e_1906_, v_a_1907_, v_a_1908_, v_a_1909_, v_a_1910_);
v_res_1912_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1912_, 0, _res.v0);
}
lean_dec(v_a_1910_);
lean_dec_ref(v_a_1909_);
lean_dec(v_a_1908_);
lean_dec_ref(v_a_1907_);
return v_res_1912_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_inferAppType_spec__0(lean_object* v_msg_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_){
_start:
{
lean_object* v___x_1919_; lean_object* v_toApplicative_1920_; lean_object* v_toFunctor_1921_; lean_object* v_toSeq_1922_; lean_object* v_toSeqLeft_1923_; lean_object* v_toSeqRight_1924_; lean_object* v___f_1925_; lean_object* v___f_1926_; lean_object* v___f_1927_; lean_object* v___f_1928_; lean_object* v___x_1929_; lean_object* v___f_1930_; lean_object* v___f_1931_; lean_object* v___f_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___f_1938_; lean_object* v___x_148__overap_1939_; lean_object* v___x_1940_; 
v___x_1919_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1, &l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1);
v_toApplicative_1920_ = lean_ctor_get(v___x_1919_, 0);
v_toFunctor_1921_ = lean_ctor_get(v_toApplicative_1920_, 0);
v_toSeq_1922_ = lean_ctor_get(v_toApplicative_1920_, 2);
v_toSeqLeft_1923_ = lean_ctor_get(v_toApplicative_1920_, 3);
v_toSeqRight_1924_ = lean_ctor_get(v_toApplicative_1920_, 4);
v___f_1925_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__2));
v___f_1926_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1921_, 2);
v___f_1927_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1927_, 0, v_toFunctor_1921_);
v___f_1928_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1928_, 0, v_toFunctor_1921_);
v___x_1929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1929_, 0, v___f_1927_);
lean_ctor_set(v___x_1929_, 1, v___f_1928_);
lean_inc(v_toSeqRight_1924_);
v___f_1930_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1930_, 0, v_toSeqRight_1924_);
lean_inc(v_toSeqLeft_1923_);
v___f_1931_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1931_, 0, v_toSeqLeft_1923_);
lean_inc(v_toSeq_1922_);
v___f_1932_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1932_, 0, v_toSeq_1922_);
v___x_1933_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1933_, 0, v___x_1929_);
lean_ctor_set(v___x_1933_, 1, v___f_1925_);
lean_ctor_set(v___x_1933_, 2, v___f_1932_);
lean_ctor_set(v___x_1933_, 3, v___f_1931_);
lean_ctor_set(v___x_1933_, 4, v___f_1930_);
v___x_1934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1934_, 0, v___x_1933_);
lean_ctor_set(v___x_1934_, 1, v___f_1926_);
v___x_1935_ = l_StateRefT_x27_instMonad___redArg(v___x_1934_);
v___x_1936_ = l_Lean_instInhabitedExpr;
v___x_1937_ = l_instInhabitedOfMonad___redArg(v___x_1935_, v___x_1936_);
v___f_1938_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1938_, 0, v___x_1937_);
v___x_148__overap_1939_ = lean_panic_fn_borrowed(v___f_1938_, v_msg_1913_);
lean_dec_ref(v___f_1938_);
lean_inc(v___y_1917_);
lean_inc_ref(v___y_1916_);
lean_inc(v___y_1915_);
lean_inc_ref(v___y_1914_);
v___x_1940_ = lean_apply_5(v___x_148__overap_1939_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1940_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1940_);
lean_dec_ref(v___x_1940_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_inferAppType_spec__0___boxed(lean_object* v_msg_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_){
_start:
{
lean_object* v_res_1947_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_inferAppType_spec__0(v_msg_1941_, v___y_1942_, v___y_1943_, v___y_1944_, v___y_1945_);
v_res_1947_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1947_, 0, _res.v0);
}
lean_dec(v___y_1945_);
lean_dec_ref(v___y_1944_);
lean_dec(v___y_1943_);
lean_dec_ref(v___y_1942_);
return v_res_1947_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_inferAppType___closed__2(void){
_start:
{
lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; 
v___x_1950_ = ((lean_object*)(l_Lean_Compiler_LCNF_inferAppType___closed__1));
v___x_1951_ = lean_unsigned_to_nat(15u);
v___x_1952_ = lean_unsigned_to_nat(261u);
v___x_1953_ = ((lean_object*)(l_Lean_Compiler_LCNF_inferAppType___closed__0));
v___x_1954_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__0));
v___x_1955_ = l_mkPanicMessageWithDecl(v___x_1954_, v___x_1953_, v___x_1952_, v___x_1951_, v___x_1950_);
return v___x_1955_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_inferAppType(uint8_t v_pu_1956_, lean_object* v_fnType_1957_, lean_object* v_args_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_){
_start:
{
if (v_pu_1956_ == 0)
{
lean_object* v___x_1964_; 
v___x_1964_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4, &l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4);
return l_Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore(v_fnType_1957_, v_args_1958_, v___x_1964_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
}
else
{
lean_object* v___x_1967_; 
lean_dec_ref(v_args_1958_);
lean_dec_ref(v_fnType_1957_);
v___x_1967_ = lean_obj_once(&l_Lean_Compiler_LCNF_inferAppType___closed__2, &l_Lean_Compiler_LCNF_inferAppType___closed__2_once, _init_l_Lean_Compiler_LCNF_inferAppType___closed__2);
return l_panic___at___00Lean_Compiler_LCNF_inferAppType_spec__0(v___x_1967_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_inferAppType___boxed(lean_object* v_pu_1970_, lean_object* v_fnType_1971_, lean_object* v_args_1972_, lean_object* v_a_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_){
_start:
{
uint8_t v_pu_boxed_1978_; lean_object* v_res_1979_; 
v_pu_boxed_1978_ = lean_unbox(v_pu_1970_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_inferAppType(v_pu_boxed_1978_, v_fnType_1971_, v_args_1972_, v_a_1973_, v_a_1974_, v_a_1975_, v_a_1976_);
v_res_1979_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1979_, 0, _res.v0);
}
lean_dec(v_a_1976_);
lean_dec_ref(v_a_1975_);
lean_dec(v_a_1974_);
lean_dec_ref(v_a_1973_);
return v_res_1979_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Arg_inferType___closed__1(void){
_start:
{
lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; 
v___x_1981_ = ((lean_object*)(l_Lean_Compiler_LCNF_inferAppType___closed__1));
v___x_1982_ = lean_unsigned_to_nat(15u);
v___x_1983_ = lean_unsigned_to_nat(266u);
v___x_1984_ = ((lean_object*)(l_Lean_Compiler_LCNF_Arg_inferType___closed__0));
v___x_1985_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__0));
v___x_1986_ = l_mkPanicMessageWithDecl(v___x_1985_, v___x_1984_, v___x_1983_, v___x_1982_, v___x_1981_);
return v___x_1986_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Arg_inferType(uint8_t v_pu_1987_, lean_object* v_arg_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_){
_start:
{
if (v_pu_1987_ == 0)
{
lean_object* v___x_1994_; 
v___x_1994_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4, &l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4);
return l_Lean_Compiler_LCNF_InferType_Pure_inferArgType(v_arg_1988_, v___x_1994_, v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_);
}
else
{
lean_object* v___x_1997_; 
lean_dec(v_arg_1988_);
v___x_1997_ = lean_obj_once(&l_Lean_Compiler_LCNF_Arg_inferType___closed__1, &l_Lean_Compiler_LCNF_Arg_inferType___closed__1_once, _init_l_Lean_Compiler_LCNF_Arg_inferType___closed__1);
return l_panic___at___00Lean_Compiler_LCNF_inferAppType_spec__0(v___x_1997_, v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_inferType___boxed(lean_object* v_pu_2000_, lean_object* v_arg_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_, lean_object* v_a_2004_, lean_object* v_a_2005_, lean_object* v_a_2006_){
_start:
{
uint8_t v_pu_boxed_2007_; lean_object* v_res_2008_; 
v_pu_boxed_2007_ = lean_unbox(v_pu_2000_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Arg_inferType(v_pu_boxed_2007_, v_arg_2001_, v_a_2002_, v_a_2003_, v_a_2004_, v_a_2005_);
v_res_2008_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2008_, 0, _res.v0);
}
lean_dec(v_a_2005_);
lean_dec_ref(v_a_2004_);
lean_dec(v_a_2003_);
lean_dec_ref(v_a_2002_);
return v_res_2008_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_LetValue_inferType___closed__1(void){
_start:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; 
v___x_2010_ = ((lean_object*)(l_Lean_Compiler_LCNF_inferAppType___closed__1));
v___x_2011_ = lean_unsigned_to_nat(15u);
v___x_2012_ = lean_unsigned_to_nat(271u);
v___x_2013_ = ((lean_object*)(l_Lean_Compiler_LCNF_LetValue_inferType___closed__0));
v___x_2014_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__0));
v___x_2015_ = l_mkPanicMessageWithDecl(v___x_2014_, v___x_2013_, v___x_2012_, v___x_2011_, v___x_2010_);
return v___x_2015_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetValue_inferType(uint8_t v_pu_2016_, lean_object* v_e_2017_, lean_object* v_a_2018_, lean_object* v_a_2019_, lean_object* v_a_2020_, lean_object* v_a_2021_){
_start:
{
if (v_pu_2016_ == 0)
{
lean_object* v___x_2023_; 
v___x_2023_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4, &l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4);
return l_Lean_Compiler_LCNF_InferType_Pure_inferLetValueType(v_e_2017_, v___x_2023_, v_a_2018_, v_a_2019_, v_a_2020_, v_a_2021_);
}
else
{
lean_object* v___x_2026_; 
lean_dec(v_e_2017_);
v___x_2026_ = lean_obj_once(&l_Lean_Compiler_LCNF_LetValue_inferType___closed__1, &l_Lean_Compiler_LCNF_LetValue_inferType___closed__1_once, _init_l_Lean_Compiler_LCNF_LetValue_inferType___closed__1);
return l_panic___at___00Lean_Compiler_LCNF_inferAppType_spec__0(v___x_2026_, v_a_2018_, v_a_2019_, v_a_2020_, v_a_2021_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_inferType___boxed(lean_object* v_pu_2029_, lean_object* v_e_2030_, lean_object* v_a_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_){
_start:
{
uint8_t v_pu_boxed_2036_; lean_object* v_res_2037_; 
v_pu_boxed_2036_ = lean_unbox(v_pu_2029_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetValue_inferType(v_pu_boxed_2036_, v_e_2030_, v_a_2031_, v_a_2032_, v_a_2033_, v_a_2034_);
v_res_2037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2037_, 0, _res.v0);
}
lean_dec(v_a_2034_);
lean_dec_ref(v_a_2033_);
lean_dec(v_a_2032_);
lean_dec_ref(v_a_2031_);
return v_res_2037_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Code_inferType___closed__1(void){
_start:
{
lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; 
v___x_2039_ = ((lean_object*)(l_Lean_Compiler_LCNF_inferAppType___closed__1));
v___x_2040_ = lean_unsigned_to_nat(15u);
v___x_2041_ = lean_unsigned_to_nat(282u);
v___x_2042_ = ((lean_object*)(l_Lean_Compiler_LCNF_Code_inferType___closed__0));
v___x_2043_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__0));
v___x_2044_ = l_mkPanicMessageWithDecl(v___x_2043_, v___x_2042_, v___x_2041_, v___x_2040_, v___x_2039_);
return v___x_2044_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Code_inferType(uint8_t v_pu_2045_, lean_object* v_code_2046_, lean_object* v_a_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_, lean_object* v_a_2050_){
_start:
{
if (v_pu_2045_ == 0)
{
switch(lean_ptr_tag(v_code_2046_))
{
case 3:
{
lean_object* v_fvarId_2052_; lean_object* v_args_2053_; lean_object* v___y_2054_; uint8_t v___y_2055_; 
v_fvarId_2052_ = lean_ctor_get(v_code_2046_, 0);
lean_inc(v_fvarId_2052_);
v_args_2053_ = lean_ctor_get(v_code_2046_, 1);
lean_inc_ref(v_args_2053_);
lean_dec_ref_known(v_code_2046_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_fvarId_2052_, v_a_2047_, v_a_2048_, v_a_2049_, v_a_2050_);
v___y_2054_ = _res.v0;
v___y_2055_ = _res.v1;
}
if (v___y_2055_ == 0)
{
lean_object* v___x_2056_; 
v___x_2056_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4, &l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4);
return l_Lean_Compiler_LCNF_InferType_Pure_inferAppTypeCore(v___y_2054_, v_args_2053_, v___x_2056_, v_a_2047_, v_a_2048_, v_a_2049_, v_a_2050_);
}
else
{
lean_dec_ref(v_args_2053_);
struct lean_results_1 _res = {v___y_2054_, v___y_2055_};
return _res;
}
}
case 4:
{
lean_object* v_cases_2059_; lean_object* v_resultType_2060_; uint8_t v_tag_2061_; 
v_cases_2059_ = lean_ctor_get(v_code_2046_, 0);
lean_inc_ref(v_cases_2059_);
lean_dec_ref_known(v_code_2046_, 1);
v_resultType_2060_ = lean_ctor_get(v_cases_2059_, 1);
lean_inc_ref(v_resultType_2060_);
lean_dec_ref(v_cases_2059_);
v_tag_2061_ = 0;
struct lean_results_1 _res = {v_resultType_2060_, v_tag_2061_};
return _res;
}
case 5:
{
lean_object* v_fvarId_2062_; 
v_fvarId_2062_ = lean_ctor_get(v_code_2046_, 0);
lean_inc(v_fvarId_2062_);
lean_dec_ref_known(v_code_2046_, 1);
return l_Lean_Compiler_LCNF_getType(v_fvarId_2062_, v_a_2047_, v_a_2048_, v_a_2049_, v_a_2050_);
}
case 6:
{
lean_object* v_type_2065_; uint8_t v_tag_2066_; 
v_type_2065_ = lean_ctor_get(v_code_2046_, 0);
lean_inc_ref(v_type_2065_);
lean_dec_ref_known(v_code_2046_, 1);
v_tag_2066_ = 0;
struct lean_results_1 _res = {v_type_2065_, v_tag_2066_};
return _res;
}
default: 
{
lean_object* v_k_2067_; 
v_k_2067_ = lean_ctor_get(v_code_2046_, 1);
lean_inc_ref(v_k_2067_);
lean_dec_ref(v_code_2046_);
v_code_2046_ = v_k_2067_;
goto _start;
}
}
}
else
{
lean_object* v___x_2070_; 
lean_dec_ref(v_code_2046_);
v___x_2070_ = lean_obj_once(&l_Lean_Compiler_LCNF_Code_inferType___closed__1, &l_Lean_Compiler_LCNF_Code_inferType___closed__1_once, _init_l_Lean_Compiler_LCNF_Code_inferType___closed__1);
return l_panic___at___00Lean_Compiler_LCNF_inferAppType_spec__0(v___x_2070_, v_a_2047_, v_a_2048_, v_a_2049_, v_a_2050_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_inferType___boxed(lean_object* v_pu_2073_, lean_object* v_code_2074_, lean_object* v_a_2075_, lean_object* v_a_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_, lean_object* v_a_2079_){
_start:
{
uint8_t v_pu_boxed_2080_; lean_object* v_res_2081_; 
v_pu_boxed_2080_ = lean_unbox(v_pu_2073_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_inferType(v_pu_boxed_2080_, v_code_2074_, v_a_2075_, v_a_2076_, v_a_2077_, v_a_2078_);
v_res_2081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2081_, 0, _res.v0);
}
lean_dec(v_a_2078_);
lean_dec_ref(v_a_2077_);
lean_dec(v_a_2076_);
lean_dec_ref(v_a_2075_);
return v_res_2081_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Code_inferParamType(uint8_t v_pu_2082_, lean_object* v_params_2083_, lean_object* v_code_2084_, lean_object* v_a_2085_, lean_object* v_a_2086_, lean_object* v_a_2087_, lean_object* v_a_2088_){
_start:
{
lean_object* v___y_2090_; uint8_t v___y_2091_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_inferType(v_pu_2082_, v_code_2084_, v_a_2085_, v_a_2086_, v_a_2087_, v_a_2088_);
v___y_2090_ = _res.v0;
v___y_2091_ = _res.v1;
}
if (v___y_2091_ == 0)
{
size_t v_sz_2092_; size_t v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___y_2098_; uint8_t v___y_2099_; 
v_sz_2092_ = lean_array_size(v_params_2083_);
v___x_2093_ = ((size_t)0ULL);
v___x_2094_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_InferType_Pure_mkForallParams_spec__0(v_sz_2092_, v___x_2093_, v_params_2083_);
v___x_2095_ = lean_unsigned_to_nat(32u);
v___x_2096_ = lean_mk_empty_array_with_capacity(v___x_2095_);
lean_dec_ref(v___x_2096_);
v___x_2097_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4, &l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg___closed__4);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_InferType_Pure_mkForallFVars(v___x_2094_, v___y_2090_, v___x_2097_, v_a_2085_, v_a_2086_, v_a_2087_, v_a_2088_);
v___y_2098_ = _res.v0;
v___y_2099_ = _res.v1;
}
lean_dec(v___y_2090_);
lean_dec_ref(v___x_2094_);
struct lean_results_1 _res = {v___y_2098_, v___y_2099_};
return _res;
}
else
{
lean_dec_ref(v_params_2083_);
struct lean_results_1 _res = {v___y_2090_, v___y_2091_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_inferParamType___boxed(lean_object* v_pu_2100_, lean_object* v_params_2101_, lean_object* v_code_2102_, lean_object* v_a_2103_, lean_object* v_a_2104_, lean_object* v_a_2105_, lean_object* v_a_2106_, lean_object* v_a_2107_){
_start:
{
uint8_t v_pu_boxed_2108_; lean_object* v_res_2109_; 
v_pu_boxed_2108_ = lean_unbox(v_pu_2100_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_inferParamType(v_pu_boxed_2108_, v_params_2101_, v_code_2102_, v_a_2103_, v_a_2104_, v_a_2105_, v_a_2106_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_inferType(uint8_t v_pu_2110_, lean_object* v_alt_2111_, lean_object* v_a_2112_, lean_object* v_a_2113_, lean_object* v_a_2114_, lean_object* v_a_2115_){
_start:
{
switch(lean_ptr_tag(v_alt_2111_))
{
case 0:
{
lean_object* v_code_2117_; 
v_code_2117_ = lean_ctor_get(v_alt_2111_, 2);
lean_inc_ref(v_code_2117_);
lean_dec_ref_known(v_alt_2111_, 3);
return l_Lean_Compiler_LCNF_Code_inferType(v_pu_2110_, v_code_2117_, v_a_2112_, v_a_2113_, v_a_2114_, v_a_2115_);
}
case 1:
{
lean_object* v_code_2120_; 
v_code_2120_ = lean_ctor_get(v_alt_2111_, 1);
lean_inc_ref(v_code_2120_);
lean_dec_ref_known(v_alt_2111_, 2);
return l_Lean_Compiler_LCNF_Code_inferType(v_pu_2110_, v_code_2120_, v_a_2112_, v_a_2113_, v_a_2114_, v_a_2115_);
}
case 2:
{
lean_object* v_code_2123_; 
v_code_2123_ = lean_ctor_get(v_alt_2111_, 0);
lean_inc_ref(v_code_2123_);
lean_dec_ref_known(v_alt_2111_, 1);
return l_Lean_Compiler_LCNF_Code_inferType(v_pu_2110_, v_code_2123_, v_a_2112_, v_a_2113_, v_a_2114_, v_a_2115_);
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_inferType___boxed(lean_object* v_pu_2126_, lean_object* v_alt_2127_, lean_object* v_a_2128_, lean_object* v_a_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_){
_start:
{
uint8_t v_pu_boxed_2133_; lean_object* v_res_2134_; 
v_pu_boxed_2133_ = lean_unbox(v_pu_2126_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_inferType(v_pu_boxed_2133_, v_alt_2127_, v_a_2128_, v_a_2129_, v_a_2130_, v_a_2131_);
v_res_2134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2134_, 0, _res.v0);
}
lean_dec(v_a_2131_);
lean_dec_ref(v_a_2130_);
lean_dec(v_a_2129_);
lean_dec_ref(v_a_2128_);
return v_res_2134_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxLetDecl(uint8_t v_pu_2135_, lean_object* v_e_2136_, lean_object* v_prefixName_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_, lean_object* v_a_2141_){
_start:
{
lean_object* v___y_2143_; uint8_t v___y_2144_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v_prefixName_2137_, v_a_2139_);
v___y_2143_ = _res.v0;
v___y_2144_ = _res.v1;
}
if (v___y_2144_ == 0)
{
lean_object* v___y_2145_; uint8_t v___y_2146_; 
lean_inc(v_e_2136_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetValue_inferType(v_pu_2135_, v_e_2136_, v_a_2138_, v_a_2139_, v_a_2140_, v_a_2141_);
v___y_2145_ = _res.v0;
v___y_2146_ = _res.v1;
}
if (v___y_2146_ == 0)
{
return l_Lean_Compiler_LCNF_mkLetDecl(v_pu_2135_, v___y_2143_, v___y_2145_, v_e_2136_, v_a_2138_, v_a_2139_, v_a_2140_, v_a_2141_);
}
else
{
uint8_t v_tag_2149_; 
lean_dec(v___y_2143_);
lean_dec(v_e_2136_);
v_tag_2149_ = 1;
struct lean_results_1 _res = {v___y_2145_, v_tag_2149_};
return _res;
}
}
else
{
uint8_t v_tag_2150_; 
lean_dec(v_e_2136_);
v_tag_2150_ = 1;
struct lean_results_1 _res = {v___y_2143_, v_tag_2150_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkAuxLetDecl___boxed(lean_object* v_pu_2151_, lean_object* v_e_2152_, lean_object* v_prefixName_2153_, lean_object* v_a_2154_, lean_object* v_a_2155_, lean_object* v_a_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_){
_start:
{
uint8_t v_pu_boxed_2159_; lean_object* v_res_2160_; 
v_pu_boxed_2159_ = lean_unbox(v_pu_2151_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxLetDecl(v_pu_boxed_2159_, v_e_2152_, v_prefixName_2153_, v_a_2154_, v_a_2155_, v_a_2156_, v_a_2157_);
v_res_2160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2160_, 0, _res.v0);
}
lean_dec(v_a_2157_);
lean_dec_ref(v_a_2156_);
lean_dec(v_a_2155_);
lean_dec_ref(v_a_2154_);
return v_res_2160_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_mkForallParams___closed__1(void){
_start:
{
lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; 
v___x_2162_ = ((lean_object*)(l_Lean_Compiler_LCNF_inferAppType___closed__1));
v___x_2163_ = lean_unsigned_to_nat(15u);
v___x_2164_ = lean_unsigned_to_nat(298u);
v___x_2165_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkForallParams___closed__0));
v___x_2166_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__0));
v___x_2167_ = l_mkPanicMessageWithDecl(v___x_2166_, v___x_2165_, v___x_2164_, v___x_2163_, v___x_2162_);
return v___x_2167_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkForallParams(uint8_t v_pu_2168_, lean_object* v_params_2169_, lean_object* v_type_2170_, lean_object* v_a_2171_, lean_object* v_a_2172_, lean_object* v_a_2173_, lean_object* v_a_2174_){
_start:
{
if (v_pu_2168_ == 0)
{
return l_Lean_Compiler_LCNF_InferType_Pure_mkForallParams___redArg(v_params_2169_, v_type_2170_, v_a_2171_, v_a_2172_, v_a_2173_, v_a_2174_);
}
else
{
lean_object* v___x_2178_; 
lean_dec_ref(v_params_2169_);
v___x_2178_ = lean_obj_once(&l_Lean_Compiler_LCNF_mkForallParams___closed__1, &l_Lean_Compiler_LCNF_mkForallParams___closed__1_once, _init_l_Lean_Compiler_LCNF_mkForallParams___closed__1);
return l_panic___at___00Lean_Compiler_LCNF_inferAppType_spec__0(v___x_2178_, v_a_2171_, v_a_2172_, v_a_2173_, v_a_2174_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkForallParams___boxed(lean_object* v_pu_2181_, lean_object* v_params_2182_, lean_object* v_type_2183_, lean_object* v_a_2184_, lean_object* v_a_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_){
_start:
{
uint8_t v_pu_boxed_2189_; lean_object* v_res_2190_; 
v_pu_boxed_2189_ = lean_unbox(v_pu_2181_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkForallParams(v_pu_boxed_2189_, v_params_2182_, v_type_2183_, v_a_2184_, v_a_2185_, v_a_2186_, v_a_2187_);
v_res_2190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2190_, 0, _res.v0);
}
lean_dec(v_a_2187_);
lean_dec_ref(v_a_2186_);
lean_dec(v_a_2185_);
lean_dec_ref(v_a_2184_);
lean_dec_ref(v_type_2183_);
return v_res_2190_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_mkAuxFunDeclAux(uint8_t v_pu_2191_, lean_object* v_params_2192_, lean_object* v_code_2193_, lean_object* v_prefixName_2194_, lean_object* v_a_2195_, lean_object* v_a_2196_, lean_object* v_a_2197_, lean_object* v_a_2198_){
_start:
{
lean_object* v___y_2200_; uint8_t v___y_2201_; 
lean_inc_ref(v_code_2193_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_inferType(v_pu_2191_, v_code_2193_, v_a_2195_, v_a_2196_, v_a_2197_, v_a_2198_);
v___y_2200_ = _res.v0;
v___y_2201_ = _res.v1;
}
if (v___y_2201_ == 0)
{
lean_object* v___y_2202_; uint8_t v___y_2203_; 
lean_inc_ref(v_params_2192_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkForallParams(v_pu_2191_, v_params_2192_, v___y_2200_, v_a_2195_, v_a_2196_, v_a_2197_, v_a_2198_);
v___y_2202_ = _res.v0;
v___y_2203_ = _res.v1;
}
lean_dec(v___y_2200_);
if (v___y_2203_ == 0)
{
lean_object* v___y_2204_; uint8_t v___y_2205_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkFreshBinderName___redArg(v_prefixName_2194_, v_a_2196_);
v___y_2204_ = _res.v0;
v___y_2205_ = _res.v1;
}
if (v___y_2205_ == 0)
{
return l_Lean_Compiler_LCNF_mkFunDecl(v_pu_2191_, v___y_2204_, v___y_2202_, v_params_2192_, v_code_2193_, v_a_2195_, v_a_2196_, v_a_2197_, v_a_2198_);
}
else
{
uint8_t v_tag_2208_; 
lean_dec(v___y_2202_);
lean_dec_ref(v_code_2193_);
lean_dec_ref(v_params_2192_);
v_tag_2208_ = 1;
struct lean_results_1 _res = {v___y_2204_, v_tag_2208_};
return _res;
}
}
else
{
uint8_t v_tag_2209_; 
lean_dec(v_prefixName_2194_);
lean_dec_ref(v_code_2193_);
lean_dec_ref(v_params_2192_);
v_tag_2209_ = 1;
struct lean_results_1 _res = {v___y_2202_, v_tag_2209_};
return _res;
}
}
else
{
uint8_t v_tag_2210_; 
lean_dec(v_prefixName_2194_);
lean_dec_ref(v_code_2193_);
lean_dec_ref(v_params_2192_);
v_tag_2210_ = 1;
struct lean_results_1 _res = {v___y_2200_, v_tag_2210_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_mkAuxFunDeclAux___boxed(lean_object* v_pu_2211_, lean_object* v_params_2212_, lean_object* v_code_2213_, lean_object* v_prefixName_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_){
_start:
{
uint8_t v_pu_boxed_2220_; lean_object* v_res_2221_; 
v_pu_boxed_2220_ = lean_unbox(v_pu_2211_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_mkAuxFunDeclAux(v_pu_boxed_2220_, v_params_2212_, v_code_2213_, v_prefixName_2214_, v_a_2215_, v_a_2216_, v_a_2217_, v_a_2218_);
v_res_2221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2221_, 0, _res.v0);
}
lean_dec(v_a_2218_);
lean_dec_ref(v_a_2217_);
lean_dec(v_a_2216_);
lean_dec_ref(v_a_2215_);
return v_res_2221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxFunDecl(lean_object* v_params_2222_, lean_object* v_code_2223_, lean_object* v_prefixName_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_){
_start:
{
uint8_t v___x_2230_; 
v___x_2230_ = 0;
return l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_mkAuxFunDeclAux(v___x_2230_, v_params_2222_, v_code_2223_, v_prefixName_2224_, v_a_2225_, v_a_2226_, v_a_2227_, v_a_2228_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkAuxFunDecl___boxed(lean_object* v_params_2233_, lean_object* v_code_2234_, lean_object* v_prefixName_2235_, lean_object* v_a_2236_, lean_object* v_a_2237_, lean_object* v_a_2238_, lean_object* v_a_2239_, lean_object* v_a_2240_){
_start:
{
lean_object* v_res_2241_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxFunDecl(v_params_2233_, v_code_2234_, v_prefixName_2235_, v_a_2236_, v_a_2237_, v_a_2238_, v_a_2239_);
v_res_2241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2241_, 0, _res.v0);
}
lean_dec(v_a_2239_);
lean_dec_ref(v_a_2238_);
lean_dec(v_a_2237_);
lean_dec_ref(v_a_2236_);
return v_res_2241_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxJpDecl(uint8_t v_pu_2242_, lean_object* v_params_2243_, lean_object* v_code_2244_, lean_object* v_prefixName_2245_, lean_object* v_a_2246_, lean_object* v_a_2247_, lean_object* v_a_2248_, lean_object* v_a_2249_){
_start:
{
return l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_mkAuxFunDeclAux(v_pu_2242_, v_params_2243_, v_code_2244_, v_prefixName_2245_, v_a_2246_, v_a_2247_, v_a_2248_, v_a_2249_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkAuxJpDecl___boxed(lean_object* v_pu_2253_, lean_object* v_params_2254_, lean_object* v_code_2255_, lean_object* v_prefixName_2256_, lean_object* v_a_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_){
_start:
{
uint8_t v_pu_boxed_2262_; lean_object* v_res_2263_; 
v_pu_boxed_2262_ = lean_unbox(v_pu_2253_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxJpDecl(v_pu_boxed_2262_, v_params_2254_, v_code_2255_, v_prefixName_2256_, v_a_2257_, v_a_2258_, v_a_2259_, v_a_2260_);
v_res_2263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2263_, 0, _res.v0);
}
lean_dec(v_a_2260_);
lean_dec_ref(v_a_2259_);
lean_dec(v_a_2258_);
lean_dec_ref(v_a_2257_);
return v_res_2263_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxJpDecl_x27(uint8_t v_pu_2264_, lean_object* v_param_2265_, lean_object* v_code_2266_, lean_object* v_prefixName_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_){
_start:
{
lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v_params_2275_; 
v___x_2273_ = lean_unsigned_to_nat(1u);
v___x_2274_ = lean_mk_empty_array_with_capacity(v___x_2273_);
v_params_2275_ = lean_array_push(v___x_2274_, v_param_2265_);
return l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_mkAuxFunDeclAux(v_pu_2264_, v_params_2275_, v_code_2266_, v_prefixName_2267_, v_a_2268_, v_a_2269_, v_a_2270_, v_a_2271_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkAuxJpDecl_x27___boxed(lean_object* v_pu_2278_, lean_object* v_param_2279_, lean_object* v_code_2280_, lean_object* v_prefixName_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_){
_start:
{
uint8_t v_pu_boxed_2287_; lean_object* v_res_2288_; 
v_pu_boxed_2287_ = lean_unbox(v_pu_2278_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxJpDecl_x27(v_pu_boxed_2287_, v_param_2279_, v_code_2280_, v_prefixName_2281_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_);
v_res_2288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2288_, 0, _res.v0);
}
lean_dec(v_a_2285_);
lean_dec_ref(v_a_2284_);
lean_dec(v_a_2283_);
lean_dec_ref(v_a_2282_);
return v_res_2288_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__1___redArg(lean_object* v_msg_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_){
_start:
{
lean_object* v_ref_2295_; lean_object* v___x_2296_; lean_object* v_env_2297_; lean_object* v___x_2298_; lean_object* v___y_2299_; uint8_t v___y_2300_; 
v_ref_2295_ = lean_ctor_get(v___y_2292_, 2);
v___x_2296_ = lean_st_ref_get(v___y_2293_);
v_env_2297_ = lean_ctor_get(v___x_2296_, 0);
lean_inc_ref(v_env_2297_);
lean_dec(v___x_2296_);
v___x_2298_ = lean_st_ref_get(v___y_2291_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_2290_);
v___y_2299_ = _res.v0;
v___y_2300_ = _res.v1;
}
if (v___y_2300_ == 0)
{
lean_object* v_lctx_2301_; lean_object* v___x_2303_; uint8_t v_isShared_2304_; uint8_t v_isSharedCheck_2315_; 
v_lctx_2301_ = lean_ctor_get(v___x_2298_, 0);
v_isSharedCheck_2315_ = !lean_is_exclusive(v___x_2298_);
if (v_isSharedCheck_2315_ == 0)
{
lean_object* v_unused_2316_; 
v_unused_2316_ = lean_ctor_get(v___x_2298_, 1);
lean_dec(v_unused_2316_);
v___x_2303_ = v___x_2298_;
v_isShared_2304_ = v_isSharedCheck_2315_;
goto v_resetjp_2302_;
}
else
{
lean_inc(v_lctx_2301_);
lean_dec(v___x_2298_);
v___x_2303_ = lean_box(0);
v_isShared_2304_ = v_isSharedCheck_2315_;
goto v_resetjp_2302_;
}
v_resetjp_2302_:
{
uint8_t v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2311_; 
v___x_2305_ = lean_unbox(v___y_2299_);
lean_dec(v___y_2299_);
v___x_2306_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_2301_, v___x_2305_);
lean_dec_ref(v_lctx_2301_);
v___x_2307_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2292_);
v___x_2308_ = lean_obj_once(&l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__1, &l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__1_once, _init_l_Lean_throwError___at___00Lean_Compiler_LCNF_InferType_Pure_inferProjType_spec__0___redArg___closed__1);
v___x_2309_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2309_, 0, v_env_2297_);
lean_ctor_set(v___x_2309_, 1, v___x_2308_);
lean_ctor_set(v___x_2309_, 2, v___x_2306_);
lean_ctor_set(v___x_2309_, 3, v___x_2307_);
if (v_isShared_2304_ == 0)
{
lean_ctor_set_tag(v___x_2303_, 4);
lean_ctor_set(v___x_2303_, 1, v_msg_2289_);
lean_ctor_set(v___x_2303_, 0, v___x_2309_);
v___x_2311_ = v___x_2303_;
goto v_reusejp_2310_;
}
else
{
lean_object* v_reuseFailAlloc_2314_; 
v_reuseFailAlloc_2314_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2314_, 0, v___x_2309_);
lean_ctor_set(v_reuseFailAlloc_2314_, 1, v_msg_2289_);
v___x_2311_ = v_reuseFailAlloc_2314_;
goto v_reusejp_2310_;
}
v_reusejp_2310_:
{
lean_object* v___x_2312_; uint8_t v_tag_2313_; 
lean_inc(v_ref_2295_);
v___x_2312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2312_, 0, v_ref_2295_);
lean_ctor_set(v___x_2312_, 1, v___x_2311_);
v_tag_2313_ = 1;
struct lean_results_1 _res = {v___x_2312_, v_tag_2313_};
return _res;
}
}
}
else
{
uint8_t v_tag_2317_; 
lean_dec(v___x_2298_);
lean_dec_ref(v_env_2297_);
lean_dec_ref(v_msg_2289_);
v_tag_2317_ = 1;
struct lean_results_1 _res = {v___y_2299_, v_tag_2317_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__1___redArg___boxed(lean_object* v_msg_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_){
_start:
{
lean_object* v_res_2324_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__1___redArg(v_msg_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_);
v_res_2324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2324_, 0, _res.v0);
}
lean_dec(v___y_2322_);
lean_dec_ref(v___y_2321_);
lean_dec(v___y_2320_);
lean_dec_ref(v___y_2319_);
return v_res_2324_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__1(lean_object* v_00_u03b1_2325_, lean_object* v_msg_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_){
_start:
{
return l_Lean_throwError___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__1___redArg(v_msg_2326_, v___y_2327_, v___y_2328_, v___y_2329_, v___y_2330_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__1___boxed(lean_object* v_00_u03b1_2334_, lean_object* v_msg_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_){
_start:
{
lean_object* v_res_2341_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__1(v_00_u03b1_2334_, v_msg_2335_, v___y_2336_, v___y_2337_, v___y_2338_, v___y_2339_);
v_res_2341_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2341_, 0, _res.v0);
}
lean_dec(v___y_2339_);
lean_dec_ref(v___y_2338_);
lean_dec(v___y_2337_);
lean_dec_ref(v___y_2336_);
return v_res_2341_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__0___redArg(uint8_t v_pu_2342_, lean_object* v_a_2343_, lean_object* v_b_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_){
_start:
{
lean_object* v_array_2350_; lean_object* v_start_2351_; lean_object* v_stop_2352_; lean_object* v___x_2354_; uint8_t v_isShared_2355_; uint8_t v_isSharedCheck_2369_; 
v_array_2350_ = lean_ctor_get(v_a_2343_, 0);
v_start_2351_ = lean_ctor_get(v_a_2343_, 1);
v_stop_2352_ = lean_ctor_get(v_a_2343_, 2);
v_isSharedCheck_2369_ = !lean_is_exclusive(v_a_2343_);
if (v_isSharedCheck_2369_ == 0)
{
v___x_2354_ = v_a_2343_;
v_isShared_2355_ = v_isSharedCheck_2369_;
goto v_resetjp_2353_;
}
else
{
lean_inc(v_stop_2352_);
lean_inc(v_start_2351_);
lean_inc(v_array_2350_);
lean_dec(v_a_2343_);
v___x_2354_ = lean_box(0);
v_isShared_2355_ = v_isSharedCheck_2369_;
goto v_resetjp_2353_;
}
v_resetjp_2353_:
{
uint8_t v___x_2356_; 
v___x_2356_ = lean_nat_dec_lt(v_start_2351_, v_stop_2352_);
if (v___x_2356_ == 0)
{
uint8_t v_tag_2357_; 
lean_del_object(v___x_2354_);
lean_dec(v_stop_2352_);
lean_dec(v_start_2351_);
lean_dec_ref(v_array_2350_);
v_tag_2357_ = 0;
struct lean_results_1 _res = {v_b_2344_, v_tag_2357_};
return _res;
}
else
{
lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2361_; 
v___x_2358_ = lean_unsigned_to_nat(1u);
v___x_2359_ = lean_nat_add(v_start_2351_, v___x_2358_);
lean_inc_ref(v_array_2350_);
if (v_isShared_2355_ == 0)
{
lean_ctor_set(v___x_2354_, 1, v___x_2359_);
v___x_2361_ = v___x_2354_;
goto v_reusejp_2360_;
}
else
{
lean_object* v_reuseFailAlloc_2368_; 
v_reuseFailAlloc_2368_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2368_, 0, v_array_2350_);
lean_ctor_set(v_reuseFailAlloc_2368_, 1, v___x_2359_);
lean_ctor_set(v_reuseFailAlloc_2368_, 2, v_stop_2352_);
v___x_2361_ = v_reuseFailAlloc_2368_;
goto v_reusejp_2360_;
}
v_reusejp_2360_:
{
lean_object* v___x_2362_; lean_object* v___y_2363_; uint8_t v___y_2364_; 
v___x_2362_ = lean_array_fget(v_array_2350_, v_start_2351_);
lean_dec(v_start_2351_);
lean_dec_ref(v_array_2350_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_inferType(v_pu_2342_, v___x_2362_, v___y_2345_, v___y_2346_, v___y_2347_, v___y_2348_);
v___y_2363_ = _res.v0;
v___y_2364_ = _res.v1;
}
if (v___y_2364_ == 0)
{
lean_object* v___x_2365_; 
v___x_2365_ = l_Lean_Compiler_LCNF_joinTypes(v_b_2344_, v___y_2363_);
v_a_2343_ = v___x_2361_;
v_b_2344_ = v___x_2365_;
goto _start;
}
else
{
lean_dec_ref(v___x_2361_);
lean_dec_ref(v_b_2344_);
struct lean_results_1 _res = {v___y_2363_, v___y_2364_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__0___redArg___boxed(lean_object* v_pu_2370_, lean_object* v_a_2371_, lean_object* v_b_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_){
_start:
{
uint8_t v_pu_boxed_2378_; lean_object* v_res_2379_; 
v_pu_boxed_2378_ = lean_unbox(v_pu_2370_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__0___redArg(v_pu_boxed_2378_, v_a_2371_, v_b_2372_, v___y_2373_, v___y_2374_, v___y_2375_, v___y_2376_);
v_res_2379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2379_, 0, _res.v0);
}
lean_dec(v___y_2376_);
lean_dec_ref(v___y_2375_);
lean_dec(v___y_2374_);
lean_dec_ref(v___y_2373_);
return v_res_2379_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_mkCasesResultType___closed__0(void){
_start:
{
lean_object* v___x_2380_; 
v___x_2380_ = l_Lean_Compiler_LCNF_instInhabitedAlt_default__1___redArg();
return v___x_2380_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_mkCasesResultType___closed__2(void){
_start:
{
lean_object* v___x_2382_; lean_object* v___x_2383_; 
v___x_2382_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkCasesResultType___closed__1));
v___x_2383_ = l_Lean_stringToMessageData(v___x_2382_);
return v___x_2383_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkCasesResultType(uint8_t v_pu_2384_, lean_object* v_alts_2385_, lean_object* v_a_2386_, lean_object* v_a_2387_, lean_object* v_a_2388_, lean_object* v_a_2389_){
_start:
{
lean_object* v___x_2391_; lean_object* v___y_2393_; lean_object* v___y_2394_; lean_object* v___y_2395_; lean_object* v___y_2396_; lean_object* v___x_2406_; lean_object* v___x_2407_; uint8_t v___x_2408_; 
v___x_2391_ = lean_obj_once(&l_Lean_Compiler_LCNF_mkCasesResultType___closed__0, &l_Lean_Compiler_LCNF_mkCasesResultType___closed__0_once, _init_l_Lean_Compiler_LCNF_mkCasesResultType___closed__0);
v___x_2406_ = lean_array_get_size(v_alts_2385_);
v___x_2407_ = lean_unsigned_to_nat(0u);
v___x_2408_ = lean_nat_dec_eq(v___x_2406_, v___x_2407_);
if (v___x_2408_ == 0)
{
v___y_2393_ = v_a_2386_;
v___y_2394_ = v_a_2387_;
v___y_2395_ = v_a_2388_;
v___y_2396_ = v_a_2389_;
goto v___jp_2392_;
}
else
{
lean_object* v___x_2409_; lean_object* v___y_2410_; uint8_t v___y_2411_; uint8_t v_tag_2412_; 
lean_dec_ref(v_alts_2385_);
v___x_2409_ = lean_obj_once(&l_Lean_Compiler_LCNF_mkCasesResultType___closed__2, &l_Lean_Compiler_LCNF_mkCasesResultType___closed__2_once, _init_l_Lean_Compiler_LCNF_mkCasesResultType___closed__2);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__1___redArg(v___x_2409_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_);
v___y_2410_ = _res.v0;
v___y_2411_ = _res.v1;
}
v_tag_2412_ = 1;
struct lean_results_1 _res = {v___y_2410_, v_tag_2412_};
return _res;
}
v___jp_2392_:
{
lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___y_2399_; uint8_t v___y_2400_; 
v___x_2397_ = lean_unsigned_to_nat(0u);
v___x_2398_ = lean_array_get_borrowed(v___x_2391_, v_alts_2385_, v___x_2397_);
lean_inc(v___x_2398_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_inferType(v_pu_2384_, v___x_2398_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_);
v___y_2399_ = _res.v0;
v___y_2400_ = _res.v1;
}
if (v___y_2400_ == 0)
{
lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; 
v___x_2401_ = lean_unsigned_to_nat(1u);
v___x_2402_ = lean_array_get_size(v_alts_2385_);
v___x_2403_ = l_Array_toSubarray___redArg(v_alts_2385_, v___x_2401_, v___x_2402_);
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__0___redArg(v_pu_2384_, v___x_2403_, v___y_2399_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_);
}
else
{
lean_dec_ref(v_alts_2385_);
struct lean_results_1 _res = {v___y_2399_, v___y_2400_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkCasesResultType___boxed(lean_object* v_pu_2413_, lean_object* v_alts_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_, lean_object* v_a_2419_){
_start:
{
uint8_t v_pu_boxed_2420_; lean_object* v_res_2421_; 
v_pu_boxed_2420_ = lean_unbox(v_pu_2413_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkCasesResultType(v_pu_boxed_2420_, v_alts_2414_, v_a_2415_, v_a_2416_, v_a_2417_, v_a_2418_);
v_res_2421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2421_, 0, _res.v0);
}
lean_dec(v_a_2418_);
lean_dec_ref(v_a_2417_);
lean_dec(v_a_2416_);
lean_dec_ref(v_a_2415_);
return v_res_2421_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__0(uint8_t v_pu_2422_, lean_object* v_inst_2423_, lean_object* v_R_2424_, lean_object* v_a_2425_, lean_object* v_b_2426_, lean_object* v_c_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_, lean_object* v___y_2431_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__0___redArg(v_pu_2422_, v_a_2425_, v_b_2426_, v___y_2428_, v___y_2429_, v___y_2430_, v___y_2431_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__0___boxed(lean_object* v_pu_2435_, lean_object* v_inst_2436_, lean_object* v_R_2437_, lean_object* v_a_2438_, lean_object* v_b_2439_, lean_object* v_c_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_){
_start:
{
uint8_t v_pu_boxed_2446_; lean_object* v_res_2447_; 
v_pu_boxed_2446_ = lean_unbox(v_pu_2435_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Compiler_LCNF_mkCasesResultType_spec__0(v_pu_boxed_2446_, v_inst_2436_, v_R_2437_, v_a_2438_, v_b_2439_, v_c_2440_, v___y_2441_, v___y_2442_, v___y_2443_, v___y_2444_);
v_res_2447_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2447_, 0, _res.v0);
}
lean_dec(v___y_2444_);
lean_dec_ref(v___y_2443_);
lean_dec(v___y_2442_);
lean_dec_ref(v___y_2441_);
return v_res_2447_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go_spec__0(lean_object* v_msg_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_){
_start:
{
lean_object* v___x_2454_; lean_object* v_toApplicative_2455_; lean_object* v_toFunctor_2456_; lean_object* v_toSeq_2457_; lean_object* v_toSeqLeft_2458_; lean_object* v_toSeqRight_2459_; lean_object* v___f_2460_; lean_object* v___f_2461_; lean_object* v___f_2462_; lean_object* v___f_2463_; lean_object* v___x_2464_; lean_object* v___f_2465_; lean_object* v___f_2466_; lean_object* v___f_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; uint8_t v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___f_2474_; lean_object* v___x_656__overap_2475_; lean_object* v___x_2476_; 
v___x_2454_ = lean_obj_once(&l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1, &l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__1);
v_toApplicative_2455_ = lean_ctor_get(v___x_2454_, 0);
v_toFunctor_2456_ = lean_ctor_get(v_toApplicative_2455_, 0);
v_toSeq_2457_ = lean_ctor_get(v_toApplicative_2455_, 2);
v_toSeqLeft_2458_ = lean_ctor_get(v_toApplicative_2455_, 3);
v_toSeqRight_2459_ = lean_ctor_get(v_toApplicative_2455_, 4);
v___f_2460_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__2));
v___f_2461_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_withLocalDecl___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_2456_, 2);
v___f_2462_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2462_, 0, v_toFunctor_2456_);
v___f_2463_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2463_, 0, v_toFunctor_2456_);
v___x_2464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2464_, 0, v___f_2462_);
lean_ctor_set(v___x_2464_, 1, v___f_2463_);
lean_inc(v_toSeqRight_2459_);
v___f_2465_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2465_, 0, v_toSeqRight_2459_);
lean_inc(v_toSeqLeft_2458_);
v___f_2466_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2466_, 0, v_toSeqLeft_2458_);
lean_inc(v_toSeq_2457_);
v___f_2467_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2467_, 0, v_toSeq_2457_);
v___x_2468_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2468_, 0, v___x_2464_);
lean_ctor_set(v___x_2468_, 1, v___f_2460_);
lean_ctor_set(v___x_2468_, 2, v___f_2467_);
lean_ctor_set(v___x_2468_, 3, v___f_2466_);
lean_ctor_set(v___x_2468_, 4, v___f_2465_);
v___x_2469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2469_, 0, v___x_2468_);
lean_ctor_set(v___x_2469_, 1, v___f_2461_);
v___x_2470_ = l_StateRefT_x27_instMonad___redArg(v___x_2469_);
v___x_2471_ = 0;
v___x_2472_ = lean_box(v___x_2471_);
v___x_2473_ = l_instInhabitedOfMonad___redArg(v___x_2470_, v___x_2472_);
v___f_2474_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2474_, 0, v___x_2473_);
v___x_656__overap_2475_ = lean_panic_fn_borrowed(v___f_2474_, v_msg_2448_);
lean_dec_ref(v___f_2474_);
lean_inc(v___y_2452_);
lean_inc_ref(v___y_2451_);
lean_inc(v___y_2450_);
lean_inc_ref(v___y_2449_);
v___x_2476_ = lean_apply_5(v___x_656__overap_2475_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2476_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2476_);
lean_dec_ref(v___x_2476_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go_spec__0___boxed(lean_object* v_msg_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_){
_start:
{
lean_object* v_res_2483_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go_spec__0(v_msg_2477_, v___y_2478_, v___y_2479_, v___y_2480_, v___y_2481_);
v_res_2483_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2483_, 0, _res.v0);
}
lean_dec(v___y_2481_);
lean_dec_ref(v___y_2480_);
lean_dec(v___y_2479_);
lean_dec_ref(v___y_2478_);
return v_res_2483_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go___closed__1(void){
_start:
{
lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; 
v___x_2485_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__2));
v___x_2486_ = lean_unsigned_to_nat(50u);
v___x_2487_ = lean_unsigned_to_nat(348u);
v___x_2488_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go___closed__0));
v___x_2489_ = ((lean_object*)(l_Lean_Compiler_LCNF_InferType_Pure_inferType___closed__0));
v___x_2490_ = l_mkPanicMessageWithDecl(v___x_2489_, v___x_2488_, v___x_2487_, v___x_2486_, v___x_2485_);
return v___x_2490_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go(lean_object* v_type_2491_, lean_object* v_predVars_2492_, lean_object* v_a_2493_, lean_object* v_a_2494_, lean_object* v_a_2495_, lean_object* v_a_2496_){
_start:
{
lean_object* v_t_2499_; lean_object* v_b_2500_; lean_object* v___y_2501_; lean_object* v___y_2502_; lean_object* v___y_2503_; lean_object* v___y_2504_; lean_object* v_type_2510_; 
v_type_2510_ = l_Lean_Expr_headBeta(v_type_2491_);
lean_dec_ref(v_type_2491_);
switch(lean_ptr_tag(v_type_2510_))
{
case 0:
{
lean_object* v_deBruijnIndex_2511_; uint8_t v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; uint8_t v_tag_2519_; 
v_deBruijnIndex_2511_ = lean_ctor_get(v_type_2510_, 0);
lean_inc(v_deBruijnIndex_2511_);
lean_dec_ref_known(v_type_2510_, 1);
v___x_2512_ = 0;
v___x_2513_ = lean_array_get_size(v_predVars_2492_);
v___x_2514_ = lean_nat_sub(v___x_2513_, v_deBruijnIndex_2511_);
lean_dec(v_deBruijnIndex_2511_);
v___x_2515_ = lean_unsigned_to_nat(1u);
v___x_2516_ = lean_nat_sub(v___x_2514_, v___x_2515_);
lean_dec(v___x_2514_);
v___x_2517_ = lean_box(v___x_2512_);
v___x_2518_ = lean_array_get(v___x_2517_, v_predVars_2492_, v___x_2516_);
lean_dec(v___x_2516_);
lean_dec_ref(v_predVars_2492_);
lean_dec(v___x_2517_);
v_tag_2519_ = 0;
struct lean_results_1 _res = {v___x_2518_, v_tag_2519_};
return _res;
}
case 1:
{
lean_object* v_fvarId_2520_; lean_object* v___y_2521_; uint8_t v___y_2522_; 
lean_dec_ref(v_predVars_2492_);
v_fvarId_2520_ = lean_ctor_get(v_type_2510_, 0);
lean_inc(v_fvarId_2520_);
lean_dec_ref_known(v_type_2510_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_fvarId_2520_, v_a_2493_, v_a_2494_, v_a_2495_, v_a_2496_);
v___y_2521_ = _res.v0;
v___y_2522_ = _res.v1;
}
if (v___y_2522_ == 0)
{
uint8_t v___x_2523_; uint8_t v_tag_2524_; lean_object* v___x_2525_; 
v___x_2523_ = l_Lean_Compiler_LCNF_isPredicateType(v___y_2521_);
v_tag_2524_ = 0;
v___x_2525_ = lean_box(v___x_2523_);
struct lean_results_1 _res = {v___x_2525_, v_tag_2524_};
return _res;
}
else
{
uint8_t v_tag_2526_; 
v_tag_2526_ = 1;
struct lean_results_1 _res = {v___y_2521_, v_tag_2526_};
return _res;
}
}
case 3:
{
uint8_t v___x_2527_; uint8_t v_tag_2528_; lean_object* v___x_2529_; 
lean_dec_ref_known(v_type_2510_, 1);
lean_dec_ref(v_predVars_2492_);
v___x_2527_ = 0;
v_tag_2528_ = 0;
v___x_2529_ = lean_box(v___x_2527_);
struct lean_results_1 _res = {v___x_2529_, v_tag_2528_};
return _res;
}
case 4:
{
uint8_t v___x_2530_; uint8_t v_tag_2531_; lean_object* v___x_2532_; 
lean_dec_ref(v_predVars_2492_);
v___x_2530_ = l_Lean_Expr_isErased(v_type_2510_);
lean_dec_ref_known(v_type_2510_, 2);
v_tag_2531_ = 0;
v___x_2532_ = lean_box(v___x_2530_);
struct lean_results_1 _res = {v___x_2532_, v_tag_2531_};
return _res;
}
case 5:
{
lean_object* v_fn_2533_; 
v_fn_2533_ = lean_ctor_get(v_type_2510_, 0);
lean_inc_ref(v_fn_2533_);
lean_dec_ref_known(v_type_2510_, 2);
v_type_2491_ = v_fn_2533_;
goto _start;
}
case 6:
{
lean_object* v_binderType_2536_; lean_object* v_body_2537_; 
v_binderType_2536_ = lean_ctor_get(v_type_2510_, 1);
lean_inc_ref(v_binderType_2536_);
v_body_2537_ = lean_ctor_get(v_type_2510_, 2);
lean_inc_ref(v_body_2537_);
lean_dec_ref_known(v_type_2510_, 3);
v_t_2499_ = v_binderType_2536_;
v_b_2500_ = v_body_2537_;
v___y_2501_ = v_a_2493_;
v___y_2502_ = v_a_2494_;
v___y_2503_ = v_a_2495_;
v___y_2504_ = v_a_2496_;
goto v___jp_2498_;
}
case 7:
{
lean_object* v_binderType_2538_; lean_object* v_body_2539_; 
v_binderType_2538_ = lean_ctor_get(v_type_2510_, 1);
lean_inc_ref(v_binderType_2538_);
v_body_2539_ = lean_ctor_get(v_type_2510_, 2);
lean_inc_ref(v_body_2539_);
lean_dec_ref_known(v_type_2510_, 3);
v_t_2499_ = v_binderType_2538_;
v_b_2500_ = v_body_2539_;
v___y_2501_ = v_a_2493_;
v___y_2502_ = v_a_2494_;
v___y_2503_ = v_a_2495_;
v___y_2504_ = v_a_2496_;
goto v___jp_2498_;
}
case 10:
{
lean_object* v_expr_2540_; 
v_expr_2540_ = lean_ctor_get(v_type_2510_, 1);
lean_inc_ref(v_expr_2540_);
lean_dec_ref_known(v_type_2510_, 2);
v_type_2491_ = v_expr_2540_;
goto _start;
}
default: 
{
lean_object* v___x_2543_; 
lean_dec_ref(v_type_2510_);
lean_dec_ref(v_predVars_2492_);
v___x_2543_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go___closed__1, &l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go___closed__1_once, _init_l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go___closed__1);
return l_panic___at___00__private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go_spec__0(v___x_2543_, v_a_2493_, v_a_2494_, v_a_2495_, v_a_2496_);
}
}
v___jp_2498_:
{
uint8_t v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; 
v___x_2505_ = l_Lean_Compiler_LCNF_isPredicateType(v_t_2499_);
v___x_2506_ = lean_box(v___x_2505_);
v___x_2507_ = lean_array_push(v_predVars_2492_, v___x_2506_);
v_type_2491_ = v_b_2500_;
v_predVars_2492_ = v___x_2507_;
v_a_2493_ = v___y_2501_;
v_a_2494_ = v___y_2502_;
v_a_2495_ = v___y_2503_;
v_a_2496_ = v___y_2504_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go___boxed(lean_object* v_type_2546_, lean_object* v_predVars_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_){
_start:
{
lean_object* v_res_2553_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go(v_type_2546_, v_predVars_2547_, v_a_2548_, v_a_2549_, v_a_2550_, v_a_2551_);
v_res_2553_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2553_, 0, _res.v0);
}
lean_dec(v_a_2551_);
lean_dec_ref(v_a_2550_);
lean_dec(v_a_2549_);
lean_dec_ref(v_a_2548_);
return v_res_2553_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isErasedCompatible(lean_object* v_type_2554_, lean_object* v_predVars_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_){
_start:
{
return l___private_Lean_Compiler_LCNF_InferType_0__Lean_Compiler_LCNF_isErasedCompatible_go(v_type_2554_, v_predVars_2555_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isErasedCompatible___boxed(lean_object* v_type_2563_, lean_object* v_predVars_2564_, lean_object* v_a_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_, lean_object* v_a_2569_){
_start:
{
lean_object* v_res_2570_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isErasedCompatible(v_type_2563_, v_predVars_2564_, v_a_2565_, v_a_2566_, v_a_2567_, v_a_2568_);
v_res_2570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2570_, 0, _res.v0);
}
lean_dec(v_a_2568_);
lean_dec_ref(v_a_2567_);
lean_dec(v_a_2566_);
lean_dec_ref(v_a_2565_);
return v_res_2570_;
}
}
LEAN_EXPORT uint8_t l_List_isEqv___at___00Lean_Compiler_LCNF_eqvTypes_spec__0(lean_object* v_x_2571_, lean_object* v_x_2572_){
_start:
{
if (!lean_is_scalar(v_x_2571_))
{
if (!lean_is_scalar(v_x_2572_))
{
lean_object* v_head_2576_; lean_object* v_tail_2577_; lean_object* v_head_2578_; lean_object* v_tail_2579_; uint8_t v___x_2580_; 
v_head_2576_ = lean_ctor_get(v_x_2571_, 0);
v_tail_2577_ = lean_ctor_get(v_x_2571_, 1);
v_head_2578_ = lean_ctor_get(v_x_2572_, 0);
v_tail_2579_ = lean_ctor_get(v_x_2572_, 1);
v___x_2580_ = lean_level_is_equiv(v_head_2576_, v_head_2578_);
if (v___x_2580_ == 0)
{
return v___x_2580_;
}
else
{
v_x_2571_ = v_tail_2577_;
v_x_2572_ = v_tail_2579_;
goto _start;
}
}
else
{
uint8_t v___x_2575_; 
v___x_2575_ = 0;
return v___x_2575_;
}
}
else
{
if (!lean_is_scalar(v_x_2572_))
{
uint8_t v___x_2574_; 
v___x_2574_ = 0;
return v___x_2574_;
}
else
{
uint8_t v___x_2573_; 
v___x_2573_ = 1;
return v___x_2573_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_isEqv___at___00Lean_Compiler_LCNF_eqvTypes_spec__0___boxed(lean_object* v_x_2582_, lean_object* v_x_2583_){
_start:
{
uint8_t v_res_2584_; lean_object* v_r_2585_; 
v_res_2584_ = l_List_isEqv___at___00Lean_Compiler_LCNF_eqvTypes_spec__0(v_x_2582_, v_x_2583_);
lean_dec(v_x_2583_);
lean_dec(v_x_2582_);
v_r_2585_ = lean_box(v_res_2584_);
return v_r_2585_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_eqvTypes(lean_object* v_a_2586_, lean_object* v_b_2587_){
_start:
{
uint8_t v___x_2588_; lean_object* v_d_u2081_2590_; lean_object* v_b_u2081_2591_; lean_object* v_d_u2082_2592_; lean_object* v_b_u2082_2593_; uint8_t v___y_2597_; uint8_t v___x_2642_; 
v___x_2588_ = lean_expr_eqv(v_a_2586_, v_b_2587_);
v___x_2642_ = 1;
if (v___x_2588_ == 0)
{
uint8_t v___x_2643_; 
v___x_2643_ = l_Lean_Expr_isErased(v_a_2586_);
if (v___x_2643_ == 0)
{
v___y_2597_ = v___x_2588_;
goto v___jp_2596_;
}
else
{
uint8_t v___x_2644_; 
v___x_2644_ = l_Lean_Expr_isErased(v_b_2587_);
if (v___x_2644_ == 0)
{
v___y_2597_ = v___x_2644_;
goto v___jp_2596_;
}
else
{
lean_dec_ref(v_b_2587_);
lean_dec_ref(v_a_2586_);
return v___x_2642_;
}
}
}
else
{
lean_dec_ref(v_b_2587_);
lean_dec_ref(v_a_2586_);
return v___x_2642_;
}
v___jp_2589_:
{
uint8_t v___x_2594_; 
v___x_2594_ = l_Lean_Compiler_LCNF_eqvTypes(v_d_u2081_2590_, v_d_u2082_2592_);
if (v___x_2594_ == 0)
{
lean_dec_ref(v_b_u2082_2593_);
lean_dec_ref(v_b_u2081_2591_);
return v___x_2588_;
}
else
{
v_a_2586_ = v_b_u2081_2591_;
v_b_2587_ = v_b_u2082_2593_;
goto _start;
}
}
v___jp_2596_:
{
lean_object* v_a_x27_2598_; lean_object* v_b_x27_2599_; uint8_t v___x_2600_; 
v_a_x27_2598_ = l_Lean_Expr_headBeta(v_a_2586_);
v_b_x27_2599_ = l_Lean_Expr_headBeta(v_b_2587_);
v___x_2600_ = lean_expr_eqv(v_a_2586_, v_a_x27_2598_);
if (v___x_2600_ == 0)
{
lean_dec_ref(v_b_2587_);
lean_dec_ref(v_a_2586_);
v_a_2586_ = v_a_x27_2598_;
v_b_2587_ = v_b_x27_2599_;
goto _start;
}
else
{
if (v___y_2597_ == 0)
{
uint8_t v___x_2602_; 
v___x_2602_ = lean_expr_eqv(v_b_2587_, v_b_x27_2599_);
if (v___x_2602_ == 0)
{
lean_dec_ref(v_b_2587_);
lean_dec_ref(v_a_2586_);
v_a_2586_ = v_a_x27_2598_;
v_b_2587_ = v_b_x27_2599_;
goto _start;
}
else
{
lean_dec_ref(v_b_x27_2599_);
lean_dec_ref(v_a_x27_2598_);
switch(lean_ptr_tag(v_a_2586_))
{
case 10:
{
lean_object* v_expr_2604_; 
v_expr_2604_ = lean_ctor_get(v_a_2586_, 1);
lean_inc_ref(v_expr_2604_);
lean_dec_ref_known(v_a_2586_, 2);
v_a_2586_ = v_expr_2604_;
goto _start;
}
case 5:
{
switch(lean_ptr_tag(v_b_2587_))
{
case 10:
{
lean_object* v_expr_2606_; 
v_expr_2606_ = lean_ctor_get(v_b_2587_, 1);
lean_inc_ref(v_expr_2606_);
lean_dec_ref_known(v_b_2587_, 2);
v_b_2587_ = v_expr_2606_;
goto _start;
}
case 5:
{
lean_object* v_fn_2608_; lean_object* v_arg_2609_; lean_object* v_fn_2610_; lean_object* v_arg_2611_; uint8_t v___x_2612_; 
v_fn_2608_ = lean_ctor_get(v_a_2586_, 0);
lean_inc_ref(v_fn_2608_);
v_arg_2609_ = lean_ctor_get(v_a_2586_, 1);
lean_inc_ref(v_arg_2609_);
lean_dec_ref_known(v_a_2586_, 2);
v_fn_2610_ = lean_ctor_get(v_b_2587_, 0);
lean_inc_ref(v_fn_2610_);
v_arg_2611_ = lean_ctor_get(v_b_2587_, 1);
lean_inc_ref(v_arg_2611_);
lean_dec_ref_known(v_b_2587_, 2);
v___x_2612_ = l_Lean_Compiler_LCNF_eqvTypes(v_fn_2608_, v_fn_2610_);
if (v___x_2612_ == 0)
{
lean_dec_ref(v_arg_2611_);
lean_dec_ref(v_arg_2609_);
return v___x_2588_;
}
else
{
v_a_2586_ = v_arg_2609_;
v_b_2587_ = v_arg_2611_;
goto _start;
}
}
default: 
{
lean_dec_ref_known(v_a_2586_, 2);
lean_dec_ref(v_b_2587_);
return v___y_2597_;
}
}
}
case 7:
{
switch(lean_ptr_tag(v_b_2587_))
{
case 10:
{
lean_object* v_expr_2614_; 
v_expr_2614_ = lean_ctor_get(v_b_2587_, 1);
lean_inc_ref(v_expr_2614_);
lean_dec_ref_known(v_b_2587_, 2);
v_b_2587_ = v_expr_2614_;
goto _start;
}
case 7:
{
lean_object* v_binderType_2616_; lean_object* v_body_2617_; lean_object* v_binderType_2618_; lean_object* v_body_2619_; 
v_binderType_2616_ = lean_ctor_get(v_a_2586_, 1);
lean_inc_ref(v_binderType_2616_);
v_body_2617_ = lean_ctor_get(v_a_2586_, 2);
lean_inc_ref(v_body_2617_);
lean_dec_ref_known(v_a_2586_, 3);
v_binderType_2618_ = lean_ctor_get(v_b_2587_, 1);
lean_inc_ref(v_binderType_2618_);
v_body_2619_ = lean_ctor_get(v_b_2587_, 2);
lean_inc_ref(v_body_2619_);
lean_dec_ref_known(v_b_2587_, 3);
v_d_u2081_2590_ = v_binderType_2616_;
v_b_u2081_2591_ = v_body_2617_;
v_d_u2082_2592_ = v_binderType_2618_;
v_b_u2082_2593_ = v_body_2619_;
goto v___jp_2589_;
}
default: 
{
lean_dec_ref_known(v_a_2586_, 3);
lean_dec_ref(v_b_2587_);
return v___y_2597_;
}
}
}
case 6:
{
switch(lean_ptr_tag(v_b_2587_))
{
case 10:
{
lean_object* v_expr_2620_; 
v_expr_2620_ = lean_ctor_get(v_b_2587_, 1);
lean_inc_ref(v_expr_2620_);
lean_dec_ref_known(v_b_2587_, 2);
v_b_2587_ = v_expr_2620_;
goto _start;
}
case 6:
{
lean_object* v_binderType_2622_; lean_object* v_body_2623_; lean_object* v_binderType_2624_; lean_object* v_body_2625_; 
v_binderType_2622_ = lean_ctor_get(v_a_2586_, 1);
lean_inc_ref(v_binderType_2622_);
v_body_2623_ = lean_ctor_get(v_a_2586_, 2);
lean_inc_ref(v_body_2623_);
lean_dec_ref_known(v_a_2586_, 3);
v_binderType_2624_ = lean_ctor_get(v_b_2587_, 1);
lean_inc_ref(v_binderType_2624_);
v_body_2625_ = lean_ctor_get(v_b_2587_, 2);
lean_inc_ref(v_body_2625_);
lean_dec_ref_known(v_b_2587_, 3);
v_d_u2081_2590_ = v_binderType_2622_;
v_b_u2081_2591_ = v_body_2623_;
v_d_u2082_2592_ = v_binderType_2624_;
v_b_u2082_2593_ = v_body_2625_;
goto v___jp_2589_;
}
default: 
{
lean_dec_ref_known(v_a_2586_, 3);
lean_dec_ref(v_b_2587_);
return v___y_2597_;
}
}
}
case 3:
{
switch(lean_ptr_tag(v_b_2587_))
{
case 10:
{
lean_object* v_expr_2626_; 
v_expr_2626_ = lean_ctor_get(v_b_2587_, 1);
lean_inc_ref(v_expr_2626_);
lean_dec_ref_known(v_b_2587_, 2);
v_b_2587_ = v_expr_2626_;
goto _start;
}
case 3:
{
lean_object* v_u_2628_; lean_object* v_u_2629_; uint8_t v___x_2630_; 
v_u_2628_ = lean_ctor_get(v_a_2586_, 0);
lean_inc(v_u_2628_);
lean_dec_ref_known(v_a_2586_, 1);
v_u_2629_ = lean_ctor_get(v_b_2587_, 0);
lean_inc(v_u_2629_);
lean_dec_ref_known(v_b_2587_, 1);
v___x_2630_ = lean_level_is_equiv(v_u_2628_, v_u_2629_);
lean_dec(v_u_2629_);
lean_dec(v_u_2628_);
return v___x_2630_;
}
default: 
{
lean_dec_ref_known(v_a_2586_, 1);
lean_dec_ref(v_b_2587_);
return v___y_2597_;
}
}
}
case 4:
{
switch(lean_ptr_tag(v_b_2587_))
{
case 10:
{
lean_object* v_expr_2631_; 
v_expr_2631_ = lean_ctor_get(v_b_2587_, 1);
lean_inc_ref(v_expr_2631_);
lean_dec_ref_known(v_b_2587_, 2);
v_b_2587_ = v_expr_2631_;
goto _start;
}
case 4:
{
lean_object* v_declName_2633_; lean_object* v_us_2634_; lean_object* v_declName_2635_; lean_object* v_us_2636_; uint8_t v___x_2637_; 
v_declName_2633_ = lean_ctor_get(v_a_2586_, 0);
lean_inc(v_declName_2633_);
v_us_2634_ = lean_ctor_get(v_a_2586_, 1);
lean_inc(v_us_2634_);
lean_dec_ref_known(v_a_2586_, 2);
v_declName_2635_ = lean_ctor_get(v_b_2587_, 0);
lean_inc(v_declName_2635_);
v_us_2636_ = lean_ctor_get(v_b_2587_, 1);
lean_inc(v_us_2636_);
lean_dec_ref_known(v_b_2587_, 2);
v___x_2637_ = lean_name_eq(v_declName_2633_, v_declName_2635_);
lean_dec(v_declName_2635_);
lean_dec(v_declName_2633_);
if (v___x_2637_ == 0)
{
lean_dec(v_us_2636_);
lean_dec(v_us_2634_);
return v___x_2588_;
}
else
{
uint8_t v___x_2638_; 
v___x_2638_ = l_List_isEqv___at___00Lean_Compiler_LCNF_eqvTypes_spec__0(v_us_2634_, v_us_2636_);
lean_dec(v_us_2636_);
lean_dec(v_us_2634_);
return v___x_2638_;
}
}
default: 
{
lean_dec_ref_known(v_a_2586_, 2);
lean_dec_ref(v_b_2587_);
return v___y_2597_;
}
}
}
default: 
{
if (lean_ptr_tag(v_b_2587_) == 10)
{
lean_object* v_expr_2639_; 
v_expr_2639_ = lean_ctor_get(v_b_2587_, 1);
lean_inc_ref(v_expr_2639_);
lean_dec_ref_known(v_b_2587_, 2);
v_b_2587_ = v_expr_2639_;
goto _start;
}
else
{
lean_dec_ref(v_b_2587_);
lean_dec_ref(v_a_2586_);
return v___y_2597_;
}
}
}
}
}
else
{
lean_dec_ref(v_b_2587_);
lean_dec_ref(v_a_2586_);
v_a_2586_ = v_a_x27_2598_;
v_b_2587_ = v_b_x27_2599_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_eqvTypes___boxed(lean_object* v_a_2645_, lean_object* v_b_2646_){
_start:
{
uint8_t v_res_2647_; lean_object* v_r_2648_; 
v_res_2647_ = l_Lean_Compiler_LCNF_eqvTypes(v_a_2645_, v_b_2646_);
v_r_2648_ = lean_box(v_res_2647_);
return v_r_2648_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_OtherDecl(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_InferType(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_OtherDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_InferType(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_OtherDecl(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_InferType(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_OtherDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_InferType(builtin);
}
#ifdef __cplusplus
}
#endif
