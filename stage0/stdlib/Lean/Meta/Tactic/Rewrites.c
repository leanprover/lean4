// Lean compiler output
// Module: Lean.Meta.Tactic.Rewrites
// Imports: public import Lean.Meta.LazyDiscrTree public import Lean.Meta.Tactic.Rewrite public import Lean.Meta.Tactic.Refl public import Lean.Meta.Tactic.SolveByElim public import Lean.Meta.Tactic.TryThis public import Lean.Util.Heartbeats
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
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMCtxImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_rewrite(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
struct lean_results_1 l_Lean_MVarId_assumption(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_SolveByElim_mkAssumptionSet(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_SolveByElim_solveByElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkConstWithFreshMVarLevels(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_saveState___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Option_toLOption___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_string_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_forallMetaTelescopeReducing(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFnArgs(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_MessageData_paren(lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
uint8_t l_Lean_AsyncConstantInfo_isUnsafe(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isMetaprogramming(lean_object*);
lean_object* l_Lean_AsyncConstantInfo_toConstantVal(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_allowCompletion(lean_object*, lean_object*);
uint8_t l_Lean_Linter_isDeprecated(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
struct lean_results_1 l_Lean_getRemainingHeartbeats___redArg(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_ppExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
struct lean_results_1 l_Lean_getMaxHeartbeats___redArg(lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__0_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__0_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__0_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__1_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "rewrites"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__1_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__1_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__2_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__0_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(186, 205, 46, 93, 234, 75, 44, 75)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__2_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__2_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__1_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(168, 155, 40, 124, 249, 233, 147, 160)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__2_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__2_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__3_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__3_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__3_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__4_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__3_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__4_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__4_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__5_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__5_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__5_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__6_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__4_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__5_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__6_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__6_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__7_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__7_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__7_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__8_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__6_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__7_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__8_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__8_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__9_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__8_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__0_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(195, 68, 87, 56, 63, 220, 109, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__9_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__9_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__10_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Rewrites"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__10_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__10_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__11_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__9_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__10_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(198, 206, 142, 20, 34, 4, 12, 32)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__11_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__11_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__12_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__11_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(79, 110, 239, 104, 195, 0, 147, 113)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__12_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__12_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__13_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__12_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__5_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(98, 164, 76, 120, 62, 172, 121, 119)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__13_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__13_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__14_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__13_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__7_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(118, 133, 176, 63, 107, 91, 224, 141)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__14_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__14_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__15_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__14_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__10_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(55, 24, 242, 217, 59, 67, 106, 68)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__15_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__15_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__16_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__16_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__16_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__17_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__15_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__16_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(6, 160, 145, 196, 123, 32, 65, 209)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__17_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__17_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__18_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__18_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__18_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__19_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__17_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__18_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(183, 63, 117, 171, 186, 172, 103, 190)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__19_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__19_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__20_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__19_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__5_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(74, 251, 37, 185, 55, 190, 134, 39)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__20_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__20_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__21_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__20_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__7_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(110, 106, 163, 183, 60, 46, 37, 40)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__21_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__21_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__22_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__21_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__0_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(147, 13, 170, 221, 32, 240, 96, 44)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__22_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__22_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__23_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__22_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__10_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(86, 122, 118, 181, 205, 247, 113, 18)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__23_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__23_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__24_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__24_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__25_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__25_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__25_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__26_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__26_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__27_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__27_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__27_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__28_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__28_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__29_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__29_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2____boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__0_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "lemmas"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__0_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__0_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__1_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__0_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(186, 205, 46, 93, 234, 75, 44, 75)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__1_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__1_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__1_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(168, 155, 40, 124, 249, 233, 147, 160)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__1_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__1_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__0_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(18, 2, 242, 27, 177, 68, 56, 130)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__1_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__1_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__2_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__23_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),((lean_object*)(((size_t)(414759425) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(128, 187, 177, 155, 100, 254, 232, 115)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__2_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__2_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__3_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__2_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__25_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(87, 206, 218, 196, 232, 32, 33, 156)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__3_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__3_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__4_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__3_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__27_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(191, 183, 33, 48, 151, 181, 196, 249)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__4_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__4_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__5_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__4_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(250, 25, 56, 12, 246, 113, 116, 47)}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__5_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__5_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2____boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Rewrites_rewriteResultLemma___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrArg"};
static const lean_object* l_Lean_Meta_Rewrites_rewriteResultLemma___closed__0 = (const lean_object*)&l_Lean_Meta_Rewrites_rewriteResultLemma___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Rewrites_rewriteResultLemma___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Rewrites_rewriteResultLemma___closed__0_value),LEAN_SCALAR_PTR_LITERAL(188, 17, 22, 243, 206, 91, 171, 36)}};
static const lean_object* l_Lean_Meta_Rewrites_rewriteResultLemma___closed__1 = (const lean_object*)&l_Lean_Meta_Rewrites_rewriteResultLemma___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_rewriteResultLemma(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_rewriteResultLemma___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_forwardWeight;
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_backwardWeight;
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_forward_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_forward_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_forward_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_forward_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_backward_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_backward_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_backward_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_backward_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Iff"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__1(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_inj'"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "injEq"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "sizeOf_spec"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_inj"};
static const lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_Rewrites_localHypotheses_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_Rewrites_localHypotheses_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_localHypotheses_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_localHypotheses_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5_spec__6___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3_spec__7___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1___closed__0 = (const lean_object*)&l_Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Rewrites_localHypotheses___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Rewrites_localHypotheses___closed__0 = (const lean_object*)&l_Lean_Meta_Rewrites_localHypotheses___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_localHypotheses(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_localHypotheses___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Rewrites_droppedKeys___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Rewrites_droppedKeys___closed__0 = (const lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Rewrites_droppedKeys___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_Rewrites_droppedKeys___closed__1 = (const lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Rewrites_droppedKeys___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__1_value),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Rewrites_droppedKeys___closed__2 = (const lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Rewrites_droppedKeys___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__0_value)}};
static const lean_object* l_Lean_Meta_Rewrites_droppedKeys___closed__3 = (const lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Rewrites_droppedKeys___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__3_value)}};
static const lean_object* l_Lean_Meta_Rewrites_droppedKeys___closed__4 = (const lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Rewrites_droppedKeys___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__2_value),((lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__4_value)}};
static const lean_object* l_Lean_Meta_Rewrites_droppedKeys___closed__5 = (const lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Rewrites_droppedKeys___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Rewrites_droppedKeys___closed__6 = (const lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Rewrites_droppedKeys___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__0_value),((lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__6_value)}};
static const lean_object* l_Lean_Meta_Rewrites_droppedKeys___closed__7 = (const lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__7_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Rewrites_droppedKeys = (const lean_object*)&l_Lean_Meta_Rewrites_droppedKeys___closed__7_value;
static const lean_closure_object l_Lean_Meta_Rewrites_createModuleTreeRef___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Rewrites_createModuleTreeRef___closed__0 = (const lean_object*)&l_Lean_Meta_Rewrites_createModuleTreeRef___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_createModuleTreeRef(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_createModuleTreeRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_1824551397____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_1824551397____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_ext;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_constantsPerImportTask;
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_incPrio(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Rewrites_rwFindDecls___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Rewrites_incPrio, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Rewrites_rwFindDecls___closed__0 = (const lean_object*)&l_Lean_Meta_Rewrites_rwFindDecls___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_rwFindDecls(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_rwFindDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutModifyingState___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutModifyingState___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutModifyingState___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutModifyingState___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_dischargableWithRfl_x3f___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_dischargableWithRfl_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_dischargableWithRfl_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_dischargableWithRfl_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_RewriteResult_ppResult(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_RewriteResult_ppResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_none_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_none_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_none_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_none_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_assumption_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_assumption_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_assumption_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_assumption_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_solveByElim_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_solveByElim_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_solveByElim_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_solveByElim_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_solveByElim___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_solveByElim___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_solveByElim___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_solveByElim___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Rewrites_solveByElim___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l_Lean_Meta_Rewrites_solveByElim___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Rewrites_solveByElim___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Rewrites_solveByElim___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Rewrites_solveByElim___lam__2___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_solveByElim___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_solveByElim___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Rewrites_solveByElim___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Rewrites_solveByElim___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Rewrites_solveByElim___closed__0 = (const lean_object*)&l_Lean_Meta_Rewrites_solveByElim___closed__0_value;
static const lean_closure_object l_Lean_Meta_Rewrites_solveByElim___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Rewrites_solveByElim___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Rewrites_solveByElim___closed__1 = (const lean_object*)&l_Lean_Meta_Rewrites_solveByElim___closed__1_value;
static const lean_closure_object l_Lean_Meta_Rewrites_solveByElim___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Rewrites_solveByElim___lam__2___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Rewrites_solveByElim___closed__2 = (const lean_object*)&l_Lean_Meta_Rewrites_solveByElim___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Rewrites_solveByElim___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 1, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Rewrites_solveByElim___closed__3 = (const lean_object*)&l_Lean_Meta_Rewrites_solveByElim___closed__3_value;
static const lean_array_object l_Lean_Meta_Rewrites_solveByElim___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Rewrites_solveByElim___closed__4 = (const lean_object*)&l_Lean_Meta_Rewrites_solveByElim___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_solveByElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_solveByElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Rewrites_rwLemma_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Rewrites_rwLemma_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Rewrites_rwLemma_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Rewrites_rwLemma_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Rewrites_rwLemma_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Rewrites_rwLemma_spec__2___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Rewrites_rwLemma_spec__2___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Rewrites_rwLemma_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Rewrites_rwLemma_spec__2___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Rewrites_rwLemma_spec__2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Rewrites_rwLemma_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Rewrites_rwLemma_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Rewrites_rwLemma_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Rewrites_rwLemma_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "symm"};
static const lean_object* l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(220, 149, 144, 59, 77, 93, 25, 217)}};
static const lean_object* l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(2, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__2_value;
static const lean_string_object l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__5;
static const lean_string_object l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "considering "};
static const lean_object* l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__6 = (const lean_object*)&l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__7;
static const lean_string_object l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "← "};
static const lean_object* l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__8 = (const lean_object*)&l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_rwLemma___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_rwLemma___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_rwLemma(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_rwLemma___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__2___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_getSubexpressionMatches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_getSubexpressionMatches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_InsertionSort_0__Array_insertionSort_swapLoop___at___00__private_Init_Data_Array_InsertionSort_0__Array_insertionSort_traverse___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_InsertionSort_0__Array_insertionSort_traverse___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__0_value;
static const lean_ctor_object l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__0_value)}};
static const lean_object* l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__1 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__1_value;
static const lean_ctor_object l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__1_value)}};
static const lean_object* l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__2 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__2_value;
static const lean_ctor_object l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__3 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__3_value;
static const lean_string_object l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__4 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__4_value;
static const lean_string_object l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__5 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__5_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4(lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Rewrites_rewriteCandidates___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Rewrites_rewriteCandidates___closed__0 = (const lean_object*)&l_Lean_Meta_Rewrites_rewriteCandidates___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Rewrites_rewriteCandidates___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Rewrites_rewriteCandidates___closed__1;
static lean_once_cell_t l_Lean_Meta_Rewrites_rewriteCandidates___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Rewrites_rewriteCandidates___closed__2;
static lean_once_cell_t l_Lean_Meta_Rewrites_rewriteCandidates___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Rewrites_rewriteCandidates___closed__3;
static const lean_string_object l_Lean_Meta_Rewrites_rewriteCandidates___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Candidate rewrite lemmas:\n"};
static const lean_object* l_Lean_Meta_Rewrites_rewriteCandidates___closed__4 = (const lean_object*)&l_Lean_Meta_Rewrites_rewriteCandidates___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Rewrites_rewriteCandidates___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Rewrites_rewriteCandidates___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_rewriteCandidates(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_rewriteCandidates___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_InsertionSort_0__Array_insertionSort_swapLoop___at___00__private_Init_Data_Array_InsertionSort_0__Array_insertionSort_traverse___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RewriteResult_newGoal(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RewriteResult_newGoal___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_RewriteResult_addSuggestion___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RewriteResult_addSuggestion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_RewriteResult_addSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RewriteResult_addSuggestion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Rewrites_takeListAux_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Rewrites_takeListAux_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_takeListAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_takeListAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Rewrites_takeListAux_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Rewrites_takeListAux_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Rewrites_findRewrites___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Rewrites_findRewrites___closed__0;
static lean_once_cell_t l_Lean_Meta_Rewrites_findRewrites___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Rewrites_findRewrites___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_findRewrites(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_findRewrites___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__24_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_57_ = lean_unsigned_to_nat(2316440083u);
v___x_58_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__23_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_));
v___x_59_ = l_Lean_Name_num___override(v___x_58_, v___x_57_);
return v___x_59_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__26_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; 
v___x_61_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__25_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_));
v___x_62_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__24_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__24_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__24_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_);
v___x_63_ = l_Lean_Name_str___override(v___x_62_, v___x_61_);
return v___x_63_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__28_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_65_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__27_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_));
v___x_66_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__26_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__26_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__26_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_);
v___x_67_ = l_Lean_Name_str___override(v___x_66_, v___x_65_);
return v___x_67_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__29_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_68_ = lean_unsigned_to_nat(2u);
v___x_69_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__28_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__28_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__28_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_);
v___x_70_ = l_Lean_Name_num___override(v___x_69_, v___x_68_);
return v___x_70_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_72_; uint8_t v___x_73_; lean_object* v___x_74_; 
v___x_72_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__2_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_));
v___x_73_ = 0;
v___x_74_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__29_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__29_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__29_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_72_, v___x_73_, v___x_74_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2____boxed(lean_object* v_a_77_){
_start:
{
lean_object* v_res_78_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_();
v_res_78_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_78_, 0, _res.v0);
}
return v_res_78_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_97_; uint8_t v___x_98_; lean_object* v___x_99_; 
v___x_97_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__1_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2_));
v___x_98_ = 0;
v___x_99_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__5_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_97_, v___x_98_, v___x_99_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2____boxed(lean_object* v_a_102_){
_start:
{
lean_object* v_res_103_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2_();
v_res_103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_103_, 0, _res.v0);
}
return v_res_103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_rewriteResultLemma(lean_object* v_r_107_){
_start:
{
lean_object* v_eqProof_108_; lean_object* v___x_109_; lean_object* v___x_110_; uint8_t v___x_111_; 
v_eqProof_108_ = lean_ctor_get(v_r_107_, 1);
v___x_109_ = ((lean_object*)(l_Lean_Meta_Rewrites_rewriteResultLemma___closed__1));
v___x_110_ = lean_unsigned_to_nat(6u);
v___x_111_ = l_Lean_Expr_isAppOfArity(v_eqProof_108_, v___x_109_, v___x_110_);
if (v___x_111_ == 0)
{
lean_object* v___x_112_; 
v___x_112_ = lean_box(0);
return v___x_112_;
}
else
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_113_ = lean_unsigned_to_nat(5u);
v___x_114_ = l_Lean_Expr_getAppNumArgs(v_eqProof_108_);
v___x_115_ = lean_nat_sub(v___x_114_, v___x_113_);
lean_dec(v___x_114_);
v___x_116_ = lean_unsigned_to_nat(1u);
v___x_117_ = lean_nat_sub(v___x_115_, v___x_116_);
lean_dec(v___x_115_);
v___x_118_ = l_Lean_Expr_getRevArg_x21(v_eqProof_108_, v___x_117_);
v___x_119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_119_, 0, v___x_118_);
return v___x_119_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_rewriteResultLemma___boxed(lean_object* v_r_120_){
_start:
{
lean_object* v_res_121_; 
v_res_121_ = l_Lean_Meta_Rewrites_rewriteResultLemma(v_r_120_);
lean_dec_ref(v_r_120_);
return v_res_121_;
}
}
static lean_object* _init_l_Lean_Meta_Rewrites_forwardWeight(void){
_start:
{
lean_object* v___x_122_; 
v___x_122_ = lean_unsigned_to_nat(2u);
return v___x_122_;
}
}
static lean_object* _init_l_Lean_Meta_Rewrites_backwardWeight(void){
_start:
{
lean_object* v___x_123_; 
v___x_123_ = lean_unsigned_to_nat(1u);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_ctorIdx___impl(uint8_t v_x_124_){
_start:
{
lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_125_ = lean_box(v_x_124_);
v___x_126_ = lean_obj_tag_nat(v___x_125_);
lean_dec(v___x_125_);
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_ctorIdx___impl___boxed(lean_object* v_x_127_){
_start:
{
uint8_t v_x_4__boxed_128_; lean_object* v_res_129_; 
v_x_4__boxed_128_ = lean_unbox(v_x_127_);
v_res_129_ = l_Lean_Meta_Rewrites_RwDirection_ctorIdx___impl(v_x_4__boxed_128_);
return v_res_129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_ctorElim___redArg(lean_object* v_k_130_){
_start:
{
lean_inc(v_k_130_);
return v_k_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_ctorElim___redArg___boxed(lean_object* v_k_131_){
_start:
{
lean_object* v_res_132_; 
v_res_132_ = l_Lean_Meta_Rewrites_RwDirection_ctorElim___redArg(v_k_131_);
lean_dec(v_k_131_);
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_ctorElim(lean_object* v_motive_133_, lean_object* v_ctorIdx_134_, uint8_t v_t_135_, lean_object* v_h_136_, lean_object* v_k_137_){
_start:
{
lean_inc(v_k_137_);
return v_k_137_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_ctorElim___boxed(lean_object* v_motive_138_, lean_object* v_ctorIdx_139_, lean_object* v_t_140_, lean_object* v_h_141_, lean_object* v_k_142_){
_start:
{
uint8_t v_t_boxed_143_; lean_object* v_res_144_; 
v_t_boxed_143_ = lean_unbox(v_t_140_);
v_res_144_ = l_Lean_Meta_Rewrites_RwDirection_ctorElim(v_motive_138_, v_ctorIdx_139_, v_t_boxed_143_, v_h_141_, v_k_142_);
lean_dec(v_k_142_);
lean_dec(v_ctorIdx_139_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_forward_elim___redArg(lean_object* v_forward_145_){
_start:
{
lean_inc(v_forward_145_);
return v_forward_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_forward_elim___redArg___boxed(lean_object* v_forward_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l_Lean_Meta_Rewrites_RwDirection_forward_elim___redArg(v_forward_146_);
lean_dec(v_forward_146_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_forward_elim(lean_object* v_motive_148_, uint8_t v_t_149_, lean_object* v_h_150_, lean_object* v_forward_151_){
_start:
{
lean_inc(v_forward_151_);
return v_forward_151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_forward_elim___boxed(lean_object* v_motive_152_, lean_object* v_t_153_, lean_object* v_h_154_, lean_object* v_forward_155_){
_start:
{
uint8_t v_t_boxed_156_; lean_object* v_res_157_; 
v_t_boxed_156_ = lean_unbox(v_t_153_);
v_res_157_ = l_Lean_Meta_Rewrites_RwDirection_forward_elim(v_motive_152_, v_t_boxed_156_, v_h_154_, v_forward_155_);
lean_dec(v_forward_155_);
return v_res_157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_backward_elim___redArg(lean_object* v_backward_158_){
_start:
{
lean_inc(v_backward_158_);
return v_backward_158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_backward_elim___redArg___boxed(lean_object* v_backward_159_){
_start:
{
lean_object* v_res_160_; 
v_res_160_ = l_Lean_Meta_Rewrites_RwDirection_backward_elim___redArg(v_backward_159_);
lean_dec(v_backward_159_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_backward_elim(lean_object* v_motive_161_, uint8_t v_t_162_, lean_object* v_h_163_, lean_object* v_backward_164_){
_start:
{
lean_inc(v_backward_164_);
return v_backward_164_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RwDirection_backward_elim___boxed(lean_object* v_motive_165_, lean_object* v_t_166_, lean_object* v_h_167_, lean_object* v_backward_168_){
_start:
{
uint8_t v_t_boxed_169_; lean_object* v_res_170_; 
v_t_boxed_169_ = lean_unbox(v_t_166_);
v_res_170_ = l_Lean_Meta_Rewrites_RwDirection_backward_elim(v_motive_165_, v_t_boxed_169_, v_h_167_, v_backward_168_);
lean_dec(v_backward_168_);
return v_res_170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___redArg___lam__0(lean_object* v_k_171_, lean_object* v_b_172_, lean_object* v_c_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_){
_start:
{
lean_object* v___x_179_; 
lean_inc(v___y_177_);
lean_inc_ref(v___y_176_);
lean_inc(v___y_175_);
lean_inc_ref(v___y_174_);
v___x_179_ = lean_apply_7(v_k_171_, v_b_172_, v_c_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_179_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_179_);
lean_dec_ref(v___x_179_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___redArg___lam__0___boxed(lean_object* v_k_180_, lean_object* v_b_181_, lean_object* v_c_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_){
_start:
{
lean_object* v_res_188_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___redArg___lam__0(v_k_180_, v_b_181_, v_c_182_, v___y_183_, v___y_184_, v___y_185_, v___y_186_);
v_res_188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_188_, 0, _res.v0);
}
lean_dec(v___y_186_);
lean_dec_ref(v___y_185_);
lean_dec(v___y_184_);
lean_dec_ref(v___y_183_);
return v_res_188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___redArg(lean_object* v_type_189_, lean_object* v_k_190_, uint8_t v_cleanupAnnotations_191_, uint8_t v_whnfType_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_){
_start:
{
lean_object* v___f_198_; lean_object* v___y_199_; uint8_t v___y_200_; 
v___f_198_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_198_, 0, v_k_190_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_189_, v___f_198_, v_cleanupAnnotations_191_, v_whnfType_192_, v___y_193_, v___y_194_, v___y_195_, v___y_196_);
v___y_199_ = _res.v0;
v___y_200_ = _res.v1;
}
if (v___y_200_ == 0)
{
uint8_t v_tag_201_; 
v_tag_201_ = 0;
struct lean_results_1 _res = {v___y_199_, v_tag_201_};
return _res;
}
else
{
uint8_t v_tag_202_; 
v_tag_202_ = 1;
struct lean_results_1 _res = {v___y_199_, v_tag_202_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___redArg___boxed(lean_object* v_type_203_, lean_object* v_k_204_, lean_object* v_cleanupAnnotations_205_, lean_object* v_whnfType_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_212_; uint8_t v_whnfType_boxed_213_; lean_object* v_res_214_; 
v_cleanupAnnotations_boxed_212_ = lean_unbox(v_cleanupAnnotations_205_);
v_whnfType_boxed_213_ = lean_unbox(v_whnfType_206_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___redArg(v_type_203_, v_k_204_, v_cleanupAnnotations_boxed_212_, v_whnfType_boxed_213_, v___y_207_, v___y_208_, v___y_209_, v___y_210_);
v_res_214_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_214_, 0, _res.v0);
}
lean_dec(v___y_210_);
lean_dec_ref(v___y_209_);
lean_dec(v___y_208_);
lean_dec_ref(v___y_207_);
return v_res_214_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0(lean_object* v_00_u03b1_215_, lean_object* v_type_216_, lean_object* v_k_217_, uint8_t v_cleanupAnnotations_218_, uint8_t v_whnfType_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___redArg(v_type_216_, v_k_217_, v_cleanupAnnotations_218_, v_whnfType_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___boxed(lean_object* v_00_u03b1_227_, lean_object* v_type_228_, lean_object* v_k_229_, lean_object* v_cleanupAnnotations_230_, lean_object* v_whnfType_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_237_; uint8_t v_whnfType_boxed_238_; lean_object* v_res_239_; 
v_cleanupAnnotations_boxed_237_ = lean_unbox(v_cleanupAnnotations_230_);
v_whnfType_boxed_238_ = lean_unbox(v_whnfType_231_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0(v_00_u03b1_227_, v_type_228_, v_k_229_, v_cleanupAnnotations_boxed_237_, v_whnfType_boxed_238_, v___y_232_, v___y_233_, v___y_234_, v___y_235_);
v_res_239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_239_, 0, _res.v0);
}
lean_dec(v___y_235_);
lean_dec_ref(v___y_234_);
lean_dec(v___y_233_);
lean_dec_ref(v___y_232_);
return v_res_239_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__1___redArg(lean_object* v_k_240_, uint8_t v_allowLevelAssignments_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_){
_start:
{
lean_object* v___y_247_; uint8_t v___y_248_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_241_, v_k_240_, v___y_242_, v___y_243_, v___y_244_, v___y_245_);
v___y_247_ = _res.v0;
v___y_248_ = _res.v1;
}
if (v___y_248_ == 0)
{
uint8_t v_tag_249_; 
v_tag_249_ = 0;
struct lean_results_1 _res = {v___y_247_, v_tag_249_};
return _res;
}
else
{
uint8_t v_tag_250_; 
v_tag_250_ = 1;
struct lean_results_1 _res = {v___y_247_, v_tag_250_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__1___redArg___boxed(lean_object* v_k_251_, lean_object* v_allowLevelAssignments_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_258_; lean_object* v_res_259_; 
v_allowLevelAssignments_boxed_258_ = lean_unbox(v_allowLevelAssignments_252_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__1___redArg(v_k_251_, v_allowLevelAssignments_boxed_258_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
v_res_259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_259_, 0, _res.v0);
}
lean_dec(v___y_256_);
lean_dec_ref(v___y_255_);
lean_dec(v___y_254_);
lean_dec_ref(v___y_253_);
return v_res_259_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__1(lean_object* v_00_u03b1_260_, lean_object* v_k_261_, uint8_t v_allowLevelAssignments_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__1___redArg(v_k_261_, v_allowLevelAssignments_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__1___boxed(lean_object* v_00_u03b1_270_, lean_object* v_k_271_, lean_object* v_allowLevelAssignments_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_278_; lean_object* v_res_279_; 
v_allowLevelAssignments_boxed_278_ = lean_unbox(v_allowLevelAssignments_272_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__1(v_00_u03b1_270_, v_k_271_, v_allowLevelAssignments_boxed_278_, v___y_273_, v___y_274_, v___y_275_, v___y_276_);
v_res_279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_279_, 0, _res.v0);
}
lean_dec(v___y_276_);
lean_dec_ref(v___y_275_);
lean_dec(v___y_274_);
lean_dec_ref(v___y_273_);
return v_res_279_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0(lean_object* v_name_284_, lean_object* v_x_285_, lean_object* v_type_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_){
_start:
{
lean_object* v___x_295_; lean_object* v_fst_296_; 
v___x_295_ = l_Lean_Expr_getAppFnArgs(v_type_286_);
v_fst_296_ = lean_ctor_get(v___x_295_, 0);
lean_inc(v_fst_296_);
if (lean_obj_tag(v_fst_296_) == 1)
{
lean_object* v_pre_297_; 
v_pre_297_ = lean_ctor_get(v_fst_296_, 0);
if (lean_obj_tag(v_pre_297_) == 0)
{
lean_object* v_snd_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_357_; 
v_snd_298_ = lean_ctor_get(v___x_295_, 1);
v_isSharedCheck_357_ = !lean_is_exclusive(v___x_295_);
if (v_isSharedCheck_357_ == 0)
{
lean_object* v_unused_358_; 
v_unused_358_ = lean_ctor_get(v___x_295_, 0);
lean_dec(v_unused_358_);
v___x_300_ = v___x_295_;
v_isShared_301_ = v_isSharedCheck_357_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_snd_298_);
lean_dec(v___x_295_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_357_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
lean_object* v_str_302_; lean_object* v___x_303_; uint8_t v___x_304_; 
v_str_302_ = lean_ctor_get(v_fst_296_, 1);
lean_inc_ref(v_str_302_);
lean_dec_ref_known(v_fst_296_, 2);
v___x_303_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__1));
v___x_304_ = lean_string_dec_eq(v_str_302_, v___x_303_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; uint8_t v___x_306_; 
v___x_305_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__2));
v___x_306_ = lean_string_dec_eq(v_str_302_, v___x_305_);
lean_dec_ref(v_str_302_);
if (v___x_306_ == 0)
{
lean_del_object(v___x_300_);
lean_dec(v_snd_298_);
lean_dec(v_name_284_);
goto v___jp_292_;
}
else
{
lean_object* v___x_307_; lean_object* v___x_308_; uint8_t v___x_309_; 
v___x_307_ = lean_array_get_size(v_snd_298_);
v___x_308_ = lean_unsigned_to_nat(2u);
v___x_309_ = lean_nat_dec_eq(v___x_307_, v___x_308_);
if (v___x_309_ == 0)
{
lean_del_object(v___x_300_);
lean_dec(v_snd_298_);
lean_dec(v_name_284_);
goto v___jp_292_;
}
else
{
lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; uint8_t v___x_315_; lean_object* v___x_316_; lean_object* v___x_318_; 
v___x_310_ = lean_unsigned_to_nat(0u);
v___x_311_ = lean_array_fget(v_snd_298_, v___x_310_);
v___x_312_ = lean_unsigned_to_nat(1u);
v___x_313_ = lean_array_fget(v_snd_298_, v___x_312_);
lean_dec(v_snd_298_);
v___x_314_ = lean_mk_empty_array_with_capacity(v___x_308_);
v___x_315_ = 0;
v___x_316_ = lean_box(v___x_315_);
lean_inc(v_name_284_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 1, v___x_316_);
lean_ctor_set(v___x_300_, 0, v_name_284_);
v___x_318_ = v___x_300_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v_name_284_);
lean_ctor_set(v_reuseFailAlloc_331_, 1, v___x_316_);
v___x_318_ = v_reuseFailAlloc_331_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
lean_object* v___y_319_; uint8_t v___y_320_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(v___x_311_, v___x_318_, v___y_287_, v___y_288_, v___y_289_, v___y_290_);
v___y_319_ = _res.v0;
v___y_320_ = _res.v1;
}
if (v___y_320_ == 0)
{
lean_object* v___x_321_; uint8_t v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___y_325_; uint8_t v___y_326_; 
v___x_321_ = lean_array_push(v___x_314_, v___y_319_);
v___x_322_ = 1;
v___x_323_ = lean_box(v___x_322_);
v___x_324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_324_, 0, v_name_284_);
lean_ctor_set(v___x_324_, 1, v___x_323_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(v___x_313_, v___x_324_, v___y_287_, v___y_288_, v___y_289_, v___y_290_);
v___y_325_ = _res.v0;
v___y_326_ = _res.v1;
}
if (v___y_326_ == 0)
{
lean_object* v___x_327_; uint8_t v_tag_328_; 
v___x_327_ = lean_array_push(v___x_321_, v___y_325_);
v_tag_328_ = 0;
struct lean_results_1 _res = {v___x_327_, v_tag_328_};
return _res;
}
else
{
uint8_t v_tag_329_; 
lean_dec_ref(v___x_321_);
v_tag_329_ = 1;
struct lean_results_1 _res = {v___y_325_, v_tag_329_};
return _res;
}
}
else
{
uint8_t v_tag_330_; 
lean_dec_ref(v___x_314_);
lean_dec(v___x_313_);
lean_dec(v_name_284_);
v_tag_330_ = 1;
struct lean_results_1 _res = {v___y_319_, v_tag_330_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_332_; lean_object* v___x_333_; uint8_t v___x_334_; 
lean_dec_ref(v_str_302_);
v___x_332_ = lean_array_get_size(v_snd_298_);
v___x_333_ = lean_unsigned_to_nat(3u);
v___x_334_ = lean_nat_dec_eq(v___x_332_, v___x_333_);
if (v___x_334_ == 0)
{
lean_del_object(v___x_300_);
lean_dec(v_snd_298_);
lean_dec(v_name_284_);
goto v___jp_292_;
}
else
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; uint8_t v___x_340_; lean_object* v___x_341_; lean_object* v___x_343_; 
v___x_335_ = lean_unsigned_to_nat(1u);
v___x_336_ = lean_array_fget(v_snd_298_, v___x_335_);
v___x_337_ = lean_unsigned_to_nat(2u);
v___x_338_ = lean_array_fget(v_snd_298_, v___x_337_);
lean_dec(v_snd_298_);
v___x_339_ = lean_mk_empty_array_with_capacity(v___x_337_);
v___x_340_ = 0;
v___x_341_ = lean_box(v___x_340_);
lean_inc(v_name_284_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 1, v___x_341_);
lean_ctor_set(v___x_300_, 0, v_name_284_);
v___x_343_ = v___x_300_;
goto v_reusejp_342_;
}
else
{
lean_object* v_reuseFailAlloc_356_; 
v_reuseFailAlloc_356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_356_, 0, v_name_284_);
lean_ctor_set(v_reuseFailAlloc_356_, 1, v___x_341_);
v___x_343_ = v_reuseFailAlloc_356_;
goto v_reusejp_342_;
}
v_reusejp_342_:
{
lean_object* v___y_344_; uint8_t v___y_345_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(v___x_336_, v___x_343_, v___y_287_, v___y_288_, v___y_289_, v___y_290_);
v___y_344_ = _res.v0;
v___y_345_ = _res.v1;
}
if (v___y_345_ == 0)
{
lean_object* v___x_346_; uint8_t v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___y_350_; uint8_t v___y_351_; 
v___x_346_ = lean_array_push(v___x_339_, v___y_344_);
v___x_347_ = 1;
v___x_348_ = lean_box(v___x_347_);
v___x_349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_349_, 0, v_name_284_);
lean_ctor_set(v___x_349_, 1, v___x_348_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(v___x_338_, v___x_349_, v___y_287_, v___y_288_, v___y_289_, v___y_290_);
v___y_350_ = _res.v0;
v___y_351_ = _res.v1;
}
if (v___y_351_ == 0)
{
lean_object* v___x_352_; uint8_t v_tag_353_; 
v___x_352_ = lean_array_push(v___x_346_, v___y_350_);
v_tag_353_ = 0;
struct lean_results_1 _res = {v___x_352_, v_tag_353_};
return _res;
}
else
{
uint8_t v_tag_354_; 
lean_dec_ref(v___x_346_);
v_tag_354_ = 1;
struct lean_results_1 _res = {v___y_350_, v_tag_354_};
return _res;
}
}
else
{
uint8_t v_tag_355_; 
lean_dec_ref(v___x_339_);
lean_dec(v___x_338_);
lean_dec(v_name_284_);
v_tag_355_ = 1;
struct lean_results_1 _res = {v___y_344_, v_tag_355_};
return _res;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_fst_296_, 2);
lean_dec_ref(v___x_295_);
lean_dec(v_name_284_);
goto v___jp_292_;
}
}
else
{
lean_dec(v_fst_296_);
lean_dec_ref(v___x_295_);
lean_dec(v_name_284_);
goto v___jp_292_;
}
v___jp_292_:
{
lean_object* v___x_293_; uint8_t v_tag_294_; 
v___x_293_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__0));
v_tag_294_ = 0;
struct lean_results_1 _res = {v___x_293_, v_tag_294_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___boxed(lean_object* v_name_359_, lean_object* v_x_360_, lean_object* v_type_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_){
_start:
{
lean_object* v_res_367_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0(v_name_359_, v_x_360_, v_type_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_);
v_res_367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_367_, 0, _res.v0);
}
lean_dec(v___y_365_);
lean_dec_ref(v___y_364_);
lean_dec(v___y_363_);
lean_dec_ref(v___y_362_);
lean_dec_ref(v_type_361_);
lean_dec_ref(v_x_360_);
return v_res_367_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__1(uint8_t v___x_368_, lean_object* v_type_369_, lean_object* v___f_370_, uint8_t v___x_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_){
_start:
{
lean_object* v___y_378_; lean_object* v___x_383_; uint8_t v_transparency_384_; uint8_t v___x_385_; 
v___x_383_ = l_Lean_Meta_Context_config(v___y_372_);
v_transparency_384_ = lean_ctor_get_uint8(v___x_383_, 9);
lean_dec_ref(v___x_383_);
v___x_385_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_384_, v___x_368_);
if (v___x_385_ == 0)
{
lean_object* v_keyedConfig_386_; uint8_t v_trackZetaDelta_387_; lean_object* v_zetaDeltaSet_388_; lean_object* v_lctx_389_; lean_object* v_localInstances_390_; lean_object* v_defEqCtx_x3f_391_; lean_object* v_synthPendingDepth_392_; lean_object* v_customCanUnfoldPredicate_x3f_393_; uint8_t v_univApprox_394_; uint8_t v_inTypeClassResolution_395_; uint8_t v_cacheInferType_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_405_; 
v_keyedConfig_386_ = lean_ctor_get(v___y_372_, 0);
v_trackZetaDelta_387_ = lean_ctor_get_uint8(v___y_372_, sizeof(void*)*7);
v_zetaDeltaSet_388_ = lean_ctor_get(v___y_372_, 1);
v_lctx_389_ = lean_ctor_get(v___y_372_, 2);
v_localInstances_390_ = lean_ctor_get(v___y_372_, 3);
v_defEqCtx_x3f_391_ = lean_ctor_get(v___y_372_, 4);
v_synthPendingDepth_392_ = lean_ctor_get(v___y_372_, 5);
v_customCanUnfoldPredicate_x3f_393_ = lean_ctor_get(v___y_372_, 6);
v_univApprox_394_ = lean_ctor_get_uint8(v___y_372_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_395_ = lean_ctor_get_uint8(v___y_372_, sizeof(void*)*7 + 2);
v_cacheInferType_396_ = lean_ctor_get_uint8(v___y_372_, sizeof(void*)*7 + 3);
v_isSharedCheck_405_ = !lean_is_exclusive(v___y_372_);
if (v_isSharedCheck_405_ == 0)
{
v___x_398_ = v___y_372_;
v_isShared_399_ = v_isSharedCheck_405_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_393_);
lean_inc(v_synthPendingDepth_392_);
lean_inc(v_defEqCtx_x3f_391_);
lean_inc(v_localInstances_390_);
lean_inc(v_lctx_389_);
lean_inc(v_zetaDeltaSet_388_);
lean_inc(v_keyedConfig_386_);
lean_dec(v___y_372_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_405_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
lean_object* v___x_400_; lean_object* v___x_402_; 
v___x_400_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_368_, v_keyedConfig_386_);
if (v_isShared_399_ == 0)
{
lean_ctor_set(v___x_398_, 0, v___x_400_);
v___x_402_ = v___x_398_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_404_; 
v_reuseFailAlloc_404_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_404_, 0, v___x_400_);
lean_ctor_set(v_reuseFailAlloc_404_, 1, v_zetaDeltaSet_388_);
lean_ctor_set(v_reuseFailAlloc_404_, 2, v_lctx_389_);
lean_ctor_set(v_reuseFailAlloc_404_, 3, v_localInstances_390_);
lean_ctor_set(v_reuseFailAlloc_404_, 4, v_defEqCtx_x3f_391_);
lean_ctor_set(v_reuseFailAlloc_404_, 5, v_synthPendingDepth_392_);
lean_ctor_set(v_reuseFailAlloc_404_, 6, v_customCanUnfoldPredicate_x3f_393_);
lean_ctor_set_uint8(v_reuseFailAlloc_404_, sizeof(void*)*7, v_trackZetaDelta_387_);
lean_ctor_set_uint8(v_reuseFailAlloc_404_, sizeof(void*)*7 + 1, v_univApprox_394_);
lean_ctor_set_uint8(v_reuseFailAlloc_404_, sizeof(void*)*7 + 2, v_inTypeClassResolution_395_);
lean_ctor_set_uint8(v_reuseFailAlloc_404_, sizeof(void*)*7 + 3, v_cacheInferType_396_);
v___x_402_ = v_reuseFailAlloc_404_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
lean_object* v___x_403_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___redArg(v_type_369_, v___f_370_, v___x_371_, v___x_371_, v___x_402_, v___y_373_, v___y_374_, v___y_375_);
v___x_403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_403_, 0, _res.v0);
}
lean_dec_ref(v___x_402_);
v___y_378_ = v___x_403_;
goto v___jp_377_;
}
}
}
else
{
lean_object* v___x_406_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___redArg(v_type_369_, v___f_370_, v___x_371_, v___x_371_, v___y_372_, v___y_373_, v___y_374_, v___y_375_);
v___x_406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_406_, 0, _res.v0);
}
lean_dec_ref(v___y_372_);
v___y_378_ = v___x_406_;
goto v___jp_377_;
}
v___jp_377_:
{
if (lean_ptr_tag(v___y_378_) == 0)
{
lean_object* v_a_379_; uint8_t v_tag_380_; 
v_a_379_ = lean_ctor_get(v___y_378_, 0);
lean_inc(v_a_379_);
lean_dec_ref_known(v___y_378_, 1);
v_tag_380_ = 0;
struct lean_results_1 _res = {v_a_379_, v_tag_380_};
return _res;
}
else
{
lean_object* v_a_381_; uint8_t v_tag_382_; 
v_a_381_ = lean_ctor_get(v___y_378_, 0);
lean_inc(v_a_381_);
lean_dec_ref_known(v___y_378_, 1);
v_tag_382_ = 1;
struct lean_results_1 _res = {v_a_381_, v_tag_382_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__1___boxed(lean_object* v___x_407_, lean_object* v_type_408_, lean_object* v___f_409_, lean_object* v___x_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_){
_start:
{
uint8_t v___x_3930__boxed_416_; uint8_t v___x_3932__boxed_417_; lean_object* v_res_418_; 
v___x_3930__boxed_416_ = lean_unbox(v___x_407_);
v___x_3932__boxed_417_ = lean_unbox(v___x_410_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__1(v___x_3930__boxed_416_, v_type_408_, v___f_409_, v___x_3932__boxed_417_, v___y_411_, v___y_412_, v___y_413_, v___y_414_);
v_res_418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_418_, 0, _res.v0);
}
lean_dec(v___y_414_);
lean_dec_ref(v___y_413_);
lean_dec(v___y_412_);
return v_res_418_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport(lean_object* v_name_423_, lean_object* v_c_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_){
_start:
{
uint8_t v___x_430_; 
lean_inc_ref(v_c_424_);
v___x_430_ = l_Lean_AsyncConstantInfo_isUnsafe(v_c_424_);
if (v___x_430_ == 0)
{
lean_object* v___f_431_; lean_object* v___y_433_; lean_object* v___y_434_; lean_object* v___y_435_; lean_object* v___y_436_; lean_object* v___x_448_; lean_object* v_env_449_; uint8_t v___x_450_; 
lean_inc_n(v_name_423_, 2);
v___f_431_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___boxed), 8, 1);
lean_closure_set(v___f_431_, 0, v_name_423_);
v___x_448_ = lean_st_ref_get(v_a_428_);
v_env_449_ = lean_ctor_get(v___x_448_, 0);
lean_inc_ref(v_env_449_);
lean_dec(v___x_448_);
v___x_450_ = l_Lean_Meta_allowCompletion(v_env_449_, v_name_423_);
lean_dec_ref(v_env_449_);
if (v___x_450_ == 0)
{
lean_object* v___x_451_; uint8_t v_tag_452_; 
lean_dec_ref(v___f_431_);
lean_dec_ref(v_c_424_);
lean_dec(v_name_423_);
v___x_451_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__0));
v_tag_452_ = 0;
struct lean_results_1 _res = {v___x_451_, v_tag_452_};
return _res;
}
else
{
lean_object* v___x_453_; lean_object* v_env_457_; uint8_t v___x_458_; 
v___x_453_ = lean_st_ref_get(v_a_428_);
v_env_457_ = lean_ctor_get(v___x_453_, 0);
lean_inc_ref(v_env_457_);
lean_dec(v___x_453_);
lean_inc(v_name_423_);
v___x_458_ = l_Lean_Linter_isDeprecated(v_env_457_, v_name_423_);
lean_dec_ref(v_env_457_);
if (v___x_458_ == 0)
{
if (lean_obj_tag(v_name_423_) == 1)
{
lean_object* v_str_459_; lean_object* v___x_468_; uint8_t v___x_469_; 
v_str_459_ = lean_ctor_get(v_name_423_, 1);
v___x_468_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___closed__1));
v___x_469_ = lean_string_dec_eq(v_str_459_, v___x_468_);
if (v___x_469_ == 0)
{
lean_object* v___x_470_; uint8_t v___x_471_; 
v___x_470_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___closed__2));
v___x_471_ = lean_string_dec_eq(v_str_459_, v___x_470_);
if (v___x_471_ == 0)
{
lean_object* v___x_472_; lean_object* v___x_473_; uint8_t v___x_474_; 
v___x_472_ = lean_string_utf8_byte_size(v_str_459_);
v___x_473_ = lean_unsigned_to_nat(4u);
v___x_474_ = lean_nat_dec_le(v___x_473_, v___x_472_);
if (v___x_474_ == 0)
{
goto v___jp_460_;
}
else
{
lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; uint8_t v___x_478_; 
v___x_475_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___closed__3));
v___x_476_ = lean_unsigned_to_nat(0u);
v___x_477_ = lean_nat_sub(v___x_472_, v___x_473_);
v___x_478_ = lean_string_memcmp(v_str_459_, v___x_475_, v___x_477_, v___x_476_, v___x_473_);
lean_dec(v___x_477_);
if (v___x_478_ == 0)
{
goto v___jp_460_;
}
else
{
lean_dec_ref_known(v_name_423_, 2);
lean_dec_ref(v___f_431_);
lean_dec_ref(v_c_424_);
goto v___jp_454_;
}
}
}
else
{
lean_dec_ref_known(v_name_423_, 2);
lean_dec_ref(v___f_431_);
lean_dec_ref(v_c_424_);
goto v___jp_454_;
}
}
else
{
lean_dec_ref_known(v_name_423_, 2);
lean_dec_ref(v___f_431_);
lean_dec_ref(v_c_424_);
goto v___jp_454_;
}
v___jp_460_:
{
lean_object* v___x_461_; lean_object* v___x_462_; uint8_t v___x_463_; 
v___x_461_ = lean_string_utf8_byte_size(v_str_459_);
v___x_462_ = lean_unsigned_to_nat(5u);
v___x_463_ = lean_nat_dec_le(v___x_462_, v___x_461_);
if (v___x_463_ == 0)
{
v___y_433_ = v_a_425_;
v___y_434_ = v_a_426_;
v___y_435_ = v_a_427_;
v___y_436_ = v_a_428_;
goto v___jp_432_;
}
else
{
lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; uint8_t v___x_467_; 
v___x_464_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___closed__0));
v___x_465_ = lean_unsigned_to_nat(0u);
v___x_466_ = lean_nat_sub(v___x_461_, v___x_462_);
v___x_467_ = lean_string_memcmp(v_str_459_, v___x_464_, v___x_466_, v___x_465_, v___x_462_);
lean_dec(v___x_466_);
if (v___x_467_ == 0)
{
v___y_433_ = v_a_425_;
v___y_434_ = v_a_426_;
v___y_435_ = v_a_427_;
v___y_436_ = v_a_428_;
goto v___jp_432_;
}
else
{
lean_dec_ref_known(v_name_423_, 2);
lean_dec_ref(v___f_431_);
lean_dec_ref(v_c_424_);
goto v___jp_454_;
}
}
}
}
else
{
v___y_433_ = v_a_425_;
v___y_434_ = v_a_426_;
v___y_435_ = v_a_427_;
v___y_436_ = v_a_428_;
goto v___jp_432_;
}
}
else
{
lean_object* v___x_479_; uint8_t v_tag_480_; 
lean_dec_ref(v___f_431_);
lean_dec_ref(v_c_424_);
lean_dec(v_name_423_);
v___x_479_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__0));
v_tag_480_ = 0;
struct lean_results_1 _res = {v___x_479_, v_tag_480_};
return _res;
}
v___jp_454_:
{
lean_object* v___x_455_; uint8_t v_tag_456_; 
v___x_455_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__0));
v_tag_456_ = 0;
struct lean_results_1 _res = {v___x_455_, v_tag_456_};
return _res;
}
}
v___jp_432_:
{
uint8_t v___x_437_; 
v___x_437_ = l_Lean_Name_isMetaprogramming(v_name_423_);
if (v___x_437_ == 0)
{
lean_object* v___x_438_; lean_object* v_type_439_; uint8_t v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___f_443_; 
v___x_438_ = l_Lean_AsyncConstantInfo_toConstantVal(v_c_424_);
v_type_439_ = lean_ctor_get(v___x_438_, 2);
lean_inc_ref(v_type_439_);
lean_dec_ref(v___x_438_);
v___x_440_ = 2;
v___x_441_ = lean_box(v___x_440_);
v___x_442_ = lean_box(v___x_437_);
v___f_443_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__1___boxed), 9, 4);
lean_closure_set(v___f_443_, 0, v___x_441_);
lean_closure_set(v___f_443_, 1, v_type_439_);
lean_closure_set(v___f_443_, 2, v___f_431_);
lean_closure_set(v___f_443_, 3, v___x_442_);
return l_Lean_Meta_withNewMCtxDepth___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__1___redArg(v___f_443_, v___x_437_, v___y_433_, v___y_434_, v___y_435_, v___y_436_);
}
else
{
lean_object* v___x_446_; uint8_t v_tag_447_; 
lean_dec_ref(v___f_431_);
lean_dec_ref(v_c_424_);
v___x_446_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__0));
v_tag_447_ = 0;
struct lean_results_1 _res = {v___x_446_, v_tag_447_};
return _res;
}
}
}
else
{
lean_object* v___x_481_; uint8_t v_tag_482_; 
lean_dec_ref(v_c_424_);
lean_dec(v_name_423_);
v___x_481_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__0));
v_tag_482_ = 0;
struct lean_results_1 _res = {v___x_481_, v_tag_482_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___boxed(lean_object* v_name_483_, lean_object* v_c_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_){
_start:
{
lean_object* v_res_490_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport(v_name_483_, v_c_484_, v_a_485_, v_a_486_, v_a_487_, v_a_488_);
v_res_490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_490_, 0, _res.v0);
}
lean_dec(v_a_488_);
lean_dec_ref(v_a_487_);
lean_dec(v_a_486_);
lean_dec_ref(v_a_485_);
return v_res_490_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_Rewrites_localHypotheses_spec__0(lean_object* v_a_491_, lean_object* v_x_492_){
_start:
{
if (!lean_is_scalar(v_x_492_))
{
lean_object* v_head_494_; lean_object* v_tail_495_; uint8_t v___x_496_; 
v_head_494_ = lean_ctor_get(v_x_492_, 0);
v_tail_495_ = lean_ctor_get(v_x_492_, 1);
v___x_496_ = l_Lean_instBEqFVarId_beq(v_a_491_, v_head_494_);
if (v___x_496_ == 0)
{
v_x_492_ = v_tail_495_;
goto _start;
}
else
{
return v___x_496_;
}
}
else
{
uint8_t v___x_493_; 
v___x_493_ = 0;
return v___x_493_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_Rewrites_localHypotheses_spec__0___boxed(lean_object* v_a_498_, lean_object* v_x_499_){
_start:
{
uint8_t v_res_500_; lean_object* v_r_501_; 
v_res_500_ = l_List_elem___at___00Lean_Meta_Rewrites_localHypotheses_spec__0(v_a_498_, v_x_499_);
lean_dec(v_x_499_);
lean_dec(v_a_498_);
v_r_501_ = lean_box(v_res_500_);
return v_r_501_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_localHypotheses_spec__2(lean_object* v_except_502_, lean_object* v_as_503_, size_t v_sz_504_, size_t v_i_505_, lean_object* v_b_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_){
_start:
{
lean_object* v_a_513_; uint8_t v___x_518_; 
v___x_518_ = lean_usize_dec_lt(v_i_505_, v_sz_504_);
if (v___x_518_ == 0)
{
uint8_t v_tag_519_; 
v_tag_519_ = 0;
struct lean_results_1 _res = {v_b_506_, v_tag_519_};
return _res;
}
else
{
lean_object* v_a_520_; lean_object* v___x_521_; uint8_t v___x_522_; 
v_a_520_ = lean_array_uget_borrowed(v_as_503_, v_i_505_);
v___x_521_ = l_Lean_Expr_fvarId_x21(v_a_520_);
v___x_522_ = l_List_elem___at___00Lean_Meta_Rewrites_localHypotheses_spec__0(v___x_521_, v_except_502_);
lean_dec(v___x_521_);
if (v___x_522_ == 0)
{
lean_object* v___x_523_; 
lean_inc(v_a_520_);
v___x_523_ = lean_infer_type(v_a_520_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
if (lean_ptr_tag(v___x_523_) == 0)
{
lean_object* v_a_524_; lean_object* v___x_525_; uint8_t v___x_526_; lean_object* v___y_527_; uint8_t v___y_528_; 
v_a_524_ = lean_ctor_get(v___x_523_, 0);
lean_inc(v_a_524_);
lean_dec_ref_known(v___x_523_, 1);
v___x_525_ = lean_box(0);
v___x_526_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescopeReducing(v_a_524_, v___x_525_, v___x_526_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
v___y_527_ = _res.v0;
v___y_528_ = _res.v1;
}
if (v___y_528_ == 0)
{
lean_object* v_snd_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_593_; 
v_snd_529_ = lean_ctor_get(v___y_527_, 1);
v_isSharedCheck_593_ = !lean_is_exclusive(v___y_527_);
if (v_isSharedCheck_593_ == 0)
{
lean_object* v_unused_594_; 
v_unused_594_ = lean_ctor_get(v___y_527_, 0);
lean_dec(v_unused_594_);
v___x_531_ = v___y_527_;
v_isShared_532_ = v_isSharedCheck_593_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_snd_529_);
lean_dec(v___y_527_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_593_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
lean_object* v_snd_533_; lean_object* v___x_535_; uint8_t v_isShared_536_; uint8_t v_isSharedCheck_591_; 
v_snd_533_ = lean_ctor_get(v_snd_529_, 1);
v_isSharedCheck_591_ = !lean_is_exclusive(v_snd_529_);
if (v_isSharedCheck_591_ == 0)
{
lean_object* v_unused_592_; 
v_unused_592_ = lean_ctor_get(v_snd_529_, 0);
lean_dec(v_unused_592_);
v___x_535_ = v_snd_529_;
v_isShared_536_ = v_isSharedCheck_591_;
goto v_resetjp_534_;
}
else
{
lean_inc(v_snd_533_);
lean_dec(v_snd_529_);
v___x_535_ = lean_box(0);
v_isShared_536_ = v_isSharedCheck_591_;
goto v_resetjp_534_;
}
v_resetjp_534_:
{
lean_object* v___y_537_; uint8_t v___y_538_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfR(v_snd_533_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
v___y_537_ = _res.v0;
v___y_538_ = _res.v1;
}
if (v___y_538_ == 0)
{
lean_object* v___x_539_; lean_object* v_fst_540_; 
v___x_539_ = l_Lean_Expr_getAppFnArgs(v___y_537_);
lean_dec(v___y_537_);
v_fst_540_ = lean_ctor_get(v___x_539_, 0);
lean_inc(v_fst_540_);
if (lean_obj_tag(v_fst_540_) == 1)
{
lean_object* v_pre_541_; 
v_pre_541_ = lean_ctor_get(v_fst_540_, 0);
if (lean_obj_tag(v_pre_541_) == 0)
{
lean_object* v_snd_542_; lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_588_; 
v_snd_542_ = lean_ctor_get(v___x_539_, 1);
v_isSharedCheck_588_ = !lean_is_exclusive(v___x_539_);
if (v_isSharedCheck_588_ == 0)
{
lean_object* v_unused_589_; 
v_unused_589_ = lean_ctor_get(v___x_539_, 0);
lean_dec(v_unused_589_);
v___x_544_ = v___x_539_;
v_isShared_545_ = v_isSharedCheck_588_;
goto v_resetjp_543_;
}
else
{
lean_inc(v_snd_542_);
lean_dec(v___x_539_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_588_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v_str_546_; lean_object* v___x_547_; uint8_t v___x_548_; 
v_str_546_ = lean_ctor_get(v_fst_540_, 1);
lean_inc_ref(v_str_546_);
lean_dec_ref_known(v_fst_540_, 2);
v___x_547_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__1));
v___x_548_ = lean_string_dec_eq(v_str_546_, v___x_547_);
if (v___x_548_ == 0)
{
lean_object* v___x_549_; uint8_t v___x_550_; 
v___x_549_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport___lam__0___closed__2));
v___x_550_ = lean_string_dec_eq(v_str_546_, v___x_549_);
lean_dec_ref(v_str_546_);
if (v___x_550_ == 0)
{
lean_del_object(v___x_544_);
lean_dec(v_snd_542_);
lean_del_object(v___x_535_);
lean_del_object(v___x_531_);
v_a_513_ = v_b_506_;
goto v___jp_512_;
}
else
{
lean_object* v___x_551_; lean_object* v___x_552_; uint8_t v___x_553_; 
v___x_551_ = lean_array_get_size(v_snd_542_);
lean_dec(v_snd_542_);
v___x_552_ = lean_unsigned_to_nat(2u);
v___x_553_ = lean_nat_dec_eq(v___x_551_, v___x_552_);
if (v___x_553_ == 0)
{
lean_del_object(v___x_544_);
lean_del_object(v___x_535_);
lean_del_object(v___x_531_);
v_a_513_ = v_b_506_;
goto v___jp_512_;
}
else
{
lean_object* v___x_554_; lean_object* v___x_556_; 
v___x_554_ = lean_box(v___x_522_);
if (v_isShared_545_ == 0)
{
lean_ctor_set(v___x_544_, 1, v___x_552_);
lean_ctor_set(v___x_544_, 0, v___x_554_);
v___x_556_ = v___x_544_;
goto v_reusejp_555_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v___x_554_);
lean_ctor_set(v_reuseFailAlloc_568_, 1, v___x_552_);
v___x_556_ = v_reuseFailAlloc_568_;
goto v_reusejp_555_;
}
v_reusejp_555_:
{
lean_object* v___x_558_; 
lean_inc(v_a_520_);
if (v_isShared_536_ == 0)
{
lean_ctor_set(v___x_535_, 1, v___x_556_);
lean_ctor_set(v___x_535_, 0, v_a_520_);
v___x_558_ = v___x_535_;
goto v_reusejp_557_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v_a_520_);
lean_ctor_set(v_reuseFailAlloc_567_, 1, v___x_556_);
v___x_558_ = v_reuseFailAlloc_567_;
goto v_reusejp_557_;
}
v_reusejp_557_:
{
lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_563_; 
v___x_559_ = lean_array_push(v_b_506_, v___x_558_);
v___x_560_ = lean_unsigned_to_nat(1u);
v___x_561_ = lean_box(v___x_518_);
if (v_isShared_532_ == 0)
{
lean_ctor_set(v___x_531_, 1, v___x_560_);
lean_ctor_set(v___x_531_, 0, v___x_561_);
v___x_563_ = v___x_531_;
goto v_reusejp_562_;
}
else
{
lean_object* v_reuseFailAlloc_566_; 
v_reuseFailAlloc_566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_566_, 0, v___x_561_);
lean_ctor_set(v_reuseFailAlloc_566_, 1, v___x_560_);
v___x_563_ = v_reuseFailAlloc_566_;
goto v_reusejp_562_;
}
v_reusejp_562_:
{
lean_object* v___x_564_; lean_object* v___x_565_; 
lean_inc(v_a_520_);
v___x_564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_564_, 0, v_a_520_);
lean_ctor_set(v___x_564_, 1, v___x_563_);
v___x_565_ = lean_array_push(v___x_559_, v___x_564_);
v_a_513_ = v___x_565_;
goto v___jp_512_;
}
}
}
}
}
}
else
{
lean_object* v___x_569_; lean_object* v___x_570_; uint8_t v___x_571_; 
lean_dec_ref(v_str_546_);
v___x_569_ = lean_array_get_size(v_snd_542_);
lean_dec(v_snd_542_);
v___x_570_ = lean_unsigned_to_nat(3u);
v___x_571_ = lean_nat_dec_eq(v___x_569_, v___x_570_);
if (v___x_571_ == 0)
{
lean_del_object(v___x_544_);
lean_del_object(v___x_535_);
lean_del_object(v___x_531_);
v_a_513_ = v_b_506_;
goto v___jp_512_;
}
else
{
lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_575_; 
v___x_572_ = lean_unsigned_to_nat(2u);
v___x_573_ = lean_box(v___x_522_);
if (v_isShared_545_ == 0)
{
lean_ctor_set(v___x_544_, 1, v___x_572_);
lean_ctor_set(v___x_544_, 0, v___x_573_);
v___x_575_ = v___x_544_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_587_; 
v_reuseFailAlloc_587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_587_, 0, v___x_573_);
lean_ctor_set(v_reuseFailAlloc_587_, 1, v___x_572_);
v___x_575_ = v_reuseFailAlloc_587_;
goto v_reusejp_574_;
}
v_reusejp_574_:
{
lean_object* v___x_577_; 
lean_inc(v_a_520_);
if (v_isShared_536_ == 0)
{
lean_ctor_set(v___x_535_, 1, v___x_575_);
lean_ctor_set(v___x_535_, 0, v_a_520_);
v___x_577_ = v___x_535_;
goto v_reusejp_576_;
}
else
{
lean_object* v_reuseFailAlloc_586_; 
v_reuseFailAlloc_586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_586_, 0, v_a_520_);
lean_ctor_set(v_reuseFailAlloc_586_, 1, v___x_575_);
v___x_577_ = v_reuseFailAlloc_586_;
goto v_reusejp_576_;
}
v_reusejp_576_:
{
lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_582_; 
v___x_578_ = lean_array_push(v_b_506_, v___x_577_);
v___x_579_ = lean_unsigned_to_nat(1u);
v___x_580_ = lean_box(v___x_518_);
if (v_isShared_532_ == 0)
{
lean_ctor_set(v___x_531_, 1, v___x_579_);
lean_ctor_set(v___x_531_, 0, v___x_580_);
v___x_582_ = v___x_531_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v___x_580_);
lean_ctor_set(v_reuseFailAlloc_585_, 1, v___x_579_);
v___x_582_ = v_reuseFailAlloc_585_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
lean_object* v___x_583_; lean_object* v___x_584_; 
lean_inc(v_a_520_);
v___x_583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_583_, 0, v_a_520_);
lean_ctor_set(v___x_583_, 1, v___x_582_);
v___x_584_ = lean_array_push(v___x_578_, v___x_583_);
v_a_513_ = v___x_584_;
goto v___jp_512_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_fst_540_, 2);
lean_dec_ref(v___x_539_);
lean_del_object(v___x_535_);
lean_del_object(v___x_531_);
v_a_513_ = v_b_506_;
goto v___jp_512_;
}
}
else
{
lean_dec(v_fst_540_);
lean_dec_ref(v___x_539_);
lean_del_object(v___x_535_);
lean_del_object(v___x_531_);
v_a_513_ = v_b_506_;
goto v___jp_512_;
}
}
else
{
uint8_t v_tag_590_; 
lean_del_object(v___x_535_);
lean_del_object(v___x_531_);
lean_dec_ref(v_b_506_);
v_tag_590_ = 1;
struct lean_results_1 _res = {v___y_537_, v_tag_590_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_595_; 
lean_dec_ref(v_b_506_);
v_tag_595_ = 1;
struct lean_results_1 _res = {v___y_527_, v_tag_595_};
return _res;
}
}
else
{
lean_object* v_a_596_; uint8_t v_tag_597_; 
lean_dec_ref(v_b_506_);
v_a_596_ = lean_ctor_get(v___x_523_, 0);
lean_inc(v_a_596_);
lean_dec_ref_known(v___x_523_, 1);
v_tag_597_ = 1;
struct lean_results_1 _res = {v_a_596_, v_tag_597_};
return _res;
}
}
else
{
v_a_513_ = v_b_506_;
goto v___jp_512_;
}
}
v___jp_512_:
{
size_t v___x_514_; size_t v___x_515_; 
v___x_514_ = ((size_t)1ULL);
v___x_515_ = lean_usize_add(v_i_505_, v___x_514_);
v_i_505_ = v___x_515_;
v_b_506_ = v_a_513_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_localHypotheses_spec__2___boxed(lean_object* v_except_598_, lean_object* v_as_599_, lean_object* v_sz_600_, lean_object* v_i_601_, lean_object* v_b_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_){
_start:
{
size_t v_sz_boxed_608_; size_t v_i_boxed_609_; lean_object* v_res_610_; 
v_sz_boxed_608_ = lean_unbox_usize(v_sz_600_);
lean_dec(v_sz_600_);
v_i_boxed_609_ = lean_unbox_usize(v_i_601_);
lean_dec(v_i_601_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_localHypotheses_spec__2(v_except_598_, v_as_599_, v_sz_boxed_608_, v_i_boxed_609_, v_b_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_);
v_res_610_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_610_, 0, _res.v0);
}
lean_dec(v___y_606_);
lean_dec_ref(v___y_605_);
lean_dec(v___y_604_);
lean_dec_ref(v___y_603_);
lean_dec_ref(v_as_599_);
lean_dec(v_except_598_);
return v_res_610_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5_spec__6___redArg(lean_object* v_as_611_, size_t v_sz_612_, size_t v_i_613_, lean_object* v_b_614_){
_start:
{
uint8_t v___x_616_; 
v___x_616_ = lean_usize_dec_lt(v_i_613_, v_sz_612_);
if (v___x_616_ == 0)
{
uint8_t v_tag_617_; 
v_tag_617_ = 0;
struct lean_results_1 _res = {v_b_614_, v_tag_617_};
return _res;
}
else
{
lean_object* v_snd_618_; lean_object* v___x_620_; uint8_t v_isShared_621_; uint8_t v_isSharedCheck_637_; 
v_snd_618_ = lean_ctor_get(v_b_614_, 1);
v_isSharedCheck_637_ = !lean_is_exclusive(v_b_614_);
if (v_isSharedCheck_637_ == 0)
{
lean_object* v_unused_638_; 
v_unused_638_ = lean_ctor_get(v_b_614_, 0);
lean_dec(v_unused_638_);
v___x_620_ = v_b_614_;
v_isShared_621_ = v_isSharedCheck_637_;
goto v_resetjp_619_;
}
else
{
lean_inc(v_snd_618_);
lean_dec(v_b_614_);
v___x_620_ = lean_box(0);
v_isShared_621_ = v_isSharedCheck_637_;
goto v_resetjp_619_;
}
v_resetjp_619_:
{
lean_object* v___x_622_; lean_object* v_a_624_; lean_object* v_a_632_; 
v___x_622_ = lean_box(0);
v_a_632_ = lean_array_uget_borrowed(v_as_611_, v_i_613_);
if (!lean_is_scalar(v_a_632_))
{
lean_object* v_val_633_; uint8_t v___x_634_; 
v_val_633_ = lean_ctor_get(v_a_632_, 0);
v___x_634_ = l_Lean_LocalDecl_isImplementationDetail(v_val_633_);
if (v___x_634_ == 0)
{
lean_object* v___x_635_; lean_object* v___x_636_; 
lean_inc(v_val_633_);
v___x_635_ = l_Lean_LocalDecl_toExpr(v_val_633_);
v___x_636_ = lean_array_push(v_snd_618_, v___x_635_);
v_a_624_ = v___x_636_;
goto v___jp_623_;
}
else
{
v_a_624_ = v_snd_618_;
goto v___jp_623_;
}
}
else
{
v_a_624_ = v_snd_618_;
goto v___jp_623_;
}
v___jp_623_:
{
lean_object* v___x_626_; 
if (v_isShared_621_ == 0)
{
lean_ctor_set(v___x_620_, 1, v_a_624_);
lean_ctor_set(v___x_620_, 0, v___x_622_);
v___x_626_ = v___x_620_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v___x_622_);
lean_ctor_set(v_reuseFailAlloc_631_, 1, v_a_624_);
v___x_626_ = v_reuseFailAlloc_631_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
size_t v___x_627_; size_t v___x_628_; 
v___x_627_ = ((size_t)1ULL);
v___x_628_ = lean_usize_add(v_i_613_, v___x_627_);
v_i_613_ = v___x_628_;
v_b_614_ = v___x_626_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5_spec__6___redArg___boxed(lean_object* v_as_639_, lean_object* v_sz_640_, lean_object* v_i_641_, lean_object* v_b_642_, lean_object* v___y_643_){
_start:
{
size_t v_sz_boxed_644_; size_t v_i_boxed_645_; lean_object* v_res_646_; 
v_sz_boxed_644_ = lean_unbox_usize(v_sz_640_);
lean_dec(v_sz_640_);
v_i_boxed_645_ = lean_unbox_usize(v_i_641_);
lean_dec(v_i_641_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5_spec__6___redArg(v_as_639_, v_sz_boxed_644_, v_i_boxed_645_, v_b_642_);
v_res_646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_646_, 0, _res.v0);
}
lean_dec_ref(v_as_639_);
return v_res_646_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5(lean_object* v_as_647_, size_t v_sz_648_, size_t v_i_649_, lean_object* v_b_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_){
_start:
{
uint8_t v___x_656_; 
v___x_656_ = lean_usize_dec_lt(v_i_649_, v_sz_648_);
if (v___x_656_ == 0)
{
uint8_t v_tag_657_; 
v_tag_657_ = 0;
struct lean_results_1 _res = {v_b_650_, v_tag_657_};
return _res;
}
else
{
lean_object* v_snd_658_; lean_object* v___x_660_; uint8_t v_isShared_661_; uint8_t v_isSharedCheck_677_; 
v_snd_658_ = lean_ctor_get(v_b_650_, 1);
v_isSharedCheck_677_ = !lean_is_exclusive(v_b_650_);
if (v_isSharedCheck_677_ == 0)
{
lean_object* v_unused_678_; 
v_unused_678_ = lean_ctor_get(v_b_650_, 0);
lean_dec(v_unused_678_);
v___x_660_ = v_b_650_;
v_isShared_661_ = v_isSharedCheck_677_;
goto v_resetjp_659_;
}
else
{
lean_inc(v_snd_658_);
lean_dec(v_b_650_);
v___x_660_ = lean_box(0);
v_isShared_661_ = v_isSharedCheck_677_;
goto v_resetjp_659_;
}
v_resetjp_659_:
{
lean_object* v___x_662_; lean_object* v_a_664_; lean_object* v_a_672_; 
v___x_662_ = lean_box(0);
v_a_672_ = lean_array_uget_borrowed(v_as_647_, v_i_649_);
if (!lean_is_scalar(v_a_672_))
{
lean_object* v_val_673_; uint8_t v___x_674_; 
v_val_673_ = lean_ctor_get(v_a_672_, 0);
v___x_674_ = l_Lean_LocalDecl_isImplementationDetail(v_val_673_);
if (v___x_674_ == 0)
{
lean_object* v___x_675_; lean_object* v___x_676_; 
lean_inc(v_val_673_);
v___x_675_ = l_Lean_LocalDecl_toExpr(v_val_673_);
v___x_676_ = lean_array_push(v_snd_658_, v___x_675_);
v_a_664_ = v___x_676_;
goto v___jp_663_;
}
else
{
v_a_664_ = v_snd_658_;
goto v___jp_663_;
}
}
else
{
v_a_664_ = v_snd_658_;
goto v___jp_663_;
}
v___jp_663_:
{
lean_object* v___x_666_; 
if (v_isShared_661_ == 0)
{
lean_ctor_set(v___x_660_, 1, v_a_664_);
lean_ctor_set(v___x_660_, 0, v___x_662_);
v___x_666_ = v___x_660_;
goto v_reusejp_665_;
}
else
{
lean_object* v_reuseFailAlloc_671_; 
v_reuseFailAlloc_671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_671_, 0, v___x_662_);
lean_ctor_set(v_reuseFailAlloc_671_, 1, v_a_664_);
v___x_666_ = v_reuseFailAlloc_671_;
goto v_reusejp_665_;
}
v_reusejp_665_:
{
size_t v___x_667_; size_t v___x_668_; 
v___x_667_ = ((size_t)1ULL);
v___x_668_ = lean_usize_add(v_i_649_, v___x_667_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5_spec__6___redArg(v_as_647_, v_sz_648_, v___x_668_, v___x_666_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5___boxed(lean_object* v_as_679_, lean_object* v_sz_680_, lean_object* v_i_681_, lean_object* v_b_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_){
_start:
{
size_t v_sz_boxed_688_; size_t v_i_boxed_689_; lean_object* v_res_690_; 
v_sz_boxed_688_ = lean_unbox_usize(v_sz_680_);
lean_dec(v_sz_680_);
v_i_boxed_689_ = lean_unbox_usize(v_i_681_);
lean_dec(v_i_681_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5(v_as_679_, v_sz_boxed_688_, v_i_boxed_689_, v_b_682_, v___y_683_, v___y_684_, v___y_685_, v___y_686_);
v_res_690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_690_, 0, _res.v0);
}
lean_dec(v___y_686_);
lean_dec_ref(v___y_685_);
lean_dec(v___y_684_);
lean_dec_ref(v___y_683_);
lean_dec_ref(v_as_679_);
return v_res_690_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2(lean_object* v_init_691_, lean_object* v_n_692_, lean_object* v_b_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_){
_start:
{
if (lean_ptr_tag(v_n_692_) == 0)
{
lean_object* v_cs_699_; lean_object* v___x_700_; lean_object* v___x_701_; size_t v_sz_702_; size_t v___x_703_; lean_object* v___y_704_; uint8_t v___y_705_; 
v_cs_699_ = lean_ctor_get(v_n_692_, 0);
v___x_700_ = lean_box(0);
v___x_701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_701_, 0, v___x_700_);
lean_ctor_set(v___x_701_, 1, v_b_693_);
v_sz_702_ = lean_array_size(v_cs_699_);
v___x_703_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__4(v_init_691_, v_cs_699_, v_sz_702_, v___x_703_, v___x_701_, v___y_694_, v___y_695_, v___y_696_, v___y_697_);
v___y_704_ = _res.v0;
v___y_705_ = _res.v1;
}
if (v___y_705_ == 0)
{
lean_object* v_fst_706_; 
v_fst_706_ = lean_ctor_get(v___y_704_, 0);
if (!lean_is_scalar(v_fst_706_))
{
lean_object* v_val_710_; uint8_t v_tag_711_; 
lean_inc_ref(v_fst_706_);
lean_dec(v___y_704_);
v_val_710_ = lean_ctor_get(v_fst_706_, 0);
lean_inc(v_val_710_);
lean_dec_ref_known(v_fst_706_, 1);
v_tag_711_ = 0;
struct lean_results_1 _res = {v_val_710_, v_tag_711_};
return _res;
}
else
{
lean_object* v_snd_707_; lean_object* v___x_708_; uint8_t v_tag_709_; 
v_snd_707_ = lean_ctor_get(v___y_704_, 1);
lean_inc(v_snd_707_);
lean_dec(v___y_704_);
v___x_708_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_708_, 0, v_snd_707_);
v_tag_709_ = 0;
struct lean_results_1 _res = {v___x_708_, v_tag_709_};
return _res;
}
}
else
{
uint8_t v_tag_712_; 
v_tag_712_ = 1;
struct lean_results_1 _res = {v___y_704_, v_tag_712_};
return _res;
}
}
else
{
lean_object* v_vs_713_; lean_object* v___x_714_; lean_object* v___x_715_; size_t v_sz_716_; size_t v___x_717_; lean_object* v___y_718_; uint8_t v___y_719_; 
v_vs_713_ = lean_ctor_get(v_n_692_, 0);
v___x_714_ = lean_box(0);
v___x_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_715_, 0, v___x_714_);
lean_ctor_set(v___x_715_, 1, v_b_693_);
v_sz_716_ = lean_array_size(v_vs_713_);
v___x_717_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5(v_vs_713_, v_sz_716_, v___x_717_, v___x_715_, v___y_694_, v___y_695_, v___y_696_, v___y_697_);
v___y_718_ = _res.v0;
v___y_719_ = _res.v1;
}
if (v___y_719_ == 0)
{
lean_object* v_fst_720_; 
v_fst_720_ = lean_ctor_get(v___y_718_, 0);
if (!lean_is_scalar(v_fst_720_))
{
lean_object* v_val_724_; uint8_t v_tag_725_; 
lean_inc_ref(v_fst_720_);
lean_dec(v___y_718_);
v_val_724_ = lean_ctor_get(v_fst_720_, 0);
lean_inc(v_val_724_);
lean_dec_ref_known(v_fst_720_, 1);
v_tag_725_ = 0;
struct lean_results_1 _res = {v_val_724_, v_tag_725_};
return _res;
}
else
{
lean_object* v_snd_721_; lean_object* v___x_722_; uint8_t v_tag_723_; 
v_snd_721_ = lean_ctor_get(v___y_718_, 1);
lean_inc(v_snd_721_);
lean_dec(v___y_718_);
v___x_722_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_722_, 0, v_snd_721_);
v_tag_723_ = 0;
struct lean_results_1 _res = {v___x_722_, v_tag_723_};
return _res;
}
}
else
{
uint8_t v_tag_726_; 
v_tag_726_ = 1;
struct lean_results_1 _res = {v___y_718_, v_tag_726_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__4(lean_object* v_init_727_, lean_object* v_as_728_, size_t v_sz_729_, size_t v_i_730_, lean_object* v_b_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_){
_start:
{
uint8_t v___x_737_; 
v___x_737_ = lean_usize_dec_lt(v_i_730_, v_sz_729_);
if (v___x_737_ == 0)
{
uint8_t v_tag_738_; 
v_tag_738_ = 0;
struct lean_results_1 _res = {v_b_731_, v_tag_738_};
return _res;
}
else
{
lean_object* v_snd_739_; lean_object* v___x_741_; uint8_t v_isShared_742_; uint8_t v_isSharedCheck_761_; 
v_snd_739_ = lean_ctor_get(v_b_731_, 1);
v_isSharedCheck_761_ = !lean_is_exclusive(v_b_731_);
if (v_isSharedCheck_761_ == 0)
{
lean_object* v_unused_762_; 
v_unused_762_ = lean_ctor_get(v_b_731_, 0);
lean_dec(v_unused_762_);
v___x_741_ = v_b_731_;
v_isShared_742_ = v_isSharedCheck_761_;
goto v_resetjp_740_;
}
else
{
lean_inc(v_snd_739_);
lean_dec(v_b_731_);
v___x_741_ = lean_box(0);
v_isShared_742_ = v_isSharedCheck_761_;
goto v_resetjp_740_;
}
v_resetjp_740_:
{
lean_object* v___x_743_; lean_object* v_a_744_; lean_object* v___y_745_; uint8_t v___y_746_; 
v___x_743_ = lean_box(0);
v_a_744_ = lean_array_uget_borrowed(v_as_728_, v_i_730_);
lean_inc(v_snd_739_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2(v_init_727_, v_a_744_, v_snd_739_, v___y_732_, v___y_733_, v___y_734_, v___y_735_);
v___y_745_ = _res.v0;
v___y_746_ = _res.v1;
}
if (v___y_746_ == 0)
{
if (lean_obj_tag(v___y_745_) == 0)
{
lean_object* v___x_747_; lean_object* v___x_749_; 
v___x_747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_747_, 0, v___y_745_);
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 0, v___x_747_);
v___x_749_ = v___x_741_;
goto v_reusejp_748_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v___x_747_);
lean_ctor_set(v_reuseFailAlloc_751_, 1, v_snd_739_);
v___x_749_ = v_reuseFailAlloc_751_;
goto v_reusejp_748_;
}
v_reusejp_748_:
{
uint8_t v_tag_750_; 
v_tag_750_ = 0;
struct lean_results_1 _res = {v___x_749_, v_tag_750_};
return _res;
}
}
else
{
lean_object* v_a_752_; lean_object* v___x_754_; 
lean_dec(v_snd_739_);
v_a_752_ = lean_ctor_get(v___y_745_, 0);
lean_inc(v_a_752_);
lean_dec_ref_known(v___y_745_, 1);
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 1, v_a_752_);
lean_ctor_set(v___x_741_, 0, v___x_743_);
v___x_754_ = v___x_741_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v___x_743_);
lean_ctor_set(v_reuseFailAlloc_759_, 1, v_a_752_);
v___x_754_ = v_reuseFailAlloc_759_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
size_t v___x_755_; size_t v___x_756_; 
v___x_755_ = ((size_t)1ULL);
v___x_756_ = lean_usize_add(v_i_730_, v___x_755_);
v_i_730_ = v___x_756_;
v_b_731_ = v___x_754_;
goto _start;
}
}
}
else
{
uint8_t v_tag_760_; 
lean_del_object(v___x_741_);
lean_dec(v_snd_739_);
v_tag_760_ = 1;
struct lean_results_1 _res = {v___y_745_, v_tag_760_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__4___boxed(lean_object* v_init_763_, lean_object* v_as_764_, lean_object* v_sz_765_, lean_object* v_i_766_, lean_object* v_b_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_){
_start:
{
size_t v_sz_boxed_773_; size_t v_i_boxed_774_; lean_object* v_res_775_; 
v_sz_boxed_773_ = lean_unbox_usize(v_sz_765_);
lean_dec(v_sz_765_);
v_i_boxed_774_ = lean_unbox_usize(v_i_766_);
lean_dec(v_i_766_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__4(v_init_763_, v_as_764_, v_sz_boxed_773_, v_i_boxed_774_, v_b_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_);
v_res_775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_775_, 0, _res.v0);
}
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec(v___y_769_);
lean_dec_ref(v___y_768_);
lean_dec_ref(v_as_764_);
lean_dec_ref(v_init_763_);
return v_res_775_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2___boxed(lean_object* v_init_776_, lean_object* v_n_777_, lean_object* v_b_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_){
_start:
{
lean_object* v_res_784_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2(v_init_776_, v_n_777_, v_b_778_, v___y_779_, v___y_780_, v___y_781_, v___y_782_);
v_res_784_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_784_, 0, _res.v0);
}
lean_dec(v___y_782_);
lean_dec_ref(v___y_781_);
lean_dec(v___y_780_);
lean_dec_ref(v___y_779_);
lean_dec_ref(v_n_777_);
lean_dec_ref(v_init_776_);
return v_res_784_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3_spec__7___redArg(lean_object* v_as_785_, size_t v_sz_786_, size_t v_i_787_, lean_object* v_b_788_){
_start:
{
uint8_t v___x_790_; 
v___x_790_ = lean_usize_dec_lt(v_i_787_, v_sz_786_);
if (v___x_790_ == 0)
{
uint8_t v_tag_791_; 
v_tag_791_ = 0;
struct lean_results_1 _res = {v_b_788_, v_tag_791_};
return _res;
}
else
{
lean_object* v_snd_792_; lean_object* v___x_794_; uint8_t v_isShared_795_; uint8_t v_isSharedCheck_811_; 
v_snd_792_ = lean_ctor_get(v_b_788_, 1);
v_isSharedCheck_811_ = !lean_is_exclusive(v_b_788_);
if (v_isSharedCheck_811_ == 0)
{
lean_object* v_unused_812_; 
v_unused_812_ = lean_ctor_get(v_b_788_, 0);
lean_dec(v_unused_812_);
v___x_794_ = v_b_788_;
v_isShared_795_ = v_isSharedCheck_811_;
goto v_resetjp_793_;
}
else
{
lean_inc(v_snd_792_);
lean_dec(v_b_788_);
v___x_794_ = lean_box(0);
v_isShared_795_ = v_isSharedCheck_811_;
goto v_resetjp_793_;
}
v_resetjp_793_:
{
lean_object* v___x_796_; lean_object* v_a_798_; lean_object* v_a_806_; 
v___x_796_ = lean_box(0);
v_a_806_ = lean_array_uget_borrowed(v_as_785_, v_i_787_);
if (!lean_is_scalar(v_a_806_))
{
lean_object* v_val_807_; uint8_t v___x_808_; 
v_val_807_ = lean_ctor_get(v_a_806_, 0);
v___x_808_ = l_Lean_LocalDecl_isImplementationDetail(v_val_807_);
if (v___x_808_ == 0)
{
lean_object* v___x_809_; lean_object* v___x_810_; 
lean_inc(v_val_807_);
v___x_809_ = l_Lean_LocalDecl_toExpr(v_val_807_);
v___x_810_ = lean_array_push(v_snd_792_, v___x_809_);
v_a_798_ = v___x_810_;
goto v___jp_797_;
}
else
{
v_a_798_ = v_snd_792_;
goto v___jp_797_;
}
}
else
{
v_a_798_ = v_snd_792_;
goto v___jp_797_;
}
v___jp_797_:
{
lean_object* v___x_800_; 
if (v_isShared_795_ == 0)
{
lean_ctor_set(v___x_794_, 1, v_a_798_);
lean_ctor_set(v___x_794_, 0, v___x_796_);
v___x_800_ = v___x_794_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v___x_796_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v_a_798_);
v___x_800_ = v_reuseFailAlloc_805_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
size_t v___x_801_; size_t v___x_802_; 
v___x_801_ = ((size_t)1ULL);
v___x_802_ = lean_usize_add(v_i_787_, v___x_801_);
v_i_787_ = v___x_802_;
v_b_788_ = v___x_800_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3_spec__7___redArg___boxed(lean_object* v_as_813_, lean_object* v_sz_814_, lean_object* v_i_815_, lean_object* v_b_816_, lean_object* v___y_817_){
_start:
{
size_t v_sz_boxed_818_; size_t v_i_boxed_819_; lean_object* v_res_820_; 
v_sz_boxed_818_ = lean_unbox_usize(v_sz_814_);
lean_dec(v_sz_814_);
v_i_boxed_819_ = lean_unbox_usize(v_i_815_);
lean_dec(v_i_815_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3_spec__7___redArg(v_as_813_, v_sz_boxed_818_, v_i_boxed_819_, v_b_816_);
v_res_820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_820_, 0, _res.v0);
}
lean_dec_ref(v_as_813_);
return v_res_820_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3(lean_object* v_as_821_, size_t v_sz_822_, size_t v_i_823_, lean_object* v_b_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_){
_start:
{
uint8_t v___x_830_; 
v___x_830_ = lean_usize_dec_lt(v_i_823_, v_sz_822_);
if (v___x_830_ == 0)
{
uint8_t v_tag_831_; 
v_tag_831_ = 0;
struct lean_results_1 _res = {v_b_824_, v_tag_831_};
return _res;
}
else
{
lean_object* v_snd_832_; lean_object* v___x_834_; uint8_t v_isShared_835_; uint8_t v_isSharedCheck_851_; 
v_snd_832_ = lean_ctor_get(v_b_824_, 1);
v_isSharedCheck_851_ = !lean_is_exclusive(v_b_824_);
if (v_isSharedCheck_851_ == 0)
{
lean_object* v_unused_852_; 
v_unused_852_ = lean_ctor_get(v_b_824_, 0);
lean_dec(v_unused_852_);
v___x_834_ = v_b_824_;
v_isShared_835_ = v_isSharedCheck_851_;
goto v_resetjp_833_;
}
else
{
lean_inc(v_snd_832_);
lean_dec(v_b_824_);
v___x_834_ = lean_box(0);
v_isShared_835_ = v_isSharedCheck_851_;
goto v_resetjp_833_;
}
v_resetjp_833_:
{
lean_object* v___x_836_; lean_object* v_a_838_; lean_object* v_a_846_; 
v___x_836_ = lean_box(0);
v_a_846_ = lean_array_uget_borrowed(v_as_821_, v_i_823_);
if (!lean_is_scalar(v_a_846_))
{
lean_object* v_val_847_; uint8_t v___x_848_; 
v_val_847_ = lean_ctor_get(v_a_846_, 0);
v___x_848_ = l_Lean_LocalDecl_isImplementationDetail(v_val_847_);
if (v___x_848_ == 0)
{
lean_object* v___x_849_; lean_object* v___x_850_; 
lean_inc(v_val_847_);
v___x_849_ = l_Lean_LocalDecl_toExpr(v_val_847_);
v___x_850_ = lean_array_push(v_snd_832_, v___x_849_);
v_a_838_ = v___x_850_;
goto v___jp_837_;
}
else
{
v_a_838_ = v_snd_832_;
goto v___jp_837_;
}
}
else
{
v_a_838_ = v_snd_832_;
goto v___jp_837_;
}
v___jp_837_:
{
lean_object* v___x_840_; 
if (v_isShared_835_ == 0)
{
lean_ctor_set(v___x_834_, 1, v_a_838_);
lean_ctor_set(v___x_834_, 0, v___x_836_);
v___x_840_ = v___x_834_;
goto v_reusejp_839_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v___x_836_);
lean_ctor_set(v_reuseFailAlloc_845_, 1, v_a_838_);
v___x_840_ = v_reuseFailAlloc_845_;
goto v_reusejp_839_;
}
v_reusejp_839_:
{
size_t v___x_841_; size_t v___x_842_; 
v___x_841_ = ((size_t)1ULL);
v___x_842_ = lean_usize_add(v_i_823_, v___x_841_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3_spec__7___redArg(v_as_821_, v_sz_822_, v___x_842_, v___x_840_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3___boxed(lean_object* v_as_853_, lean_object* v_sz_854_, lean_object* v_i_855_, lean_object* v_b_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_){
_start:
{
size_t v_sz_boxed_862_; size_t v_i_boxed_863_; lean_object* v_res_864_; 
v_sz_boxed_862_ = lean_unbox_usize(v_sz_854_);
lean_dec(v_sz_854_);
v_i_boxed_863_ = lean_unbox_usize(v_i_855_);
lean_dec(v_i_855_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3(v_as_853_, v_sz_boxed_862_, v_i_boxed_863_, v_b_856_, v___y_857_, v___y_858_, v___y_859_, v___y_860_);
v_res_864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_864_, 0, _res.v0);
}
lean_dec(v___y_860_);
lean_dec_ref(v___y_859_);
lean_dec(v___y_858_);
lean_dec_ref(v___y_857_);
lean_dec_ref(v_as_853_);
return v_res_864_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1(lean_object* v_t_865_, lean_object* v_init_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_){
_start:
{
lean_object* v_root_872_; lean_object* v_tail_873_; lean_object* v___y_874_; uint8_t v___y_875_; 
v_root_872_ = lean_ctor_get(v_t_865_, 0);
v_tail_873_ = lean_ctor_get(v_t_865_, 1);
lean_inc_ref(v_init_866_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2(v_init_866_, v_root_872_, v_init_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_);
v___y_874_ = _res.v0;
v___y_875_ = _res.v1;
}
lean_dec_ref(v_init_866_);
if (v___y_875_ == 0)
{
if (lean_obj_tag(v___y_874_) == 0)
{
lean_object* v_a_876_; uint8_t v_tag_877_; 
v_a_876_ = lean_ctor_get(v___y_874_, 0);
lean_inc(v_a_876_);
lean_dec_ref_known(v___y_874_, 1);
v_tag_877_ = 0;
struct lean_results_1 _res = {v_a_876_, v_tag_877_};
return _res;
}
else
{
lean_object* v_a_878_; lean_object* v___x_879_; lean_object* v___x_880_; size_t v_sz_881_; size_t v___x_882_; lean_object* v___y_883_; uint8_t v___y_884_; 
v_a_878_ = lean_ctor_get(v___y_874_, 0);
lean_inc(v_a_878_);
lean_dec_ref_known(v___y_874_, 1);
v___x_879_ = lean_box(0);
v___x_880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_880_, 0, v___x_879_);
lean_ctor_set(v___x_880_, 1, v_a_878_);
v_sz_881_ = lean_array_size(v_tail_873_);
v___x_882_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3(v_tail_873_, v_sz_881_, v___x_882_, v___x_880_, v___y_867_, v___y_868_, v___y_869_, v___y_870_);
v___y_883_ = _res.v0;
v___y_884_ = _res.v1;
}
if (v___y_884_ == 0)
{
lean_object* v_fst_885_; 
v_fst_885_ = lean_ctor_get(v___y_883_, 0);
if (!lean_is_scalar(v_fst_885_))
{
lean_object* v_val_888_; uint8_t v_tag_889_; 
lean_inc_ref(v_fst_885_);
lean_dec(v___y_883_);
v_val_888_ = lean_ctor_get(v_fst_885_, 0);
lean_inc(v_val_888_);
lean_dec_ref_known(v_fst_885_, 1);
v_tag_889_ = 0;
struct lean_results_1 _res = {v_val_888_, v_tag_889_};
return _res;
}
else
{
lean_object* v_snd_886_; uint8_t v_tag_887_; 
v_snd_886_ = lean_ctor_get(v___y_883_, 1);
lean_inc(v_snd_886_);
lean_dec(v___y_883_);
v_tag_887_ = 0;
struct lean_results_1 _res = {v_snd_886_, v_tag_887_};
return _res;
}
}
else
{
uint8_t v_tag_890_; 
v_tag_890_ = 1;
struct lean_results_1 _res = {v___y_883_, v_tag_890_};
return _res;
}
}
}
else
{
uint8_t v_tag_891_; 
v_tag_891_ = 1;
struct lean_results_1 _res = {v___y_874_, v_tag_891_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1___boxed(lean_object* v_t_892_, lean_object* v_init_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_){
_start:
{
lean_object* v_res_899_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1(v_t_892_, v_init_893_, v___y_894_, v___y_895_, v___y_896_, v___y_897_);
v_res_899_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_899_, 0, _res.v0);
}
lean_dec(v___y_897_);
lean_dec_ref(v___y_896_);
lean_dec(v___y_895_);
lean_dec_ref(v___y_894_);
lean_dec_ref(v_t_892_);
return v_res_899_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1(lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_){
_start:
{
lean_object* v_lctx_907_; lean_object* v_decls_908_; lean_object* v_hs_909_; 
v_lctx_907_ = lean_ctor_get(v___y_902_, 2);
v_decls_908_ = lean_ctor_get(v_lctx_907_, 1);
v_hs_909_ = ((lean_object*)(l_Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1___closed__0));
return l_Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1(v_decls_908_, v_hs_909_, v___y_902_, v___y_903_, v___y_904_, v___y_905_);
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1___boxed(lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_){
_start:
{
lean_object* v_res_917_; 
{
struct lean_results_1 _res = l_Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1(v___y_912_, v___y_913_, v___y_914_, v___y_915_);
v_res_917_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_917_, 0, _res.v0);
}
lean_dec(v___y_915_);
lean_dec_ref(v___y_914_);
lean_dec(v___y_913_);
lean_dec_ref(v___y_912_);
return v_res_917_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_localHypotheses(lean_object* v_except_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_){
_start:
{
lean_object* v___y_926_; uint8_t v___y_927_; 
{
struct lean_results_1 _res = l_Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1(v_a_921_, v_a_922_, v_a_923_, v_a_924_);
v___y_926_ = _res.v0;
v___y_927_ = _res.v1;
}
if (v___y_927_ == 0)
{
lean_object* v___x_928_; size_t v_sz_929_; size_t v___x_930_; lean_object* v___y_931_; uint8_t v___y_932_; 
v___x_928_ = ((lean_object*)(l_Lean_Meta_Rewrites_localHypotheses___closed__0));
v_sz_929_ = lean_array_size(v___y_926_);
v___x_930_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_localHypotheses_spec__2(v_except_920_, v___y_926_, v_sz_929_, v___x_930_, v___x_928_, v_a_921_, v_a_922_, v_a_923_, v_a_924_);
v___y_931_ = _res.v0;
v___y_932_ = _res.v1;
}
lean_dec(v___y_926_);
struct lean_results_1 _res = {v___y_931_, v___y_932_};
return _res;
}
else
{
uint8_t v_tag_933_; 
v_tag_933_ = 1;
struct lean_results_1 _res = {v___y_926_, v_tag_933_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_localHypotheses___boxed(lean_object* v_except_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_){
_start:
{
lean_object* v_res_940_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_localHypotheses(v_except_934_, v_a_935_, v_a_936_, v_a_937_, v_a_938_);
v_res_940_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_940_, 0, _res.v0);
}
lean_dec(v_a_938_);
lean_dec_ref(v_a_937_);
lean_dec(v_a_936_);
lean_dec_ref(v_a_935_);
lean_dec(v_except_934_);
return v_res_940_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3_spec__7(lean_object* v_as_941_, size_t v_sz_942_, size_t v_i_943_, lean_object* v_b_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3_spec__7___redArg(v_as_941_, v_sz_942_, v_i_943_, v_b_944_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3_spec__7___boxed(lean_object* v_as_952_, lean_object* v_sz_953_, lean_object* v_i_954_, lean_object* v_b_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_){
_start:
{
size_t v_sz_boxed_961_; size_t v_i_boxed_962_; lean_object* v_res_963_; 
v_sz_boxed_961_ = lean_unbox_usize(v_sz_953_);
lean_dec(v_sz_953_);
v_i_boxed_962_ = lean_unbox_usize(v_i_954_);
lean_dec(v_i_954_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__3_spec__7(v_as_952_, v_sz_boxed_961_, v_i_boxed_962_, v_b_955_, v___y_956_, v___y_957_, v___y_958_, v___y_959_);
v_res_963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_963_, 0, _res.v0);
}
lean_dec(v___y_959_);
lean_dec_ref(v___y_958_);
lean_dec(v___y_957_);
lean_dec_ref(v___y_956_);
lean_dec_ref(v_as_952_);
return v_res_963_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5_spec__6(lean_object* v_as_964_, size_t v_sz_965_, size_t v_i_966_, lean_object* v_b_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5_spec__6___redArg(v_as_964_, v_sz_965_, v_i_966_, v_b_967_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5_spec__6___boxed(lean_object* v_as_975_, lean_object* v_sz_976_, lean_object* v_i_977_, lean_object* v_b_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_){
_start:
{
size_t v_sz_boxed_984_; size_t v_i_boxed_985_; lean_object* v_res_986_; 
v_sz_boxed_984_ = lean_unbox_usize(v_sz_976_);
lean_dec(v_sz_976_);
v_i_boxed_985_ = lean_unbox_usize(v_i_977_);
lean_dec(v_i_977_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_Meta_Rewrites_localHypotheses_spec__1_spec__1_spec__2_spec__5_spec__6(v_as_975_, v_sz_boxed_984_, v_i_boxed_985_, v_b_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_);
v_res_986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_986_, 0, _res.v0);
}
lean_dec(v___y_982_);
lean_dec_ref(v___y_981_);
lean_dec(v___y_980_);
lean_dec_ref(v___y_979_);
lean_dec_ref(v_as_975_);
return v_res_986_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_createModuleTreeRef(lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_){
_start:
{
lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; 
v___x_1017_ = ((lean_object*)(l_Lean_Meta_Rewrites_createModuleTreeRef___closed__0));
v___x_1018_ = ((lean_object*)(l_Lean_Meta_Rewrites_droppedKeys));
v___x_1019_ = lean_box(0);
return l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg(v___x_1017_, v___x_1018_, v___x_1019_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_createModuleTreeRef___boxed(lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_){
_start:
{
lean_object* v_res_1027_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_createModuleTreeRef(v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_);
v_res_1027_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1027_, 0, _res.v0);
}
lean_dec(v_a_1025_);
lean_dec_ref(v_a_1024_);
lean_dec(v_a_1023_);
lean_dec_ref(v_a_1022_);
return v_res_1027_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_1824551397____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1029_; lean_object* v___x_1030_; uint8_t v_tag_1031_; 
v___x_1029_ = lean_box(0);
v___x_1030_ = lean_st_mk_ref(v___x_1029_);
v_tag_1031_ = 0;
struct lean_results_1 _res = {v___x_1030_, v_tag_1031_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_1824551397____hygCtx___hyg_2____boxed(lean_object* v_a_1032_){
_start:
{
lean_object* v_res_1033_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_1824551397____hygCtx___hyg_2_();
v_res_1033_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1033_, 0, _res.v0);
}
return v_res_1033_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_constantsPerImportTask(void){
_start:
{
lean_object* v___x_1034_; 
v___x_1034_ = lean_unsigned_to_nat(6500u);
return v___x_1034_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_incPrio(lean_object* v_x_1035_, lean_object* v_x_1036_){
_start:
{
lean_object* v_snd_1037_; uint8_t v___x_1038_; 
v_snd_1037_ = lean_ctor_get(v_x_1036_, 1);
v___x_1038_ = lean_unbox(v_snd_1037_);
if (v___x_1038_ == 0)
{
lean_object* v_fst_1039_; lean_object* v___x_1041_; uint8_t v_isShared_1042_; uint8_t v_isSharedCheck_1051_; 
v_fst_1039_ = lean_ctor_get(v_x_1036_, 0);
v_isSharedCheck_1051_ = !lean_is_exclusive(v_x_1036_);
if (v_isSharedCheck_1051_ == 0)
{
lean_object* v_unused_1052_; 
v_unused_1052_ = lean_ctor_get(v_x_1036_, 1);
lean_dec(v_unused_1052_);
v___x_1041_ = v_x_1036_;
v_isShared_1042_ = v_isSharedCheck_1051_;
goto v_resetjp_1040_;
}
else
{
lean_inc(v_fst_1039_);
lean_dec(v_x_1036_);
v___x_1041_ = lean_box(0);
v_isShared_1042_ = v_isSharedCheck_1051_;
goto v_resetjp_1040_;
}
v_resetjp_1040_:
{
uint8_t v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1048_; 
v___x_1043_ = 0;
v___x_1044_ = lean_unsigned_to_nat(2u);
v___x_1045_ = lean_nat_mul(v___x_1044_, v_x_1035_);
lean_dec(v_x_1035_);
v___x_1046_ = lean_box(v___x_1043_);
if (v_isShared_1042_ == 0)
{
lean_ctor_set(v___x_1041_, 1, v___x_1045_);
lean_ctor_set(v___x_1041_, 0, v___x_1046_);
v___x_1048_ = v___x_1041_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v___x_1046_);
lean_ctor_set(v_reuseFailAlloc_1050_, 1, v___x_1045_);
v___x_1048_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
lean_object* v___x_1049_; 
v___x_1049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1049_, 0, v_fst_1039_);
lean_ctor_set(v___x_1049_, 1, v___x_1048_);
return v___x_1049_;
}
}
}
else
{
lean_object* v_fst_1053_; lean_object* v___x_1055_; uint8_t v_isShared_1056_; uint8_t v_isSharedCheck_1063_; 
v_fst_1053_ = lean_ctor_get(v_x_1036_, 0);
v_isSharedCheck_1063_ = !lean_is_exclusive(v_x_1036_);
if (v_isSharedCheck_1063_ == 0)
{
lean_object* v_unused_1064_; 
v_unused_1064_ = lean_ctor_get(v_x_1036_, 1);
lean_dec(v_unused_1064_);
v___x_1055_ = v_x_1036_;
v_isShared_1056_ = v_isSharedCheck_1063_;
goto v_resetjp_1054_;
}
else
{
lean_inc(v_fst_1053_);
lean_dec(v_x_1036_);
v___x_1055_ = lean_box(0);
v_isShared_1056_ = v_isSharedCheck_1063_;
goto v_resetjp_1054_;
}
v_resetjp_1054_:
{
uint8_t v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1060_; 
v___x_1057_ = 1;
v___x_1058_ = lean_box(v___x_1057_);
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 1, v_x_1035_);
lean_ctor_set(v___x_1055_, 0, v___x_1058_);
v___x_1060_ = v___x_1055_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1062_; 
v_reuseFailAlloc_1062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1062_, 0, v___x_1058_);
lean_ctor_set(v_reuseFailAlloc_1062_, 1, v_x_1035_);
v___x_1060_ = v_reuseFailAlloc_1062_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
lean_object* v___x_1061_; 
v___x_1061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1061_, 0, v_fst_1053_);
lean_ctor_set(v___x_1061_, 1, v___x_1060_);
return v___x_1061_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_rwFindDecls(lean_object* v_moduleRef_1066_, lean_object* v_ty_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_){
_start:
{
lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; 
v___x_1073_ = l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_ext;
v___x_1074_ = ((lean_object*)(l_Lean_Meta_Rewrites_createModuleTreeRef___closed__0));
v___x_1075_ = ((lean_object*)(l_Lean_Meta_Rewrites_droppedKeys));
v___x_1076_ = lean_unsigned_to_nat(6500u);
v___x_1077_ = lean_box(0);
v___x_1078_ = ((lean_object*)(l_Lean_Meta_Rewrites_rwFindDecls___closed__0));
return l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg(v_moduleRef_1066_, v___x_1073_, v___x_1074_, v___x_1075_, v___x_1076_, v___x_1077_, v___x_1078_, v_ty_1067_, v_a_1068_, v_a_1069_, v_a_1070_, v_a_1071_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_rwFindDecls___boxed(lean_object* v_moduleRef_1081_, lean_object* v_ty_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_){
_start:
{
lean_object* v_res_1088_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_rwFindDecls(v_moduleRef_1081_, v_ty_1082_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_);
v_res_1088_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1088_, 0, _res.v0);
}
lean_dec(v_a_1086_);
lean_dec_ref(v_a_1085_);
lean_dec(v_a_1084_);
lean_dec_ref(v_a_1083_);
return v_res_1088_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__0___redArg(lean_object* v_mctx_1089_, lean_object* v_x_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_){
_start:
{
lean_object* v___y_1096_; uint8_t v___y_1097_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMCtxImp(lean_box(0), v_mctx_1089_, v_x_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_);
v___y_1096_ = _res.v0;
v___y_1097_ = _res.v1;
}
if (v___y_1097_ == 0)
{
uint8_t v_tag_1098_; 
v_tag_1098_ = 0;
struct lean_results_1 _res = {v___y_1096_, v_tag_1098_};
return _res;
}
else
{
uint8_t v_tag_1099_; 
v_tag_1099_ = 1;
struct lean_results_1 _res = {v___y_1096_, v_tag_1099_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__0___redArg___boxed(lean_object* v_mctx_1100_, lean_object* v_x_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_){
_start:
{
lean_object* v_res_1107_; 
{
struct lean_results_1 _res = l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__0___redArg(v_mctx_1100_, v_x_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_);
v_res_1107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1107_, 0, _res.v0);
}
lean_dec(v___y_1105_);
lean_dec_ref(v___y_1104_);
lean_dec(v___y_1103_);
lean_dec_ref(v___y_1102_);
return v_res_1107_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__0(lean_object* v_00_u03b1_1108_, lean_object* v_mctx_1109_, lean_object* v_x_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_){
_start:
{
return l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__0___redArg(v_mctx_1109_, v_x_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__0___boxed(lean_object* v_00_u03b1_1118_, lean_object* v_mctx_1119_, lean_object* v_x_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_){
_start:
{
lean_object* v_res_1126_; 
{
struct lean_results_1 _res = l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__0(v_00_u03b1_1118_, v_mctx_1119_, v_x_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_);
v_res_1126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1126_, 0, _res.v0);
}
lean_dec(v___y_1124_);
lean_dec_ref(v___y_1123_);
lean_dec(v___y_1122_);
lean_dec_ref(v___y_1121_);
return v_res_1126_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutModifyingState___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__1___redArg(lean_object* v_x_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_){
_start:
{
lean_object* v___y_1133_; uint8_t v___y_1134_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_1129_, v___y_1131_);
v___y_1133_ = _res.v0;
v___y_1134_ = _res.v1;
}
if (v___y_1134_ == 0)
{
lean_object* v_r_1135_; 
lean_inc(v___y_1131_);
lean_inc_ref(v___y_1130_);
lean_inc(v___y_1129_);
lean_inc_ref(v___y_1128_);
v_r_1135_ = lean_apply_5(v_x_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_, lean_box(0));
if (lean_ptr_tag(v_r_1135_) == 0)
{
lean_object* v_a_1136_; lean_object* v___y_1137_; uint8_t v___y_1138_; 
v_a_1136_ = lean_ctor_get(v_r_1135_, 0);
lean_inc(v_a_1136_);
lean_dec_ref_known(v_r_1135_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_1133_, v___y_1129_, v___y_1131_);
v___y_1137_ = _res.v0;
v___y_1138_ = _res.v1;
}
if (v___y_1138_ == 0)
{
uint8_t v_tag_1139_; 
lean_dec(v___y_1137_);
v_tag_1139_ = 0;
struct lean_results_1 _res = {v_a_1136_, v_tag_1139_};
return _res;
}
else
{
uint8_t v_tag_1140_; 
lean_dec(v_a_1136_);
v_tag_1140_ = 1;
struct lean_results_1 _res = {v___y_1137_, v_tag_1140_};
return _res;
}
}
else
{
lean_object* v_a_1141_; lean_object* v___y_1142_; uint8_t v___y_1143_; 
v_a_1141_ = lean_ctor_get(v_r_1135_, 0);
lean_inc(v_a_1141_);
lean_dec_ref_known(v_r_1135_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_1133_, v___y_1129_, v___y_1131_);
v___y_1142_ = _res.v0;
v___y_1143_ = _res.v1;
}
if (v___y_1143_ == 0)
{
uint8_t v_tag_1144_; 
lean_dec(v___y_1142_);
v_tag_1144_ = 1;
struct lean_results_1 _res = {v_a_1141_, v_tag_1144_};
return _res;
}
else
{
uint8_t v_tag_1145_; 
lean_dec(v_a_1141_);
v_tag_1145_ = 1;
struct lean_results_1 _res = {v___y_1142_, v_tag_1145_};
return _res;
}
}
}
else
{
uint8_t v_tag_1146_; 
lean_dec_ref(v_x_1127_);
v_tag_1146_ = 1;
struct lean_results_1 _res = {v___y_1133_, v_tag_1146_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingState___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__1___redArg___boxed(lean_object* v_x_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_){
_start:
{
lean_object* v_res_1153_; 
{
struct lean_results_1 _res = l_Lean_withoutModifyingState___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__1___redArg(v_x_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_);
v_res_1153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1153_, 0, _res.v0);
}
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
return v_res_1153_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutModifyingState___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__1(lean_object* v_00_u03b1_1154_, lean_object* v_x_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_){
_start:
{
return l_Lean_withoutModifyingState___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__1___redArg(v_x_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingState___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__1___boxed(lean_object* v_00_u03b1_1163_, lean_object* v_x_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_){
_start:
{
lean_object* v_res_1170_; 
{
struct lean_results_1 _res = l_Lean_withoutModifyingState___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__1(v_00_u03b1_1163_, v_x_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_);
v_res_1170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1170_, 0, _res.v0);
}
lean_dec(v___y_1168_);
lean_dec_ref(v___y_1167_);
lean_dec(v___y_1166_);
lean_dec_ref(v___y_1165_);
return v_res_1170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_dischargableWithRfl_x3f___lam__0(lean_object* v___x_1171_, uint8_t v___x_1172_, lean_object* v___x_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_){
_start:
{
lean_object* v___y_1179_; uint8_t v___y_1180_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_1171_, v___x_1172_, v___x_1173_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_);
v___y_1179_ = _res.v0;
v___y_1180_ = _res.v1;
}
if (v___y_1180_ == 0)
{
lean_object* v___x_1181_; uint8_t v_transparency_1182_; lean_object* v___x_1183_; uint8_t v___x_1184_; lean_object* v___y_1186_; uint8_t v___x_1191_; uint8_t v___x_1192_; 
v___x_1181_ = l_Lean_Meta_Context_config(v___y_1174_);
v_transparency_1182_ = lean_ctor_get_uint8(v___x_1181_, 9);
lean_dec_ref(v___x_1181_);
v___x_1183_ = l_Lean_Expr_mvarId_x21(v___y_1179_);
lean_dec(v___y_1179_);
v___x_1184_ = 1;
v___x_1191_ = 2;
v___x_1192_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1182_, v___x_1191_);
if (v___x_1192_ == 0)
{
lean_object* v_keyedConfig_1193_; uint8_t v_trackZetaDelta_1194_; lean_object* v_zetaDeltaSet_1195_; lean_object* v_lctx_1196_; lean_object* v_localInstances_1197_; lean_object* v_defEqCtx_x3f_1198_; lean_object* v_synthPendingDepth_1199_; lean_object* v_customCanUnfoldPredicate_x3f_1200_; uint8_t v_univApprox_1201_; uint8_t v_inTypeClassResolution_1202_; uint8_t v_cacheInferType_1203_; lean_object* v___x_1205_; uint8_t v_isShared_1206_; uint8_t v_isSharedCheck_1212_; 
v_keyedConfig_1193_ = lean_ctor_get(v___y_1174_, 0);
v_trackZetaDelta_1194_ = lean_ctor_get_uint8(v___y_1174_, sizeof(void*)*7);
v_zetaDeltaSet_1195_ = lean_ctor_get(v___y_1174_, 1);
v_lctx_1196_ = lean_ctor_get(v___y_1174_, 2);
v_localInstances_1197_ = lean_ctor_get(v___y_1174_, 3);
v_defEqCtx_x3f_1198_ = lean_ctor_get(v___y_1174_, 4);
v_synthPendingDepth_1199_ = lean_ctor_get(v___y_1174_, 5);
v_customCanUnfoldPredicate_x3f_1200_ = lean_ctor_get(v___y_1174_, 6);
v_univApprox_1201_ = lean_ctor_get_uint8(v___y_1174_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1202_ = lean_ctor_get_uint8(v___y_1174_, sizeof(void*)*7 + 2);
v_cacheInferType_1203_ = lean_ctor_get_uint8(v___y_1174_, sizeof(void*)*7 + 3);
v_isSharedCheck_1212_ = !lean_is_exclusive(v___y_1174_);
if (v_isSharedCheck_1212_ == 0)
{
v___x_1205_ = v___y_1174_;
v_isShared_1206_ = v_isSharedCheck_1212_;
goto v_resetjp_1204_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_1200_);
lean_inc(v_synthPendingDepth_1199_);
lean_inc(v_defEqCtx_x3f_1198_);
lean_inc(v_localInstances_1197_);
lean_inc(v_lctx_1196_);
lean_inc(v_zetaDeltaSet_1195_);
lean_inc(v_keyedConfig_1193_);
lean_dec(v___y_1174_);
v___x_1205_ = lean_box(0);
v_isShared_1206_ = v_isSharedCheck_1212_;
goto v_resetjp_1204_;
}
v_resetjp_1204_:
{
lean_object* v___x_1207_; lean_object* v___x_1209_; 
v___x_1207_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1191_, v_keyedConfig_1193_);
if (v_isShared_1206_ == 0)
{
lean_ctor_set(v___x_1205_, 0, v___x_1207_);
v___x_1209_ = v___x_1205_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v___x_1207_);
lean_ctor_set(v_reuseFailAlloc_1211_, 1, v_zetaDeltaSet_1195_);
lean_ctor_set(v_reuseFailAlloc_1211_, 2, v_lctx_1196_);
lean_ctor_set(v_reuseFailAlloc_1211_, 3, v_localInstances_1197_);
lean_ctor_set(v_reuseFailAlloc_1211_, 4, v_defEqCtx_x3f_1198_);
lean_ctor_set(v_reuseFailAlloc_1211_, 5, v_synthPendingDepth_1199_);
lean_ctor_set(v_reuseFailAlloc_1211_, 6, v_customCanUnfoldPredicate_x3f_1200_);
lean_ctor_set_uint8(v_reuseFailAlloc_1211_, sizeof(void*)*7, v_trackZetaDelta_1194_);
lean_ctor_set_uint8(v_reuseFailAlloc_1211_, sizeof(void*)*7 + 1, v_univApprox_1201_);
lean_ctor_set_uint8(v_reuseFailAlloc_1211_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1202_);
lean_ctor_set_uint8(v_reuseFailAlloc_1211_, sizeof(void*)*7 + 3, v_cacheInferType_1203_);
v___x_1209_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
lean_object* v___x_1210_; 
{
struct lean_results_1 _res = l_Lean_MVarId_refl(v___x_1183_, v___x_1184_, v___x_1209_, v___y_1175_, v___y_1176_, v___y_1177_);
v___x_1210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1210_, 0, _res.v0);
}
lean_dec_ref(v___x_1209_);
v___y_1186_ = v___x_1210_;
goto v___jp_1185_;
}
}
}
else
{
lean_object* v___x_1213_; 
{
struct lean_results_1 _res = l_Lean_MVarId_refl(v___x_1183_, v___x_1184_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_);
v___x_1213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1213_, 0, _res.v0);
}
lean_dec_ref(v___y_1174_);
v___y_1186_ = v___x_1213_;
goto v___jp_1185_;
}
v___jp_1185_:
{
if (lean_ptr_tag(v___y_1186_) == 0)
{
uint8_t v_tag_1187_; lean_object* v___x_1188_; 
lean_dec_ref_known(v___y_1186_, 1);
v_tag_1187_ = 0;
v___x_1188_ = lean_box(v___x_1184_);
struct lean_results_1 _res = {v___x_1188_, v_tag_1187_};
return _res;
}
else
{
lean_object* v_a_1189_; uint8_t v_tag_1190_; 
v_a_1189_ = lean_ctor_get(v___y_1186_, 0);
lean_inc(v_a_1189_);
lean_dec_ref_known(v___y_1186_, 1);
v_tag_1190_ = 1;
struct lean_results_1 _res = {v_a_1189_, v_tag_1190_};
return _res;
}
}
}
else
{
uint8_t v_tag_1214_; 
lean_dec_ref(v___y_1174_);
v_tag_1214_ = 1;
struct lean_results_1 _res = {v___y_1179_, v_tag_1214_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_dischargableWithRfl_x3f___lam__0___boxed(lean_object* v___x_1215_, lean_object* v___x_1216_, lean_object* v___x_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_){
_start:
{
uint8_t v___x_1679__boxed_1223_; lean_object* v_res_1224_; 
v___x_1679__boxed_1223_ = lean_unbox(v___x_1216_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_dischargableWithRfl_x3f___lam__0(v___x_1215_, v___x_1679__boxed_1223_, v___x_1217_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_);
v_res_1224_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1224_, 0, _res.v0);
}
lean_dec(v___y_1221_);
lean_dec_ref(v___y_1220_);
lean_dec(v___y_1219_);
return v_res_1224_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_dischargableWithRfl_x3f(lean_object* v_mctx_1225_, lean_object* v_e_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_){
_start:
{
lean_object* v___x_1232_; uint8_t v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___f_1236_; lean_object* v___x_1237_; lean_object* v___y_1238_; uint8_t v___y_1239_; 
v___x_1232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1232_, 0, v_e_1226_);
v___x_1233_ = 0;
v___x_1234_ = lean_box(0);
v___x_1235_ = lean_box(v___x_1233_);
v___f_1236_ = lean_alloc_closure((void*)(l_Lean_Meta_Rewrites_dischargableWithRfl_x3f___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1236_, 0, v___x_1232_);
lean_closure_set(v___f_1236_, 1, v___x_1235_);
lean_closure_set(v___f_1236_, 2, v___x_1234_);
v___x_1237_ = lean_alloc_closure((void*)(l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__0___boxed), 8, 3);
lean_closure_set(v___x_1237_, 0, lean_box(0));
lean_closure_set(v___x_1237_, 1, v_mctx_1225_);
lean_closure_set(v___x_1237_, 2, v___f_1236_);
{
struct lean_results_1 _res = l_Lean_withoutModifyingState___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__1___redArg(v___x_1237_, v_a_1227_, v_a_1228_, v_a_1229_, v_a_1230_);
v___y_1238_ = _res.v0;
v___y_1239_ = _res.v1;
}
if (v___y_1239_ == 0)
{
struct lean_results_1 _res = {v___y_1238_, v___y_1239_};
return _res;
}
else
{
uint8_t v___x_1240_; 
v___x_1240_ = l_Lean_Exception_isInterrupt(v___y_1238_);
if (v___x_1240_ == 0)
{
uint8_t v___x_1241_; 
lean_inc(v___y_1238_);
v___x_1241_ = l_Lean_Exception_isRuntime(v___y_1238_);
if (v___x_1241_ == 0)
{
uint8_t v_tag_1242_; lean_object* v___x_1243_; 
lean_dec(v___y_1238_);
v_tag_1242_ = 0;
v___x_1243_ = lean_box(v___x_1241_);
struct lean_results_1 _res = {v___x_1243_, v_tag_1242_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1238_, v___y_1239_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1238_, v___y_1239_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_dischargableWithRfl_x3f___boxed(lean_object* v_mctx_1244_, lean_object* v_e_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_){
_start:
{
lean_object* v_res_1251_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_dischargableWithRfl_x3f(v_mctx_1244_, v_e_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_);
v_res_1251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1251_, 0, _res.v0);
}
lean_dec(v_a_1249_);
lean_dec_ref(v_a_1248_);
lean_dec(v_a_1247_);
lean_dec_ref(v_a_1246_);
return v_res_1251_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_RewriteResult_ppResult(lean_object* v_r_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_){
_start:
{
lean_object* v_result_1258_; lean_object* v_eNew_1259_; lean_object* v___y_1260_; uint8_t v___y_1261_; 
v_result_1258_ = lean_ctor_get(v_r_1252_, 2);
lean_inc_ref(v_result_1258_);
lean_dec_ref(v_r_1252_);
v_eNew_1259_ = lean_ctor_get(v_result_1258_, 0);
lean_inc_ref(v_eNew_1259_);
lean_dec_ref(v_result_1258_);
{
struct lean_results_1 _res = l_Lean_Meta_ppExpr(v_eNew_1259_, v_a_1253_, v_a_1254_, v_a_1255_, v_a_1256_);
v___y_1260_ = _res.v0;
v___y_1261_ = _res.v1;
}
if (v___y_1261_ == 0)
{
lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; uint8_t v_tag_1265_; 
v___x_1262_ = l_Std_Format_defWidth;
v___x_1263_ = lean_unsigned_to_nat(0u);
v___x_1264_ = l_Std_Format_pretty(v___y_1260_, v___x_1262_, v___x_1263_, v___x_1263_);
v_tag_1265_ = 0;
struct lean_results_1 _res = {v___x_1264_, v_tag_1265_};
return _res;
}
else
{
uint8_t v_tag_1266_; 
v_tag_1266_ = 1;
struct lean_results_1 _res = {v___y_1260_, v_tag_1266_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_RewriteResult_ppResult___boxed(lean_object* v_r_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_){
_start:
{
lean_object* v_res_1273_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_RewriteResult_ppResult(v_r_1267_, v_a_1268_, v_a_1269_, v_a_1270_, v_a_1271_);
v_res_1273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1273_, 0, _res.v0);
}
lean_dec(v_a_1271_);
lean_dec_ref(v_a_1270_);
lean_dec(v_a_1269_);
lean_dec_ref(v_a_1268_);
return v_res_1273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_ctorIdx___impl(uint8_t v_x_1274_){
_start:
{
lean_object* v___x_1275_; lean_object* v___x_1276_; 
v___x_1275_ = lean_box(v_x_1274_);
v___x_1276_ = lean_obj_tag_nat(v___x_1275_);
lean_dec(v___x_1275_);
return v___x_1276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_ctorIdx___impl___boxed(lean_object* v_x_1277_){
_start:
{
uint8_t v_x_4__boxed_1278_; lean_object* v_res_1279_; 
v_x_4__boxed_1278_ = lean_unbox(v_x_1277_);
v_res_1279_ = l_Lean_Meta_Rewrites_SideConditions_ctorIdx___impl(v_x_4__boxed_1278_);
return v_res_1279_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_ctorElim___redArg(lean_object* v_k_1280_){
_start:
{
lean_inc(v_k_1280_);
return v_k_1280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_ctorElim___redArg___boxed(lean_object* v_k_1281_){
_start:
{
lean_object* v_res_1282_; 
v_res_1282_ = l_Lean_Meta_Rewrites_SideConditions_ctorElim___redArg(v_k_1281_);
lean_dec(v_k_1281_);
return v_res_1282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_ctorElim(lean_object* v_motive_1283_, lean_object* v_ctorIdx_1284_, uint8_t v_t_1285_, lean_object* v_h_1286_, lean_object* v_k_1287_){
_start:
{
lean_inc(v_k_1287_);
return v_k_1287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_ctorElim___boxed(lean_object* v_motive_1288_, lean_object* v_ctorIdx_1289_, lean_object* v_t_1290_, lean_object* v_h_1291_, lean_object* v_k_1292_){
_start:
{
uint8_t v_t_boxed_1293_; lean_object* v_res_1294_; 
v_t_boxed_1293_ = lean_unbox(v_t_1290_);
v_res_1294_ = l_Lean_Meta_Rewrites_SideConditions_ctorElim(v_motive_1288_, v_ctorIdx_1289_, v_t_boxed_1293_, v_h_1291_, v_k_1292_);
lean_dec(v_k_1292_);
lean_dec(v_ctorIdx_1289_);
return v_res_1294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_none_elim___redArg(lean_object* v_none_1295_){
_start:
{
lean_inc(v_none_1295_);
return v_none_1295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_none_elim___redArg___boxed(lean_object* v_none_1296_){
_start:
{
lean_object* v_res_1297_; 
v_res_1297_ = l_Lean_Meta_Rewrites_SideConditions_none_elim___redArg(v_none_1296_);
lean_dec(v_none_1296_);
return v_res_1297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_none_elim(lean_object* v_motive_1298_, uint8_t v_t_1299_, lean_object* v_h_1300_, lean_object* v_none_1301_){
_start:
{
lean_inc(v_none_1301_);
return v_none_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_none_elim___boxed(lean_object* v_motive_1302_, lean_object* v_t_1303_, lean_object* v_h_1304_, lean_object* v_none_1305_){
_start:
{
uint8_t v_t_boxed_1306_; lean_object* v_res_1307_; 
v_t_boxed_1306_ = lean_unbox(v_t_1303_);
v_res_1307_ = l_Lean_Meta_Rewrites_SideConditions_none_elim(v_motive_1302_, v_t_boxed_1306_, v_h_1304_, v_none_1305_);
lean_dec(v_none_1305_);
return v_res_1307_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_assumption_elim___redArg(lean_object* v_assumption_1308_){
_start:
{
lean_inc(v_assumption_1308_);
return v_assumption_1308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_assumption_elim___redArg___boxed(lean_object* v_assumption_1309_){
_start:
{
lean_object* v_res_1310_; 
v_res_1310_ = l_Lean_Meta_Rewrites_SideConditions_assumption_elim___redArg(v_assumption_1309_);
lean_dec(v_assumption_1309_);
return v_res_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_assumption_elim(lean_object* v_motive_1311_, uint8_t v_t_1312_, lean_object* v_h_1313_, lean_object* v_assumption_1314_){
_start:
{
lean_inc(v_assumption_1314_);
return v_assumption_1314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_assumption_elim___boxed(lean_object* v_motive_1315_, lean_object* v_t_1316_, lean_object* v_h_1317_, lean_object* v_assumption_1318_){
_start:
{
uint8_t v_t_boxed_1319_; lean_object* v_res_1320_; 
v_t_boxed_1319_ = lean_unbox(v_t_1316_);
v_res_1320_ = l_Lean_Meta_Rewrites_SideConditions_assumption_elim(v_motive_1315_, v_t_boxed_1319_, v_h_1317_, v_assumption_1318_);
lean_dec(v_assumption_1318_);
return v_res_1320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_solveByElim_elim___redArg(lean_object* v_solveByElim_1321_){
_start:
{
lean_inc(v_solveByElim_1321_);
return v_solveByElim_1321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_solveByElim_elim___redArg___boxed(lean_object* v_solveByElim_1322_){
_start:
{
lean_object* v_res_1323_; 
v_res_1323_ = l_Lean_Meta_Rewrites_SideConditions_solveByElim_elim___redArg(v_solveByElim_1322_);
lean_dec(v_solveByElim_1322_);
return v_res_1323_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_solveByElim_elim(lean_object* v_motive_1324_, uint8_t v_t_1325_, lean_object* v_h_1326_, lean_object* v_solveByElim_1327_){
_start:
{
lean_inc(v_solveByElim_1327_);
return v_solveByElim_1327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_SideConditions_solveByElim_elim___boxed(lean_object* v_motive_1328_, lean_object* v_t_1329_, lean_object* v_h_1330_, lean_object* v_solveByElim_1331_){
_start:
{
uint8_t v_t_boxed_1332_; lean_object* v_res_1333_; 
v_t_boxed_1332_ = lean_unbox(v_t_1329_);
v_res_1333_ = l_Lean_Meta_Rewrites_SideConditions_solveByElim_elim(v_motive_1328_, v_t_boxed_1332_, v_h_1330_, v_solveByElim_1331_);
lean_dec(v_solveByElim_1331_);
return v_res_1333_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_solveByElim___lam__0(lean_object* v_x_1334_, lean_object* v_x_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_){
_start:
{
lean_object* v___x_1341_; uint8_t v_tag_1342_; 
v___x_1341_ = lean_box(0);
v_tag_1342_ = 0;
struct lean_results_1 _res = {v___x_1341_, v_tag_1342_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_solveByElim___lam__0___boxed(lean_object* v_x_1343_, lean_object* v_x_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_){
_start:
{
lean_object* v_res_1350_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_solveByElim___lam__0(v_x_1343_, v_x_1344_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_);
v_res_1350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1350_, 0, _res.v0);
}
lean_dec(v___y_1348_);
lean_dec_ref(v___y_1347_);
lean_dec(v___y_1346_);
lean_dec_ref(v___y_1345_);
lean_dec(v_x_1344_);
lean_dec(v_x_1343_);
return v_res_1350_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_solveByElim___lam__1(lean_object* v_x_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_){
_start:
{
uint8_t v___x_1357_; uint8_t v_tag_1358_; lean_object* v___x_1359_; 
v___x_1357_ = 0;
v_tag_1358_ = 0;
v___x_1359_ = lean_box(v___x_1357_);
struct lean_results_1 _res = {v___x_1359_, v_tag_1358_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_solveByElim___lam__1___boxed(lean_object* v_x_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_){
_start:
{
lean_object* v_res_1366_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_solveByElim___lam__1(v_x_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_);
v_res_1366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1366_, 0, _res.v0);
}
lean_dec(v___y_1364_);
lean_dec_ref(v___y_1363_);
lean_dec(v___y_1362_);
lean_dec_ref(v___y_1361_);
lean_dec(v_x_1360_);
return v_res_1366_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0_spec__0(lean_object* v_msgData_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_){
_start:
{
lean_object* v___x_1373_; lean_object* v_env_1374_; uint8_t v___x_1375_; lean_object* v_env_1376_; lean_object* v___x_1377_; lean_object* v_toCold_1378_; lean_object* v_mctx_1379_; lean_object* v_lctx_1380_; lean_object* v_options_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; uint8_t v_tag_1384_; 
v___x_1373_ = lean_st_ref_get(v___y_1371_);
v_env_1374_ = lean_ctor_get(v___x_1373_, 0);
lean_inc_ref(v_env_1374_);
lean_dec(v___x_1373_);
v___x_1375_ = 0;
v_env_1376_ = l_Lean_Environment_setRecordingDeps(v_env_1374_, v___x_1375_);
v___x_1377_ = lean_st_ref_get(v___y_1369_);
v_toCold_1378_ = lean_ctor_get(v___y_1370_, 0);
v_mctx_1379_ = lean_ctor_get(v___x_1377_, 0);
lean_inc_ref(v_mctx_1379_);
lean_dec(v___x_1377_);
v_lctx_1380_ = lean_ctor_get(v___y_1368_, 2);
v_options_1381_ = lean_ctor_get(v_toCold_1378_, 2);
lean_inc_ref(v_options_1381_);
lean_inc_ref(v_lctx_1380_);
v___x_1382_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1382_, 0, v_env_1376_);
lean_ctor_set(v___x_1382_, 1, v_mctx_1379_);
lean_ctor_set(v___x_1382_, 2, v_lctx_1380_);
lean_ctor_set(v___x_1382_, 3, v_options_1381_);
v___x_1383_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1383_, 0, v___x_1382_);
lean_ctor_set(v___x_1383_, 1, v_msgData_1367_);
v_tag_1384_ = 0;
struct lean_results_1 _res = {v___x_1383_, v_tag_1384_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0_spec__0___boxed(lean_object* v_msgData_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_){
_start:
{
lean_object* v_res_1391_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0_spec__0(v_msgData_1385_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_);
v_res_1391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1391_, 0, _res.v0);
}
lean_dec(v___y_1389_);
lean_dec_ref(v___y_1388_);
lean_dec(v___y_1387_);
lean_dec_ref(v___y_1386_);
return v_res_1391_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0___redArg(lean_object* v_msg_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_){
_start:
{
lean_object* v_ref_1398_; lean_object* v___y_1399_; uint8_t v___y_1400_; lean_object* v___x_1401_; uint8_t v_tag_1402_; 
v_ref_1398_ = lean_ctor_get(v___y_1395_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0_spec__0(v_msg_1392_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_);
v___y_1399_ = _res.v0;
v___y_1400_ = _res.v1;
}
lean_inc(v_ref_1398_);
v___x_1401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1401_, 0, v_ref_1398_);
lean_ctor_set(v___x_1401_, 1, v___y_1399_);
v_tag_1402_ = 1;
struct lean_results_1 _res = {v___x_1401_, v_tag_1402_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0___redArg___boxed(lean_object* v_msg_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_){
_start:
{
lean_object* v_res_1409_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0___redArg(v_msg_1403_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_);
v_res_1409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1409_, 0, _res.v0);
}
lean_dec(v___y_1407_);
lean_dec_ref(v___y_1406_);
lean_dec(v___y_1405_);
lean_dec_ref(v___y_1404_);
return v_res_1409_;
}
}
static lean_object* _init_l_Lean_Meta_Rewrites_solveByElim___lam__2___closed__1(void){
_start:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; 
v___x_1411_ = ((lean_object*)(l_Lean_Meta_Rewrites_solveByElim___lam__2___closed__0));
v___x_1412_ = l_Lean_stringToMessageData(v___x_1411_);
return v___x_1412_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_solveByElim___lam__2(lean_object* v_x_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
lean_object* v___x_1419_; 
v___x_1419_ = lean_obj_once(&l_Lean_Meta_Rewrites_solveByElim___lam__2___closed__1, &l_Lean_Meta_Rewrites_solveByElim___lam__2___closed__1_once, _init_l_Lean_Meta_Rewrites_solveByElim___lam__2___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0___redArg(v___x_1419_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_solveByElim___lam__2___boxed(lean_object* v_x_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_){
_start:
{
lean_object* v_res_1428_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_solveByElim___lam__2(v_x_1422_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_);
v_res_1428_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1428_, 0, _res.v0);
}
lean_dec(v___y_1426_);
lean_dec_ref(v___y_1425_);
lean_dec(v___y_1424_);
lean_dec_ref(v___y_1423_);
lean_dec(v_x_1422_);
return v_res_1428_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_solveByElim(lean_object* v_goals_1438_, lean_object* v_depth_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_, lean_object* v_a_1443_){
_start:
{
lean_object* v___f_1445_; lean_object* v___f_1446_; lean_object* v___f_1447_; uint8_t v___x_1448_; lean_object* v___x_1449_; uint8_t v___x_1450_; lean_object* v___x_1451_; uint8_t v___x_1452_; lean_object* v___x_1453_; lean_object* v_cfg_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___y_1457_; uint8_t v___y_1458_; 
v___f_1445_ = ((lean_object*)(l_Lean_Meta_Rewrites_solveByElim___closed__0));
v___f_1446_ = ((lean_object*)(l_Lean_Meta_Rewrites_solveByElim___closed__1));
v___f_1447_ = ((lean_object*)(l_Lean_Meta_Rewrites_solveByElim___closed__2));
v___x_1448_ = 0;
v___x_1449_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_1449_, 0, v_depth_1439_);
lean_ctor_set(v___x_1449_, 1, v___f_1445_);
lean_ctor_set(v___x_1449_, 2, v___f_1446_);
lean_ctor_set(v___x_1449_, 3, v___f_1447_);
lean_ctor_set_uint8(v___x_1449_, sizeof(void*)*4, v___x_1448_);
v___x_1450_ = 1;
v___x_1451_ = ((lean_object*)(l_Lean_Meta_Rewrites_solveByElim___closed__3));
v___x_1452_ = 1;
v___x_1453_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_1453_, 0, v___x_1449_);
lean_ctor_set(v___x_1453_, 1, v___x_1451_);
lean_ctor_set_uint8(v___x_1453_, sizeof(void*)*2, v___x_1452_);
lean_ctor_set_uint8(v___x_1453_, sizeof(void*)*2 + 1, v___x_1450_);
lean_ctor_set_uint8(v___x_1453_, sizeof(void*)*2 + 2, v___x_1448_);
v_cfg_1454_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v_cfg_1454_, 0, v___x_1453_);
lean_ctor_set_uint8(v_cfg_1454_, sizeof(void*)*1, v___x_1450_);
lean_ctor_set_uint8(v_cfg_1454_, sizeof(void*)*1 + 1, v___x_1450_);
lean_ctor_set_uint8(v_cfg_1454_, sizeof(void*)*1 + 2, v___x_1450_);
lean_ctor_set_uint8(v_cfg_1454_, sizeof(void*)*1 + 3, v___x_1448_);
v___x_1455_ = lean_box(0);
v___x_1456_ = ((lean_object*)(l_Lean_Meta_Rewrites_solveByElim___closed__4));
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_mkAssumptionSet(v___x_1448_, v___x_1448_, v___x_1455_, v___x_1455_, v___x_1456_, v_a_1440_, v_a_1441_, v_a_1442_, v_a_1443_);
v___y_1457_ = _res.v0;
v___y_1458_ = _res.v1;
}
if (v___y_1458_ == 0)
{
lean_object* v_fst_1459_; lean_object* v_snd_1460_; lean_object* v___y_1461_; uint8_t v___y_1462_; 
v_fst_1459_ = lean_ctor_get(v___y_1457_, 0);
lean_inc(v_fst_1459_);
v_snd_1460_ = lean_ctor_get(v___y_1457_, 1);
lean_inc(v_snd_1460_);
lean_dec(v___y_1457_);
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_solveByElim(v_cfg_1454_, v_fst_1459_, v_snd_1460_, v_goals_1438_, v_a_1440_, v_a_1441_, v_a_1442_, v_a_1443_);
v___y_1461_ = _res.v0;
v___y_1462_ = _res.v1;
}
if (v___y_1462_ == 0)
{
if (lean_obj_tag(v___y_1461_) == 0)
{
lean_object* v___x_1463_; uint8_t v_tag_1464_; 
v___x_1463_ = lean_box(0);
v_tag_1464_ = 0;
struct lean_results_1 _res = {v___x_1463_, v_tag_1464_};
return _res;
}
else
{
lean_object* v___x_1465_; 
lean_dec(v___y_1461_);
v___x_1465_ = lean_obj_once(&l_Lean_Meta_Rewrites_solveByElim___lam__2___closed__1, &l_Lean_Meta_Rewrites_solveByElim___lam__2___closed__1_once, _init_l_Lean_Meta_Rewrites_solveByElim___lam__2___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0___redArg(v___x_1465_, v_a_1440_, v_a_1441_, v_a_1442_, v_a_1443_);
}
}
else
{
uint8_t v_tag_1468_; 
v_tag_1468_ = 1;
struct lean_results_1 _res = {v___y_1461_, v_tag_1468_};
return _res;
}
}
else
{
uint8_t v_tag_1469_; 
lean_dec_ref_known(v_cfg_1454_, 1);
lean_dec(v_goals_1438_);
v_tag_1469_ = 1;
struct lean_results_1 _res = {v___y_1457_, v_tag_1469_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_solveByElim___boxed(lean_object* v_goals_1470_, lean_object* v_depth_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_, lean_object* v_a_1474_, lean_object* v_a_1475_, lean_object* v_a_1476_){
_start:
{
lean_object* v_res_1477_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_solveByElim(v_goals_1470_, v_depth_1471_, v_a_1472_, v_a_1473_, v_a_1474_, v_a_1475_);
v_res_1477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1477_, 0, _res.v0);
}
lean_dec(v_a_1475_);
lean_dec_ref(v_a_1474_);
lean_dec(v_a_1473_);
lean_dec_ref(v_a_1472_);
return v_res_1477_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0(lean_object* v_00_u03b1_1478_, lean_object* v_msg_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0___redArg(v_msg_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0___boxed(lean_object* v_00_u03b1_1487_, lean_object* v_msg_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_){
_start:
{
lean_object* v_res_1494_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0(v_00_u03b1_1487_, v_msg_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_);
v_res_1494_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1494_, 0, _res.v0);
}
lean_dec(v___y_1492_);
lean_dec_ref(v___y_1491_);
lean_dec(v___y_1490_);
lean_dec_ref(v___y_1489_);
return v_res_1494_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Rewrites_rwLemma_spec__0___redArg(lean_object* v_e_1495_, lean_object* v___y_1496_){
_start:
{
uint8_t v___x_1498_; 
v___x_1498_ = l_Lean_Expr_hasMVar(v_e_1495_);
if (v___x_1498_ == 0)
{
uint8_t v_tag_1499_; 
v_tag_1499_ = 0;
struct lean_results_1 _res = {v_e_1495_, v_tag_1499_};
return _res;
}
else
{
lean_object* v___x_1500_; lean_object* v_mctx_1501_; lean_object* v___x_1502_; lean_object* v_fst_1503_; lean_object* v_snd_1504_; lean_object* v___x_1505_; lean_object* v_cache_1506_; lean_object* v_zetaDeltaFVarIds_1507_; lean_object* v_postponed_1508_; lean_object* v_diag_1509_; lean_object* v___x_1511_; uint8_t v_isShared_1512_; uint8_t v_isSharedCheck_1518_; 
v___x_1500_ = lean_st_ref_get(v___y_1496_);
v_mctx_1501_ = lean_ctor_get(v___x_1500_, 0);
lean_inc_ref(v_mctx_1501_);
lean_dec(v___x_1500_);
v___x_1502_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1495_, v_mctx_1501_);
v_fst_1503_ = lean_ctor_get(v___x_1502_, 0);
lean_inc(v_fst_1503_);
v_snd_1504_ = lean_ctor_get(v___x_1502_, 1);
lean_inc(v_snd_1504_);
lean_dec_ref(v___x_1502_);
v___x_1505_ = lean_st_ref_take(v___y_1496_);
v_cache_1506_ = lean_ctor_get(v___x_1505_, 1);
v_zetaDeltaFVarIds_1507_ = lean_ctor_get(v___x_1505_, 2);
v_postponed_1508_ = lean_ctor_get(v___x_1505_, 3);
v_diag_1509_ = lean_ctor_get(v___x_1505_, 4);
v_isSharedCheck_1518_ = !lean_is_exclusive(v___x_1505_);
if (v_isSharedCheck_1518_ == 0)
{
lean_object* v_unused_1519_; 
v_unused_1519_ = lean_ctor_get(v___x_1505_, 0);
lean_dec(v_unused_1519_);
v___x_1511_ = v___x_1505_;
v_isShared_1512_ = v_isSharedCheck_1518_;
goto v_resetjp_1510_;
}
else
{
lean_inc(v_diag_1509_);
lean_inc(v_postponed_1508_);
lean_inc(v_zetaDeltaFVarIds_1507_);
lean_inc(v_cache_1506_);
lean_dec(v___x_1505_);
v___x_1511_ = lean_box(0);
v_isShared_1512_ = v_isSharedCheck_1518_;
goto v_resetjp_1510_;
}
v_resetjp_1510_:
{
lean_object* v___x_1514_; 
if (v_isShared_1512_ == 0)
{
lean_ctor_set(v___x_1511_, 0, v_snd_1504_);
v___x_1514_ = v___x_1511_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1517_; 
v_reuseFailAlloc_1517_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1517_, 0, v_snd_1504_);
lean_ctor_set(v_reuseFailAlloc_1517_, 1, v_cache_1506_);
lean_ctor_set(v_reuseFailAlloc_1517_, 2, v_zetaDeltaFVarIds_1507_);
lean_ctor_set(v_reuseFailAlloc_1517_, 3, v_postponed_1508_);
lean_ctor_set(v_reuseFailAlloc_1517_, 4, v_diag_1509_);
v___x_1514_ = v_reuseFailAlloc_1517_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
lean_object* v___x_1515_; uint8_t v_tag_1516_; 
v___x_1515_ = lean_st_ref_put(v___y_1496_, v___x_1514_);
v_tag_1516_ = 0;
struct lean_results_1 _res = {v_fst_1503_, v_tag_1516_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Rewrites_rwLemma_spec__0___redArg___boxed(lean_object* v_e_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_){
_start:
{
lean_object* v_res_1523_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Rewrites_rwLemma_spec__0___redArg(v_e_1520_, v___y_1521_);
v_res_1523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1523_, 0, _res.v0);
}
lean_dec(v___y_1521_);
return v_res_1523_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Rewrites_rwLemma_spec__0(lean_object* v_e_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_Rewrites_rwLemma_spec__0___redArg(v_e_1524_, v___y_1526_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Rewrites_rwLemma_spec__0___boxed(lean_object* v_e_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_){
_start:
{
lean_object* v_res_1538_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Rewrites_rwLemma_spec__0(v_e_1532_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_);
v_res_1538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1538_, 0, _res.v0);
}
lean_dec(v___y_1536_);
lean_dec_ref(v___y_1535_);
lean_dec(v___y_1534_);
lean_dec_ref(v___y_1533_);
return v_res_1538_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Rewrites_rwLemma_spec__2(lean_object* v_cls_1542_, lean_object* v_msg_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_){
_start:
{
lean_object* v_ref_1549_; lean_object* v___y_1550_; uint8_t v___y_1551_; lean_object* v___x_1552_; lean_object* v_traceState_1553_; lean_object* v_env_1554_; lean_object* v_nextMacroScope_1555_; lean_object* v_ngen_1556_; lean_object* v_auxDeclNGen_1557_; lean_object* v_cache_1558_; lean_object* v_recordedDeps_1559_; lean_object* v_messages_1560_; lean_object* v_infoState_1561_; lean_object* v_snapshotTasks_1562_; lean_object* v___x_1564_; uint8_t v_isShared_1565_; uint8_t v_isSharedCheck_1590_; 
v_ref_1549_ = lean_ctor_get(v___y_1546_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Rewrites_solveByElim_spec__0_spec__0(v_msg_1543_, v___y_1544_, v___y_1545_, v___y_1546_, v___y_1547_);
v___y_1550_ = _res.v0;
v___y_1551_ = _res.v1;
}
v___x_1552_ = lean_st_ref_take(v___y_1547_);
v_traceState_1553_ = lean_ctor_get(v___x_1552_, 4);
v_env_1554_ = lean_ctor_get(v___x_1552_, 0);
v_nextMacroScope_1555_ = lean_ctor_get(v___x_1552_, 1);
v_ngen_1556_ = lean_ctor_get(v___x_1552_, 2);
v_auxDeclNGen_1557_ = lean_ctor_get(v___x_1552_, 3);
v_cache_1558_ = lean_ctor_get(v___x_1552_, 5);
v_recordedDeps_1559_ = lean_ctor_get(v___x_1552_, 6);
v_messages_1560_ = lean_ctor_get(v___x_1552_, 7);
v_infoState_1561_ = lean_ctor_get(v___x_1552_, 8);
v_snapshotTasks_1562_ = lean_ctor_get(v___x_1552_, 9);
v_isSharedCheck_1590_ = !lean_is_exclusive(v___x_1552_);
if (v_isSharedCheck_1590_ == 0)
{
v___x_1564_ = v___x_1552_;
v_isShared_1565_ = v_isSharedCheck_1590_;
goto v_resetjp_1563_;
}
else
{
lean_inc(v_snapshotTasks_1562_);
lean_inc(v_infoState_1561_);
lean_inc(v_messages_1560_);
lean_inc(v_recordedDeps_1559_);
lean_inc(v_cache_1558_);
lean_inc(v_traceState_1553_);
lean_inc(v_auxDeclNGen_1557_);
lean_inc(v_ngen_1556_);
lean_inc(v_nextMacroScope_1555_);
lean_inc(v_env_1554_);
lean_dec(v___x_1552_);
v___x_1564_ = lean_box(0);
v_isShared_1565_ = v_isSharedCheck_1590_;
goto v_resetjp_1563_;
}
v_resetjp_1563_:
{
uint64_t v_tid_1566_; lean_object* v_traces_1567_; lean_object* v___x_1569_; uint8_t v_isShared_1570_; uint8_t v_isSharedCheck_1589_; 
v_tid_1566_ = lean_ctor_get_uint64(v_traceState_1553_, sizeof(void*)*1);
v_traces_1567_ = lean_ctor_get(v_traceState_1553_, 0);
v_isSharedCheck_1589_ = !lean_is_exclusive(v_traceState_1553_);
if (v_isSharedCheck_1589_ == 0)
{
v___x_1569_ = v_traceState_1553_;
v_isShared_1570_ = v_isSharedCheck_1589_;
goto v_resetjp_1568_;
}
else
{
lean_inc(v_traces_1567_);
lean_dec(v_traceState_1553_);
v___x_1569_ = lean_box(0);
v_isShared_1570_ = v_isSharedCheck_1589_;
goto v_resetjp_1568_;
}
v_resetjp_1568_:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; double v___x_1573_; uint8_t v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1582_; 
v___x_1571_ = lean_box(0);
v___x_1572_ = lean_box(0);
v___x_1573_ = lean_float_of_bits(0ULL);
v___x_1574_ = 0;
v___x_1575_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Rewrites_rwLemma_spec__2___closed__0));
v___x_1576_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1576_, 0, v_cls_1542_);
lean_ctor_set(v___x_1576_, 1, v___x_1572_);
lean_ctor_set(v___x_1576_, 2, v___x_1575_);
lean_ctor_set_float(v___x_1576_, sizeof(void*)*3, v___x_1573_);
lean_ctor_set_float(v___x_1576_, sizeof(void*)*3 + 8, v___x_1573_);
lean_ctor_set_uint8(v___x_1576_, sizeof(void*)*3 + 16, v___x_1574_);
v___x_1577_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Rewrites_rwLemma_spec__2___closed__1));
v___x_1578_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1578_, 0, v___x_1576_);
lean_ctor_set(v___x_1578_, 1, v___y_1550_);
lean_ctor_set(v___x_1578_, 2, v___x_1577_);
lean_inc(v_ref_1549_);
v___x_1579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1579_, 0, v_ref_1549_);
lean_ctor_set(v___x_1579_, 1, v___x_1578_);
v___x_1580_ = l_Lean_PersistentArray_push___redArg(v_traces_1567_, v___x_1579_);
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 0, v___x_1580_);
v___x_1582_ = v___x_1569_;
goto v_reusejp_1581_;
}
else
{
lean_object* v_reuseFailAlloc_1588_; 
v_reuseFailAlloc_1588_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1588_, 0, v___x_1580_);
lean_ctor_set_uint64(v_reuseFailAlloc_1588_, sizeof(void*)*1, v_tid_1566_);
v___x_1582_ = v_reuseFailAlloc_1588_;
goto v_reusejp_1581_;
}
v_reusejp_1581_:
{
lean_object* v___x_1584_; 
if (v_isShared_1565_ == 0)
{
lean_ctor_set(v___x_1564_, 4, v___x_1582_);
v___x_1584_ = v___x_1564_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v_env_1554_);
lean_ctor_set(v_reuseFailAlloc_1587_, 1, v_nextMacroScope_1555_);
lean_ctor_set(v_reuseFailAlloc_1587_, 2, v_ngen_1556_);
lean_ctor_set(v_reuseFailAlloc_1587_, 3, v_auxDeclNGen_1557_);
lean_ctor_set(v_reuseFailAlloc_1587_, 4, v___x_1582_);
lean_ctor_set(v_reuseFailAlloc_1587_, 5, v_cache_1558_);
lean_ctor_set(v_reuseFailAlloc_1587_, 6, v_recordedDeps_1559_);
lean_ctor_set(v_reuseFailAlloc_1587_, 7, v_messages_1560_);
lean_ctor_set(v_reuseFailAlloc_1587_, 8, v_infoState_1561_);
lean_ctor_set(v_reuseFailAlloc_1587_, 9, v_snapshotTasks_1562_);
v___x_1584_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
lean_object* v___x_1585_; uint8_t v_tag_1586_; 
v___x_1585_ = lean_st_ref_put(v___y_1547_, v___x_1584_);
v_tag_1586_ = 0;
struct lean_results_1 _res = {v___x_1571_, v_tag_1586_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Rewrites_rwLemma_spec__2___boxed(lean_object* v_cls_1591_, lean_object* v_msg_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_){
_start:
{
lean_object* v_res_1598_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Rewrites_rwLemma_spec__2(v_cls_1591_, v_msg_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_);
v_res_1598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1598_, 0, _res.v0);
}
lean_dec(v___y_1596_);
lean_dec_ref(v___y_1595_);
lean_dec(v___y_1594_);
lean_dec_ref(v___y_1593_);
return v_res_1598_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Rewrites_rwLemma_spec__1(lean_object* v_x_1599_, lean_object* v_x_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_){
_start:
{
if (!lean_is_scalar(v_x_1599_))
{
lean_object* v_head_1608_; lean_object* v_tail_1609_; lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1621_; 
v_head_1608_ = lean_ctor_get(v_x_1599_, 0);
v_tail_1609_ = lean_ctor_get(v_x_1599_, 1);
v_isSharedCheck_1621_ = !lean_is_exclusive(v_x_1599_);
if (v_isSharedCheck_1621_ == 0)
{
v___x_1611_ = v_x_1599_;
v_isShared_1612_ = v_isSharedCheck_1621_;
goto v_resetjp_1610_;
}
else
{
lean_inc(v_tail_1609_);
lean_inc(v_head_1608_);
lean_dec(v_x_1599_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1621_;
goto v_resetjp_1610_;
}
v_resetjp_1610_:
{
lean_object* v___y_1613_; uint8_t v___y_1614_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assumption(v_head_1608_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_);
v___y_1613_ = _res.v0;
v___y_1614_ = _res.v1;
}
if (v___y_1614_ == 0)
{
lean_object* v___x_1616_; 
if (v_isShared_1612_ == 0)
{
lean_ctor_set(v___x_1611_, 1, v_x_1600_);
lean_ctor_set(v___x_1611_, 0, v___y_1613_);
v___x_1616_ = v___x_1611_;
goto v_reusejp_1615_;
}
else
{
lean_object* v_reuseFailAlloc_1619_; 
v_reuseFailAlloc_1619_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1619_, 0, v___y_1613_);
lean_ctor_set(v_reuseFailAlloc_1619_, 1, v_x_1600_);
v___x_1616_ = v_reuseFailAlloc_1619_;
goto v_reusejp_1615_;
}
v_reusejp_1615_:
{
v_x_1599_ = v_tail_1609_;
v_x_1600_ = v___x_1616_;
goto _start;
}
}
else
{
uint8_t v_tag_1620_; 
lean_del_object(v___x_1611_);
lean_dec(v_tail_1609_);
lean_dec(v_x_1600_);
v_tag_1620_ = 1;
struct lean_results_1 _res = {v___y_1613_, v_tag_1620_};
return _res;
}
}
}
else
{
lean_object* v___x_1606_; uint8_t v_tag_1607_; 
v___x_1606_ = l_List_reverse___redArg(v_x_1600_);
v_tag_1607_ = 0;
struct lean_results_1 _res = {v___x_1606_, v_tag_1607_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Rewrites_rwLemma_spec__1___boxed(lean_object* v_x_1622_, lean_object* v_x_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_){
_start:
{
lean_object* v_res_1629_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Rewrites_rwLemma_spec__1(v_x_1622_, v_x_1623_, v___y_1624_, v___y_1625_, v___y_1626_, v___y_1627_);
v_res_1629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1629_, 0, _res.v0);
}
lean_dec(v___y_1627_);
lean_dec_ref(v___y_1626_);
lean_dec(v___y_1625_);
lean_dec_ref(v___y_1624_);
return v_res_1629_;
}
}
static lean_object* _init_l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__5(void){
_start:
{
lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; 
v___x_1642_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__2_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_));
v___x_1643_ = ((lean_object*)(l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__4));
v___x_1644_ = l_Lean_Name_append(v___x_1643_, v___x_1642_);
return v___x_1644_;
}
}
static lean_object* _init_l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__7(void){
_start:
{
lean_object* v___x_1646_; lean_object* v___x_1647_; 
v___x_1646_ = ((lean_object*)(l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__6));
v___x_1647_ = l_Lean_stringToMessageData(v___x_1646_);
return v___x_1647_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_rwLemma___lam__0(lean_object* v_weight_1649_, lean_object* v_goal_1650_, lean_object* v_target_1651_, uint8_t v_symm_1652_, uint8_t v_side_1653_, lean_object* v_lem_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_){
_start:
{
lean_object* v___y_1661_; lean_object* v___y_1662_; lean_object* v___y_1663_; lean_object* v___y_1664_; lean_object* v___y_1665_; lean_object* v_fst_1666_; uint8_t v_snd_1667_; lean_object* v___y_1679_; uint8_t v___y_1680_; lean_object* v___y_1681_; lean_object* v___y_1682_; lean_object* v___y_1683_; lean_object* v___y_1684_; lean_object* v___y_1704_; lean_object* v___y_1760_; lean_object* v___y_1761_; lean_object* v___y_1762_; lean_object* v___y_1763_; lean_object* v_val_1772_; 
if (lean_ptr_tag(v_lem_1654_) == 0)
{
lean_object* v_val_1783_; 
v_val_1783_ = lean_ctor_get(v_lem_1654_, 0);
lean_inc(v_val_1783_);
lean_dec_ref_known(v_lem_1654_, 1);
v_val_1772_ = v_val_1783_;
goto v___jp_1771_;
}
else
{
lean_object* v_val_1784_; lean_object* v___y_1785_; uint8_t v___y_1786_; 
v_val_1784_ = lean_ctor_get(v_lem_1654_, 0);
lean_inc(v_val_1784_);
lean_dec_ref_known(v_lem_1654_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_1656_, v___y_1658_);
v___y_1785_ = _res.v0;
v___y_1786_ = _res.v1;
}
if (v___y_1786_ == 0)
{
lean_object* v___y_1787_; uint8_t v___y_1788_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkConstWithFreshMVarLevels(v_val_1784_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_);
v___y_1787_ = _res.v0;
v___y_1788_ = _res.v1;
}
if (v___y_1788_ == 0)
{
lean_dec(v___y_1785_);
v_val_1772_ = v___y_1787_;
goto v___jp_1771_;
}
else
{
uint8_t v___x_1789_; 
lean_dec_ref(v_target_1651_);
lean_dec(v_goal_1650_);
lean_dec(v_weight_1649_);
v___x_1789_ = l_Lean_Exception_isInterrupt(v___y_1787_);
if (v___x_1789_ == 0)
{
uint8_t v___x_1790_; 
lean_inc(v___y_1787_);
v___x_1790_ = l_Lean_Exception_isRuntime(v___y_1787_);
if (v___x_1790_ == 0)
{
lean_object* v___y_1791_; uint8_t v___y_1792_; 
lean_dec(v___y_1787_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_1785_, v___y_1656_, v___y_1658_);
v___y_1791_ = _res.v0;
v___y_1792_ = _res.v1;
}
if (v___y_1792_ == 0)
{
lean_object* v___x_1793_; uint8_t v_tag_1794_; 
lean_dec(v___y_1791_);
v___x_1793_ = lean_box(0);
v_tag_1794_ = 0;
struct lean_results_1 _res = {v___x_1793_, v_tag_1794_};
return _res;
}
else
{
uint8_t v_tag_1795_; 
v_tag_1795_ = 1;
struct lean_results_1 _res = {v___y_1791_, v_tag_1795_};
return _res;
}
}
else
{
uint8_t v_tag_1796_; 
lean_dec(v___y_1785_);
v_tag_1796_ = 1;
struct lean_results_1 _res = {v___y_1787_, v_tag_1796_};
return _res;
}
}
else
{
uint8_t v_tag_1797_; 
lean_dec(v___y_1785_);
v_tag_1797_ = 1;
struct lean_results_1 _res = {v___y_1787_, v_tag_1797_};
return _res;
}
}
}
else
{
uint8_t v_tag_1798_; 
lean_dec(v_val_1784_);
lean_dec_ref(v_target_1651_);
lean_dec(v_goal_1650_);
lean_dec(v_weight_1649_);
v_tag_1798_ = 1;
struct lean_results_1 _res = {v___y_1785_, v_tag_1798_};
return _res;
}
}
v___jp_1660_:
{
lean_object* v___x_1668_; lean_object* v_mctx_1669_; lean_object* v_eNew_1670_; lean_object* v___y_1671_; uint8_t v___y_1672_; 
v___x_1668_ = lean_st_ref_get(v___y_1665_);
v_mctx_1669_ = lean_ctor_get(v___x_1668_, 0);
lean_inc_ref_n(v_mctx_1669_, 2);
lean_dec(v___x_1668_);
v_eNew_1670_ = lean_ctor_get(v___y_1661_, 0);
lean_inc_ref(v_eNew_1670_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_dischargableWithRfl_x3f(v_mctx_1669_, v_eNew_1670_, v___y_1664_, v___y_1665_, v___y_1662_, v___y_1663_);
v___y_1671_ = _res.v0;
v___y_1672_ = _res.v1;
}
if (v___y_1672_ == 0)
{
lean_object* v___x_1673_; uint8_t v___x_1674_; lean_object* v___x_1675_; uint8_t v_tag_1676_; 
v___x_1673_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1673_, 0, v_fst_1666_);
lean_ctor_set(v___x_1673_, 1, v_weight_1649_);
lean_ctor_set(v___x_1673_, 2, v___y_1661_);
lean_ctor_set(v___x_1673_, 3, v_mctx_1669_);
lean_ctor_set_uint8(v___x_1673_, sizeof(void*)*4, v_snd_1667_);
v___x_1674_ = lean_unbox(v___y_1671_);
lean_dec(v___y_1671_);
lean_ctor_set_uint8(v___x_1673_, sizeof(void*)*4 + 1, v___x_1674_);
v___x_1675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1675_, 0, v___x_1673_);
v_tag_1676_ = 0;
struct lean_results_1 _res = {v___x_1675_, v_tag_1676_};
return _res;
}
else
{
uint8_t v_tag_1677_; 
lean_dec_ref(v_mctx_1669_);
lean_dec_ref(v_fst_1666_);
lean_dec_ref(v___y_1661_);
lean_dec(v_weight_1649_);
v_tag_1677_ = 1;
struct lean_results_1 _res = {v___y_1671_, v_tag_1677_};
return _res;
}
}
v___jp_1678_:
{
lean_object* v___x_1685_; 
v___x_1685_ = l_Lean_Meta_Rewrites_rewriteResultLemma(v___y_1679_);
if (lean_obj_tag(v___x_1685_) == 1)
{
lean_object* v_val_1686_; lean_object* v___y_1687_; uint8_t v___y_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; uint8_t v___x_1691_; 
v_val_1686_ = lean_ctor_get(v___x_1685_, 0);
lean_inc(v_val_1686_);
lean_dec_ref_known(v___x_1685_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Rewrites_rwLemma_spec__0___redArg(v_val_1686_, v___y_1682_);
v___y_1687_ = _res.v0;
v___y_1688_ = _res.v1;
}
v___x_1689_ = ((lean_object*)(l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__1));
v___x_1690_ = lean_unsigned_to_nat(4u);
v___x_1691_ = l_Lean_Expr_isAppOfArity(v___y_1687_, v___x_1689_, v___x_1690_);
if (v___x_1691_ == 0)
{
v___y_1661_ = v___y_1679_;
v___y_1662_ = v___y_1683_;
v___y_1663_ = v___y_1684_;
v___y_1664_ = v___y_1681_;
v___y_1665_ = v___y_1682_;
v_fst_1666_ = v___y_1687_;
v_snd_1667_ = v___x_1691_;
goto v___jp_1660_;
}
else
{
lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; 
v___x_1692_ = lean_unsigned_to_nat(3u);
v___x_1693_ = l_Lean_Expr_getAppNumArgs(v___y_1687_);
v___x_1694_ = lean_nat_sub(v___x_1693_, v___x_1692_);
lean_dec(v___x_1693_);
v___x_1695_ = lean_unsigned_to_nat(1u);
v___x_1696_ = lean_nat_sub(v___x_1694_, v___x_1695_);
lean_dec(v___x_1694_);
v___x_1697_ = l_Lean_Expr_getRevArg_x21(v___y_1687_, v___x_1696_);
lean_dec(v___y_1687_);
v___y_1661_ = v___y_1679_;
v___y_1662_ = v___y_1683_;
v___y_1663_ = v___y_1684_;
v___y_1664_ = v___y_1681_;
v___y_1665_ = v___y_1682_;
v_fst_1666_ = v___x_1697_;
v_snd_1667_ = v___y_1680_;
goto v___jp_1660_;
}
}
else
{
lean_object* v___x_1698_; uint8_t v_tag_1699_; 
lean_dec(v___x_1685_);
lean_dec_ref(v___y_1679_);
lean_dec(v_weight_1649_);
v___x_1698_ = lean_box(0);
v_tag_1699_ = 0;
struct lean_results_1 _res = {v___x_1698_, v_tag_1699_};
return _res;
}
}
v___jp_1700_:
{
lean_object* v___x_1701_; uint8_t v_tag_1702_; 
v___x_1701_ = lean_box(0);
v_tag_1702_ = 0;
struct lean_results_1 _res = {v___x_1701_, v_tag_1702_};
return _res;
}
v___jp_1703_:
{
uint8_t v___x_1705_; lean_object* v___x_1706_; lean_object* v___y_1707_; uint8_t v___y_1708_; 
v___x_1705_ = 1;
v___x_1706_ = ((lean_object*)(l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__2));
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_1656_, v___y_1658_);
v___y_1707_ = _res.v0;
v___y_1708_ = _res.v1;
}
if (v___y_1708_ == 0)
{
lean_object* v___y_1709_; uint8_t v___y_1710_; 
lean_inc_ref(v___y_1704_);
{
struct lean_results_1 _res = l_Lean_MVarId_rewrite(v_goal_1650_, v_target_1651_, v___y_1704_, v_symm_1652_, v___x_1706_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_);
v___y_1709_ = _res.v0;
v___y_1710_ = _res.v1;
}
if (v___y_1710_ == 0)
{
lean_object* v_eNew_1711_; lean_object* v_mvarIds_1712_; uint8_t v___x_1713_; 
lean_dec(v___y_1707_);
v_eNew_1711_ = lean_ctor_get(v___y_1709_, 0);
v_mvarIds_1712_ = lean_ctor_get(v___y_1709_, 2);
v___x_1713_ = l_List_isEmpty___redArg(v_mvarIds_1712_);
if (v___x_1713_ == 0)
{
lean_dec_ref(v___y_1704_);
switch(v_side_1653_)
{
case 0:
{
lean_dec(v___y_1709_);
lean_dec(v_weight_1649_);
goto v___jp_1700_;
}
case 1:
{
lean_object* v___x_1714_; lean_object* v___y_1715_; uint8_t v___y_1716_; 
v___x_1714_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_1656_, v___y_1658_);
v___y_1715_ = _res.v0;
v___y_1716_ = _res.v1;
}
if (v___y_1716_ == 0)
{
lean_object* v___y_1717_; uint8_t v___y_1718_; 
lean_inc(v_mvarIds_1712_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Rewrites_rwLemma_spec__1(v_mvarIds_1712_, v___x_1714_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_);
v___y_1717_ = _res.v0;
v___y_1718_ = _res.v1;
}
if (v___y_1718_ == 0)
{
lean_dec(v___y_1717_);
lean_dec(v___y_1715_);
v___y_1679_ = v___y_1709_;
v___y_1680_ = v___x_1705_;
v___y_1681_ = v___y_1655_;
v___y_1682_ = v___y_1656_;
v___y_1683_ = v___y_1657_;
v___y_1684_ = v___y_1658_;
goto v___jp_1678_;
}
else
{
uint8_t v___x_1719_; 
lean_dec(v___y_1709_);
lean_dec(v_weight_1649_);
v___x_1719_ = l_Lean_Exception_isInterrupt(v___y_1717_);
if (v___x_1719_ == 0)
{
uint8_t v___x_1720_; 
lean_inc(v___y_1717_);
v___x_1720_ = l_Lean_Exception_isRuntime(v___y_1717_);
if (v___x_1720_ == 0)
{
lean_object* v___y_1721_; uint8_t v___y_1722_; 
lean_dec(v___y_1717_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_1715_, v___y_1656_, v___y_1658_);
v___y_1721_ = _res.v0;
v___y_1722_ = _res.v1;
}
if (v___y_1722_ == 0)
{
lean_dec(v___y_1721_);
goto v___jp_1700_;
}
else
{
uint8_t v_tag_1723_; 
v_tag_1723_ = 1;
struct lean_results_1 _res = {v___y_1721_, v_tag_1723_};
return _res;
}
}
else
{
uint8_t v_tag_1724_; 
lean_dec(v___y_1715_);
v_tag_1724_ = 1;
struct lean_results_1 _res = {v___y_1717_, v_tag_1724_};
return _res;
}
}
else
{
uint8_t v_tag_1725_; 
lean_dec(v___y_1715_);
v_tag_1725_ = 1;
struct lean_results_1 _res = {v___y_1717_, v_tag_1725_};
return _res;
}
}
}
else
{
uint8_t v_tag_1726_; 
lean_dec(v___y_1709_);
lean_dec(v_weight_1649_);
v_tag_1726_ = 1;
struct lean_results_1 _res = {v___y_1715_, v_tag_1726_};
return _res;
}
}
case 2:
{
lean_object* v___x_1727_; lean_object* v___y_1728_; uint8_t v___y_1729_; 
v___x_1727_ = lean_unsigned_to_nat(6u);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_1656_, v___y_1658_);
v___y_1728_ = _res.v0;
v___y_1729_ = _res.v1;
}
if (v___y_1729_ == 0)
{
lean_object* v___y_1730_; uint8_t v___y_1731_; 
lean_inc(v_mvarIds_1712_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_solveByElim(v_mvarIds_1712_, v___x_1727_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_);
v___y_1730_ = _res.v0;
v___y_1731_ = _res.v1;
}
if (v___y_1731_ == 0)
{
lean_dec(v___y_1730_);
lean_dec(v___y_1728_);
v___y_1679_ = v___y_1709_;
v___y_1680_ = v___x_1705_;
v___y_1681_ = v___y_1655_;
v___y_1682_ = v___y_1656_;
v___y_1683_ = v___y_1657_;
v___y_1684_ = v___y_1658_;
goto v___jp_1678_;
}
else
{
uint8_t v___x_1732_; 
lean_dec(v___y_1709_);
lean_dec(v_weight_1649_);
v___x_1732_ = l_Lean_Exception_isInterrupt(v___y_1730_);
if (v___x_1732_ == 0)
{
uint8_t v___x_1733_; 
lean_inc(v___y_1730_);
v___x_1733_ = l_Lean_Exception_isRuntime(v___y_1730_);
if (v___x_1733_ == 0)
{
lean_object* v___y_1734_; uint8_t v___y_1735_; 
lean_dec(v___y_1730_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_1728_, v___y_1656_, v___y_1658_);
v___y_1734_ = _res.v0;
v___y_1735_ = _res.v1;
}
if (v___y_1735_ == 0)
{
lean_dec(v___y_1734_);
goto v___jp_1700_;
}
else
{
uint8_t v_tag_1736_; 
v_tag_1736_ = 1;
struct lean_results_1 _res = {v___y_1734_, v_tag_1736_};
return _res;
}
}
else
{
uint8_t v_tag_1737_; 
lean_dec(v___y_1728_);
v_tag_1737_ = 1;
struct lean_results_1 _res = {v___y_1730_, v_tag_1737_};
return _res;
}
}
else
{
uint8_t v_tag_1738_; 
lean_dec(v___y_1728_);
v_tag_1738_ = 1;
struct lean_results_1 _res = {v___y_1730_, v_tag_1738_};
return _res;
}
}
}
else
{
uint8_t v_tag_1739_; 
lean_dec(v___y_1709_);
lean_dec(v_weight_1649_);
v_tag_1739_ = 1;
struct lean_results_1 _res = {v___y_1728_, v_tag_1739_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_1740_; lean_object* v_mctx_1741_; lean_object* v___y_1742_; uint8_t v___y_1743_; 
v___x_1740_ = lean_st_ref_get(v___y_1656_);
v_mctx_1741_ = lean_ctor_get(v___x_1740_, 0);
lean_inc_ref_n(v_mctx_1741_, 2);
lean_dec(v___x_1740_);
lean_inc_ref(v_eNew_1711_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_dischargableWithRfl_x3f(v_mctx_1741_, v_eNew_1711_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_);
v___y_1742_ = _res.v0;
v___y_1743_ = _res.v1;
}
if (v___y_1743_ == 0)
{
lean_object* v___x_1744_; uint8_t v___x_1745_; lean_object* v___x_1746_; uint8_t v_tag_1747_; 
v___x_1744_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1744_, 0, v___y_1704_);
lean_ctor_set(v___x_1744_, 1, v_weight_1649_);
lean_ctor_set(v___x_1744_, 2, v___y_1709_);
lean_ctor_set(v___x_1744_, 3, v_mctx_1741_);
lean_ctor_set_uint8(v___x_1744_, sizeof(void*)*4, v_symm_1652_);
v___x_1745_ = lean_unbox(v___y_1742_);
lean_dec(v___y_1742_);
lean_ctor_set_uint8(v___x_1744_, sizeof(void*)*4 + 1, v___x_1745_);
v___x_1746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1746_, 0, v___x_1744_);
v_tag_1747_ = 0;
struct lean_results_1 _res = {v___x_1746_, v_tag_1747_};
return _res;
}
else
{
uint8_t v_tag_1748_; 
lean_dec_ref(v_mctx_1741_);
lean_dec(v___y_1709_);
lean_dec_ref(v___y_1704_);
lean_dec(v_weight_1649_);
v_tag_1748_ = 1;
struct lean_results_1 _res = {v___y_1742_, v_tag_1748_};
return _res;
}
}
}
else
{
uint8_t v___x_1749_; 
lean_dec_ref(v___y_1704_);
lean_dec(v_weight_1649_);
v___x_1749_ = l_Lean_Exception_isInterrupt(v___y_1709_);
if (v___x_1749_ == 0)
{
uint8_t v___x_1750_; 
lean_inc(v___y_1709_);
v___x_1750_ = l_Lean_Exception_isRuntime(v___y_1709_);
if (v___x_1750_ == 0)
{
lean_object* v___y_1751_; uint8_t v___y_1752_; 
lean_dec(v___y_1709_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_1707_, v___y_1656_, v___y_1658_);
v___y_1751_ = _res.v0;
v___y_1752_ = _res.v1;
}
if (v___y_1752_ == 0)
{
lean_object* v___x_1753_; uint8_t v_tag_1754_; 
lean_dec(v___y_1751_);
v___x_1753_ = lean_box(0);
v_tag_1754_ = 0;
struct lean_results_1 _res = {v___x_1753_, v_tag_1754_};
return _res;
}
else
{
uint8_t v_tag_1755_; 
v_tag_1755_ = 1;
struct lean_results_1 _res = {v___y_1751_, v_tag_1755_};
return _res;
}
}
else
{
uint8_t v_tag_1756_; 
lean_dec(v___y_1707_);
v_tag_1756_ = 1;
struct lean_results_1 _res = {v___y_1709_, v_tag_1756_};
return _res;
}
}
else
{
uint8_t v_tag_1757_; 
lean_dec(v___y_1707_);
v_tag_1757_ = 1;
struct lean_results_1 _res = {v___y_1709_, v_tag_1757_};
return _res;
}
}
}
else
{
uint8_t v_tag_1758_; 
lean_dec_ref(v___y_1704_);
lean_dec_ref(v_target_1651_);
lean_dec(v_goal_1650_);
lean_dec(v_weight_1649_);
v_tag_1758_ = 1;
struct lean_results_1 _res = {v___y_1707_, v_tag_1758_};
return _res;
}
}
v___jp_1759_:
{
lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___y_1768_; uint8_t v___y_1769_; 
lean_inc_ref(v___y_1763_);
v___x_1764_ = l_Lean_stringToMessageData(v___y_1763_);
lean_inc_ref(v___y_1760_);
v___x_1765_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1765_, 0, v___y_1760_);
lean_ctor_set(v___x_1765_, 1, v___x_1764_);
lean_inc_ref(v___y_1762_);
v___x_1766_ = l_Lean_MessageData_ofExpr(v___y_1762_);
v___x_1767_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1767_, 0, v___x_1765_);
lean_ctor_set(v___x_1767_, 1, v___x_1766_);
lean_inc(v___y_1761_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Rewrites_rwLemma_spec__2(v___y_1761_, v___x_1767_, v___y_1655_, v___y_1656_, v___y_1657_, v___y_1658_);
v___y_1768_ = _res.v0;
v___y_1769_ = _res.v1;
}
if (v___y_1769_ == 0)
{
lean_dec(v___y_1768_);
v___y_1704_ = v___y_1762_;
goto v___jp_1703_;
}
else
{
uint8_t v_tag_1770_; 
lean_dec_ref(v___y_1762_);
lean_dec_ref(v_target_1651_);
lean_dec(v_goal_1650_);
lean_dec(v_weight_1649_);
v_tag_1770_ = 1;
struct lean_results_1 _res = {v___y_1768_, v_tag_1770_};
return _res;
}
}
v___jp_1771_:
{
lean_object* v_toCold_1773_; lean_object* v_options_1774_; uint8_t v_hasTrace_1775_; 
v_toCold_1773_ = lean_ctor_get(v___y_1657_, 0);
v_options_1774_ = lean_ctor_get(v_toCold_1773_, 2);
v_hasTrace_1775_ = lean_ctor_get_uint8(v_options_1774_, sizeof(void*)*1);
if (v_hasTrace_1775_ == 0)
{
v___y_1704_ = v_val_1772_;
goto v___jp_1703_;
}
else
{
lean_object* v_inheritedTraceOptions_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; uint8_t v___x_1779_; 
v_inheritedTraceOptions_1776_ = lean_ctor_get(v_toCold_1773_, 11);
v___x_1777_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__2_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2_));
v___x_1778_ = lean_obj_once(&l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__5, &l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__5_once, _init_l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__5);
v___x_1779_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1776_, v_options_1774_, v___x_1778_);
if (v___x_1779_ == 0)
{
v___y_1704_ = v_val_1772_;
goto v___jp_1703_;
}
else
{
lean_object* v___x_1780_; 
v___x_1780_ = lean_obj_once(&l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__7, &l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__7_once, _init_l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__7);
if (v_symm_1652_ == 0)
{
lean_object* v___x_1781_; 
v___x_1781_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Rewrites_rwLemma_spec__2___closed__0));
v___y_1760_ = v___x_1780_;
v___y_1761_ = v___x_1777_;
v___y_1762_ = v_val_1772_;
v___y_1763_ = v___x_1781_;
goto v___jp_1759_;
}
else
{
lean_object* v___x_1782_; 
v___x_1782_ = ((lean_object*)(l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__8));
v___y_1760_ = v___x_1780_;
v___y_1761_ = v___x_1777_;
v___y_1762_ = v_val_1772_;
v___y_1763_ = v___x_1782_;
goto v___jp_1759_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_rwLemma___lam__0___boxed(lean_object* v_weight_1799_, lean_object* v_goal_1800_, lean_object* v_target_1801_, lean_object* v_symm_1802_, lean_object* v_side_1803_, lean_object* v_lem_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_){
_start:
{
uint8_t v_symm_boxed_1810_; uint8_t v_side_boxed_1811_; lean_object* v_res_1812_; 
v_symm_boxed_1810_ = lean_unbox(v_symm_1802_);
v_side_boxed_1811_ = lean_unbox(v_side_1803_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_rwLemma___lam__0(v_weight_1799_, v_goal_1800_, v_target_1801_, v_symm_boxed_1810_, v_side_boxed_1811_, v_lem_1804_, v___y_1805_, v___y_1806_, v___y_1807_, v___y_1808_);
v_res_1812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1812_, 0, _res.v0);
}
lean_dec(v___y_1808_);
lean_dec_ref(v___y_1807_);
lean_dec(v___y_1806_);
lean_dec_ref(v___y_1805_);
return v_res_1812_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_rwLemma(lean_object* v_ctx_1813_, lean_object* v_goal_1814_, lean_object* v_target_1815_, uint8_t v_side_1816_, lean_object* v_lem_1817_, uint8_t v_symm_1818_, lean_object* v_weight_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_){
_start:
{
lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___f_1827_; 
v___x_1825_ = lean_box(v_symm_1818_);
v___x_1826_ = lean_box(v_side_1816_);
v___f_1827_ = lean_alloc_closure((void*)(l_Lean_Meta_Rewrites_rwLemma___lam__0___boxed), 11, 6);
lean_closure_set(v___f_1827_, 0, v_weight_1819_);
lean_closure_set(v___f_1827_, 1, v_goal_1814_);
lean_closure_set(v___f_1827_, 2, v_target_1815_);
lean_closure_set(v___f_1827_, 3, v___x_1825_);
lean_closure_set(v___f_1827_, 4, v___x_1826_);
lean_closure_set(v___f_1827_, 5, v_lem_1817_);
return l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__0___redArg(v_ctx_1813_, v___f_1827_, v_a_1820_, v_a_1821_, v_a_1822_, v_a_1823_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_rwLemma___boxed(lean_object* v_ctx_1830_, lean_object* v_goal_1831_, lean_object* v_target_1832_, lean_object* v_side_1833_, lean_object* v_lem_1834_, lean_object* v_symm_1835_, lean_object* v_weight_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_){
_start:
{
uint8_t v_side_boxed_1842_; uint8_t v_symm_boxed_1843_; lean_object* v_res_1844_; 
v_side_boxed_1842_ = lean_unbox(v_side_1833_);
v_symm_boxed_1843_ = lean_unbox(v_symm_1835_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_rwLemma(v_ctx_1830_, v_goal_1831_, v_target_1832_, v_side_boxed_1842_, v_lem_1834_, v_symm_boxed_1843_, v_weight_1836_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_);
v_res_1844_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1844_, 0, _res.v0);
}
lean_dec(v_a_1840_);
lean_dec_ref(v_a_1839_);
lean_dec(v_a_1838_);
lean_dec_ref(v_a_1837_);
return v_res_1844_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__1___redArg(lean_object* v_type_1845_, lean_object* v_k_1846_, uint8_t v_cleanupAnnotations_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_){
_start:
{
lean_object* v___f_1853_; uint8_t v___x_1854_; lean_object* v___x_1855_; lean_object* v___y_1856_; uint8_t v___y_1857_; 
v___f_1853_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1853_, 0, v_k_1846_);
v___x_1854_ = 0;
v___x_1855_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_1854_, v___x_1855_, v_type_1845_, v___f_1853_, v_cleanupAnnotations_1847_, v___x_1854_, v___y_1848_, v___y_1849_, v___y_1850_, v___y_1851_);
v___y_1856_ = _res.v0;
v___y_1857_ = _res.v1;
}
if (v___y_1857_ == 0)
{
uint8_t v_tag_1858_; 
v_tag_1858_ = 0;
struct lean_results_1 _res = {v___y_1856_, v_tag_1858_};
return _res;
}
else
{
uint8_t v_tag_1859_; 
v_tag_1859_ = 1;
struct lean_results_1 _res = {v___y_1856_, v_tag_1859_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__1___redArg___boxed(lean_object* v_type_1860_, lean_object* v_k_1861_, lean_object* v_cleanupAnnotations_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1868_; lean_object* v_res_1869_; 
v_cleanupAnnotations_boxed_1868_ = lean_unbox(v_cleanupAnnotations_1862_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__1___redArg(v_type_1860_, v_k_1861_, v_cleanupAnnotations_boxed_1868_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_);
v_res_1869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1869_, 0, _res.v0);
}
lean_dec(v___y_1866_);
lean_dec_ref(v___y_1865_);
lean_dec(v___y_1864_);
lean_dec_ref(v___y_1863_);
return v_res_1869_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__1(lean_object* v_00_u03b1_1870_, lean_object* v_type_1871_, lean_object* v_k_1872_, uint8_t v_cleanupAnnotations_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__1___redArg(v_type_1871_, v_k_1872_, v_cleanupAnnotations_1873_, v___y_1874_, v___y_1875_, v___y_1876_, v___y_1877_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__1___boxed(lean_object* v_00_u03b1_1881_, lean_object* v_type_1882_, lean_object* v_k_1883_, lean_object* v_cleanupAnnotations_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1890_; lean_object* v_res_1891_; 
v_cleanupAnnotations_boxed_1890_ = lean_unbox(v_cleanupAnnotations_1884_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__1(v_00_u03b1_1881_, v_type_1882_, v_k_1883_, v_cleanupAnnotations_boxed_1890_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_);
v_res_1891_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1891_, 0, _res.v0);
}
lean_dec(v___y_1888_);
lean_dec_ref(v___y_1887_);
lean_dec(v___y_1886_);
lean_dec_ref(v___y_1885_);
return v_res_1891_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__2___redArg(lean_object* v_e_1892_, lean_object* v_k_1893_, uint8_t v_cleanupAnnotations_1894_, uint8_t v_preserveNondepLet_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_){
_start:
{
lean_object* v___f_1901_; uint8_t v___x_1902_; uint8_t v___x_1903_; lean_object* v___x_1904_; lean_object* v___y_1905_; uint8_t v___y_1906_; 
v___f_1901_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_addImport_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1901_, 0, v_k_1893_);
v___x_1902_ = 1;
v___x_1903_ = 0;
v___x_1904_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_1892_, v___x_1902_, v___x_1902_, v_preserveNondepLet_1895_, v___x_1903_, v___x_1904_, v___f_1901_, v_cleanupAnnotations_1894_, v___y_1896_, v___y_1897_, v___y_1898_, v___y_1899_);
v___y_1905_ = _res.v0;
v___y_1906_ = _res.v1;
}
if (v___y_1906_ == 0)
{
uint8_t v_tag_1907_; 
v_tag_1907_ = 0;
struct lean_results_1 _res = {v___y_1905_, v_tag_1907_};
return _res;
}
else
{
uint8_t v_tag_1908_; 
v_tag_1908_ = 1;
struct lean_results_1 _res = {v___y_1905_, v_tag_1908_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__2___redArg___boxed(lean_object* v_e_1909_, lean_object* v_k_1910_, lean_object* v_cleanupAnnotations_1911_, lean_object* v_preserveNondepLet_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1918_; uint8_t v_preserveNondepLet_boxed_1919_; lean_object* v_res_1920_; 
v_cleanupAnnotations_boxed_1918_ = lean_unbox(v_cleanupAnnotations_1911_);
v_preserveNondepLet_boxed_1919_ = lean_unbox(v_preserveNondepLet_1912_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__2___redArg(v_e_1909_, v_k_1910_, v_cleanupAnnotations_boxed_1918_, v_preserveNondepLet_boxed_1919_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_);
v_res_1920_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1920_, 0, _res.v0);
}
lean_dec(v___y_1916_);
lean_dec_ref(v___y_1915_);
lean_dec(v___y_1914_);
lean_dec_ref(v___y_1913_);
return v_res_1920_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__2(lean_object* v_00_u03b1_1921_, lean_object* v_e_1922_, lean_object* v_k_1923_, uint8_t v_cleanupAnnotations_1924_, uint8_t v_preserveNondepLet_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_){
_start:
{
return l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__2___redArg(v_e_1922_, v_k_1923_, v_cleanupAnnotations_1924_, v_preserveNondepLet_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__2___boxed(lean_object* v_00_u03b1_1933_, lean_object* v_e_1934_, lean_object* v_k_1935_, lean_object* v_cleanupAnnotations_1936_, lean_object* v_preserveNondepLet_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1943_; uint8_t v_preserveNondepLet_boxed_1944_; lean_object* v_res_1945_; 
v_cleanupAnnotations_boxed_1943_ = lean_unbox(v_cleanupAnnotations_1936_);
v_preserveNondepLet_boxed_1944_ = lean_unbox(v_preserveNondepLet_1937_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__2(v_00_u03b1_1933_, v_e_1934_, v_k_1935_, v_cleanupAnnotations_boxed_1943_, v_preserveNondepLet_boxed_1944_, v___y_1938_, v___y_1939_, v___y_1940_, v___y_1941_);
v_res_1945_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1945_, 0, _res.v0);
}
lean_dec(v___y_1941_);
lean_dec_ref(v___y_1940_);
lean_dec(v___y_1939_);
lean_dec_ref(v___y_1938_);
return v_res_1945_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___lam__0(lean_object* v_f_1946_, lean_object* v_e_x27_1947_, lean_object* v_a_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_){
_start:
{
lean_object* v___x_1954_; 
lean_inc(v___y_1952_);
lean_inc_ref(v___y_1951_);
lean_inc(v___y_1950_);
lean_inc_ref(v___y_1949_);
lean_inc_ref(v_e_x27_1947_);
v___x_1954_ = lean_apply_7(v_f_1946_, v_a_1948_, v_e_x27_1947_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, lean_box(0));
if (lean_ptr_tag(v___x_1954_) == 0)
{
lean_object* v_a_1955_; lean_object* v___x_1956_; uint8_t v_tag_1957_; 
v_a_1955_ = lean_ctor_get(v___x_1954_, 0);
lean_inc(v_a_1955_);
lean_dec_ref_known(v___x_1954_, 1);
v___x_1956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1956_, 0, v_e_x27_1947_);
lean_ctor_set(v___x_1956_, 1, v_a_1955_);
v_tag_1957_ = 0;
struct lean_results_1 _res = {v___x_1956_, v_tag_1957_};
return _res;
}
else
{
lean_object* v_a_1958_; uint8_t v_tag_1959_; 
lean_dec_ref(v_e_x27_1947_);
v_a_1958_ = lean_ctor_get(v___x_1954_, 0);
lean_inc(v_a_1958_);
lean_dec_ref_known(v___x_1954_, 1);
v_tag_1959_ = 1;
struct lean_results_1 _res = {v_a_1958_, v_tag_1959_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___lam__0___boxed(lean_object* v_f_1960_, lean_object* v_e_x27_1961_, lean_object* v_a_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_){
_start:
{
lean_object* v_res_1968_; 
{
struct lean_results_1 _res = l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___lam__0(v_f_1960_, v_e_x27_1961_, v_a_1962_, v___y_1963_, v___y_1964_, v___y_1965_, v___y_1966_);
v_res_1968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1968_, 0, _res.v0);
}
lean_dec(v___y_1966_);
lean_dec_ref(v___y_1965_);
lean_dec(v___y_1964_);
lean_dec_ref(v___y_1963_);
return v_res_1968_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg(lean_object* v_f_1969_, lean_object* v_x_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_){
_start:
{
switch(lean_ptr_tag(v_x_1970_))
{
case 7:
{
lean_object* v_binderName_1977_; lean_object* v_binderType_1978_; lean_object* v_body_1979_; uint8_t v_binderInfo_1980_; lean_object* v___y_1981_; uint8_t v___y_1982_; 
v_binderName_1977_ = lean_ctor_get(v_x_1970_, 0);
v_binderType_1978_ = lean_ctor_get(v_x_1970_, 1);
v_body_1979_ = lean_ctor_get(v_x_1970_, 2);
v_binderInfo_1980_ = lean_ctor_get_uint8(v_x_1970_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1978_);
lean_inc_ref(v_f_1969_);
{
struct lean_results_1 _res = l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___lam__0(v_f_1969_, v_binderType_1978_, v___y_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
v___y_1981_ = _res.v0;
v___y_1982_ = _res.v1;
}
if (v___y_1982_ == 0)
{
lean_object* v_fst_1983_; lean_object* v_snd_1984_; lean_object* v___y_1985_; uint8_t v___y_1986_; 
v_fst_1983_ = lean_ctor_get(v___y_1981_, 0);
lean_inc(v_fst_1983_);
v_snd_1984_ = lean_ctor_get(v___y_1981_, 1);
lean_inc(v_snd_1984_);
lean_dec(v___y_1981_);
lean_inc_ref(v_body_1979_);
{
struct lean_results_1 _res = l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___lam__0(v_f_1969_, v_body_1979_, v_snd_1984_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
v___y_1985_ = _res.v0;
v___y_1986_ = _res.v1;
}
if (v___y_1986_ == 0)
{
lean_object* v_fst_1987_; lean_object* v_snd_1988_; lean_object* v___x_1990_; uint8_t v_isShared_1991_; uint8_t v_isSharedCheck_2008_; 
v_fst_1987_ = lean_ctor_get(v___y_1985_, 0);
v_snd_1988_ = lean_ctor_get(v___y_1985_, 1);
v_isSharedCheck_2008_ = !lean_is_exclusive(v___y_1985_);
if (v_isSharedCheck_2008_ == 0)
{
v___x_1990_ = v___y_1985_;
v_isShared_1991_ = v_isSharedCheck_2008_;
goto v_resetjp_1989_;
}
else
{
lean_inc(v_snd_1988_);
lean_inc(v_fst_1987_);
lean_dec(v___y_1985_);
v___x_1990_ = lean_box(0);
v_isShared_1991_ = v_isSharedCheck_2008_;
goto v_resetjp_1989_;
}
v_resetjp_1989_:
{
lean_object* v___y_1993_; size_t v___x_1998_; size_t v___x_1999_; uint8_t v___x_2000_; 
v___x_1998_ = lean_ptr_addr(v_binderType_1978_);
v___x_1999_ = lean_ptr_addr(v_fst_1983_);
v___x_2000_ = lean_usize_dec_eq(v___x_1998_, v___x_1999_);
if (v___x_2000_ == 0)
{
lean_object* v___x_2001_; 
lean_inc(v_binderName_1977_);
lean_dec_ref_known(v_x_1970_, 3);
v___x_2001_ = l_Lean_Expr_forallE___override(v_binderName_1977_, v_fst_1983_, v_fst_1987_, v_binderInfo_1980_);
v___y_1993_ = v___x_2001_;
goto v___jp_1992_;
}
else
{
size_t v___x_2002_; size_t v___x_2003_; uint8_t v___x_2004_; 
v___x_2002_ = lean_ptr_addr(v_body_1979_);
v___x_2003_ = lean_ptr_addr(v_fst_1987_);
v___x_2004_ = lean_usize_dec_eq(v___x_2002_, v___x_2003_);
if (v___x_2004_ == 0)
{
lean_object* v___x_2005_; 
lean_inc(v_binderName_1977_);
lean_dec_ref_known(v_x_1970_, 3);
v___x_2005_ = l_Lean_Expr_forallE___override(v_binderName_1977_, v_fst_1983_, v_fst_1987_, v_binderInfo_1980_);
v___y_1993_ = v___x_2005_;
goto v___jp_1992_;
}
else
{
uint8_t v___x_2006_; 
v___x_2006_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1980_, v_binderInfo_1980_);
if (v___x_2006_ == 0)
{
lean_object* v___x_2007_; 
lean_inc(v_binderName_1977_);
lean_dec_ref_known(v_x_1970_, 3);
v___x_2007_ = l_Lean_Expr_forallE___override(v_binderName_1977_, v_fst_1983_, v_fst_1987_, v_binderInfo_1980_);
v___y_1993_ = v___x_2007_;
goto v___jp_1992_;
}
else
{
lean_dec(v_fst_1987_);
lean_dec(v_fst_1983_);
v___y_1993_ = v_x_1970_;
goto v___jp_1992_;
}
}
}
v___jp_1992_:
{
lean_object* v___x_1995_; 
if (v_isShared_1991_ == 0)
{
lean_ctor_set(v___x_1990_, 0, v___y_1993_);
v___x_1995_ = v___x_1990_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_1997_; 
v_reuseFailAlloc_1997_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1997_, 0, v___y_1993_);
lean_ctor_set(v_reuseFailAlloc_1997_, 1, v_snd_1988_);
v___x_1995_ = v_reuseFailAlloc_1997_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
uint8_t v_tag_1996_; 
v_tag_1996_ = 0;
struct lean_results_1 _res = {v___x_1995_, v_tag_1996_};
return _res;
}
}
}
}
else
{
lean_dec(v_fst_1983_);
lean_dec_ref_known(v_x_1970_, 3);
struct lean_results_1 _res = {v___y_1985_, v___y_1986_};
return _res;
}
}
else
{
lean_dec_ref_known(v_x_1970_, 3);
lean_dec_ref(v_f_1969_);
struct lean_results_1 _res = {v___y_1981_, v___y_1982_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_2009_; lean_object* v_binderType_2010_; lean_object* v_body_2011_; uint8_t v_binderInfo_2012_; lean_object* v___y_2013_; uint8_t v___y_2014_; 
v_binderName_2009_ = lean_ctor_get(v_x_1970_, 0);
v_binderType_2010_ = lean_ctor_get(v_x_1970_, 1);
v_body_2011_ = lean_ctor_get(v_x_1970_, 2);
v_binderInfo_2012_ = lean_ctor_get_uint8(v_x_1970_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_2010_);
lean_inc_ref(v_f_1969_);
{
struct lean_results_1 _res = l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___lam__0(v_f_1969_, v_binderType_2010_, v___y_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
v___y_2013_ = _res.v0;
v___y_2014_ = _res.v1;
}
if (v___y_2014_ == 0)
{
lean_object* v_fst_2015_; lean_object* v_snd_2016_; lean_object* v___y_2017_; uint8_t v___y_2018_; 
v_fst_2015_ = lean_ctor_get(v___y_2013_, 0);
lean_inc(v_fst_2015_);
v_snd_2016_ = lean_ctor_get(v___y_2013_, 1);
lean_inc(v_snd_2016_);
lean_dec(v___y_2013_);
lean_inc_ref(v_body_2011_);
{
struct lean_results_1 _res = l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___lam__0(v_f_1969_, v_body_2011_, v_snd_2016_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
v___y_2017_ = _res.v0;
v___y_2018_ = _res.v1;
}
if (v___y_2018_ == 0)
{
lean_object* v_fst_2019_; lean_object* v_snd_2020_; lean_object* v___x_2022_; uint8_t v_isShared_2023_; uint8_t v_isSharedCheck_2040_; 
v_fst_2019_ = lean_ctor_get(v___y_2017_, 0);
v_snd_2020_ = lean_ctor_get(v___y_2017_, 1);
v_isSharedCheck_2040_ = !lean_is_exclusive(v___y_2017_);
if (v_isSharedCheck_2040_ == 0)
{
v___x_2022_ = v___y_2017_;
v_isShared_2023_ = v_isSharedCheck_2040_;
goto v_resetjp_2021_;
}
else
{
lean_inc(v_snd_2020_);
lean_inc(v_fst_2019_);
lean_dec(v___y_2017_);
v___x_2022_ = lean_box(0);
v_isShared_2023_ = v_isSharedCheck_2040_;
goto v_resetjp_2021_;
}
v_resetjp_2021_:
{
lean_object* v___y_2025_; size_t v___x_2030_; size_t v___x_2031_; uint8_t v___x_2032_; 
v___x_2030_ = lean_ptr_addr(v_binderType_2010_);
v___x_2031_ = lean_ptr_addr(v_fst_2015_);
v___x_2032_ = lean_usize_dec_eq(v___x_2030_, v___x_2031_);
if (v___x_2032_ == 0)
{
lean_object* v___x_2033_; 
lean_inc(v_binderName_2009_);
lean_dec_ref_known(v_x_1970_, 3);
v___x_2033_ = l_Lean_Expr_lam___override(v_binderName_2009_, v_fst_2015_, v_fst_2019_, v_binderInfo_2012_);
v___y_2025_ = v___x_2033_;
goto v___jp_2024_;
}
else
{
size_t v___x_2034_; size_t v___x_2035_; uint8_t v___x_2036_; 
v___x_2034_ = lean_ptr_addr(v_body_2011_);
v___x_2035_ = lean_ptr_addr(v_fst_2019_);
v___x_2036_ = lean_usize_dec_eq(v___x_2034_, v___x_2035_);
if (v___x_2036_ == 0)
{
lean_object* v___x_2037_; 
lean_inc(v_binderName_2009_);
lean_dec_ref_known(v_x_1970_, 3);
v___x_2037_ = l_Lean_Expr_lam___override(v_binderName_2009_, v_fst_2015_, v_fst_2019_, v_binderInfo_2012_);
v___y_2025_ = v___x_2037_;
goto v___jp_2024_;
}
else
{
uint8_t v___x_2038_; 
v___x_2038_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_2012_, v_binderInfo_2012_);
if (v___x_2038_ == 0)
{
lean_object* v___x_2039_; 
lean_inc(v_binderName_2009_);
lean_dec_ref_known(v_x_1970_, 3);
v___x_2039_ = l_Lean_Expr_lam___override(v_binderName_2009_, v_fst_2015_, v_fst_2019_, v_binderInfo_2012_);
v___y_2025_ = v___x_2039_;
goto v___jp_2024_;
}
else
{
lean_dec(v_fst_2019_);
lean_dec(v_fst_2015_);
v___y_2025_ = v_x_1970_;
goto v___jp_2024_;
}
}
}
v___jp_2024_:
{
lean_object* v___x_2027_; 
if (v_isShared_2023_ == 0)
{
lean_ctor_set(v___x_2022_, 0, v___y_2025_);
v___x_2027_ = v___x_2022_;
goto v_reusejp_2026_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v___y_2025_);
lean_ctor_set(v_reuseFailAlloc_2029_, 1, v_snd_2020_);
v___x_2027_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2026_;
}
v_reusejp_2026_:
{
uint8_t v_tag_2028_; 
v_tag_2028_ = 0;
struct lean_results_1 _res = {v___x_2027_, v_tag_2028_};
return _res;
}
}
}
}
else
{
lean_dec(v_fst_2015_);
lean_dec_ref_known(v_x_1970_, 3);
struct lean_results_1 _res = {v___y_2017_, v___y_2018_};
return _res;
}
}
else
{
lean_dec_ref_known(v_x_1970_, 3);
lean_dec_ref(v_f_1969_);
struct lean_results_1 _res = {v___y_2013_, v___y_2014_};
return _res;
}
}
case 10:
{
lean_object* v_data_2041_; lean_object* v_expr_2042_; lean_object* v___y_2043_; uint8_t v___y_2044_; 
v_data_2041_ = lean_ctor_get(v_x_1970_, 0);
v_expr_2042_ = lean_ctor_get(v_x_1970_, 1);
lean_inc_ref(v_expr_2042_);
{
struct lean_results_1 _res = l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___lam__0(v_f_1969_, v_expr_2042_, v___y_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
v___y_2043_ = _res.v0;
v___y_2044_ = _res.v1;
}
if (v___y_2044_ == 0)
{
lean_object* v_fst_2045_; lean_object* v_snd_2046_; lean_object* v___x_2048_; uint8_t v_isShared_2049_; uint8_t v_isSharedCheck_2060_; 
v_fst_2045_ = lean_ctor_get(v___y_2043_, 0);
v_snd_2046_ = lean_ctor_get(v___y_2043_, 1);
v_isSharedCheck_2060_ = !lean_is_exclusive(v___y_2043_);
if (v_isSharedCheck_2060_ == 0)
{
v___x_2048_ = v___y_2043_;
v_isShared_2049_ = v_isSharedCheck_2060_;
goto v_resetjp_2047_;
}
else
{
lean_inc(v_snd_2046_);
lean_inc(v_fst_2045_);
lean_dec(v___y_2043_);
v___x_2048_ = lean_box(0);
v_isShared_2049_ = v_isSharedCheck_2060_;
goto v_resetjp_2047_;
}
v_resetjp_2047_:
{
lean_object* v___y_2051_; size_t v___x_2056_; size_t v___x_2057_; uint8_t v___x_2058_; 
v___x_2056_ = lean_ptr_addr(v_expr_2042_);
v___x_2057_ = lean_ptr_addr(v_fst_2045_);
v___x_2058_ = lean_usize_dec_eq(v___x_2056_, v___x_2057_);
if (v___x_2058_ == 0)
{
lean_object* v___x_2059_; 
lean_inc(v_data_2041_);
lean_dec_ref_known(v_x_1970_, 2);
v___x_2059_ = l_Lean_Expr_mdata___override(v_data_2041_, v_fst_2045_);
v___y_2051_ = v___x_2059_;
goto v___jp_2050_;
}
else
{
lean_dec(v_fst_2045_);
v___y_2051_ = v_x_1970_;
goto v___jp_2050_;
}
v___jp_2050_:
{
lean_object* v___x_2053_; 
if (v_isShared_2049_ == 0)
{
lean_ctor_set(v___x_2048_, 0, v___y_2051_);
v___x_2053_ = v___x_2048_;
goto v_reusejp_2052_;
}
else
{
lean_object* v_reuseFailAlloc_2055_; 
v_reuseFailAlloc_2055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2055_, 0, v___y_2051_);
lean_ctor_set(v_reuseFailAlloc_2055_, 1, v_snd_2046_);
v___x_2053_ = v_reuseFailAlloc_2055_;
goto v_reusejp_2052_;
}
v_reusejp_2052_:
{
uint8_t v_tag_2054_; 
v_tag_2054_ = 0;
struct lean_results_1 _res = {v___x_2053_, v_tag_2054_};
return _res;
}
}
}
}
else
{
lean_dec_ref_known(v_x_1970_, 2);
struct lean_results_1 _res = {v___y_2043_, v___y_2044_};
return _res;
}
}
case 8:
{
lean_object* v_declName_2061_; lean_object* v_type_2062_; lean_object* v_value_2063_; lean_object* v_body_2064_; uint8_t v_nondep_2065_; lean_object* v___y_2066_; uint8_t v___y_2067_; 
v_declName_2061_ = lean_ctor_get(v_x_1970_, 0);
v_type_2062_ = lean_ctor_get(v_x_1970_, 1);
v_value_2063_ = lean_ctor_get(v_x_1970_, 2);
v_body_2064_ = lean_ctor_get(v_x_1970_, 3);
v_nondep_2065_ = lean_ctor_get_uint8(v_x_1970_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_2062_);
lean_inc_ref(v_f_1969_);
{
struct lean_results_1 _res = l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___lam__0(v_f_1969_, v_type_2062_, v___y_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
v___y_2066_ = _res.v0;
v___y_2067_ = _res.v1;
}
if (v___y_2067_ == 0)
{
lean_object* v_fst_2068_; lean_object* v_snd_2069_; lean_object* v___y_2070_; uint8_t v___y_2071_; 
v_fst_2068_ = lean_ctor_get(v___y_2066_, 0);
lean_inc(v_fst_2068_);
v_snd_2069_ = lean_ctor_get(v___y_2066_, 1);
lean_inc(v_snd_2069_);
lean_dec(v___y_2066_);
lean_inc_ref(v_value_2063_);
lean_inc_ref(v_f_1969_);
{
struct lean_results_1 _res = l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___lam__0(v_f_1969_, v_value_2063_, v_snd_2069_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
v___y_2070_ = _res.v0;
v___y_2071_ = _res.v1;
}
if (v___y_2071_ == 0)
{
lean_object* v_fst_2072_; lean_object* v_snd_2073_; lean_object* v___y_2074_; uint8_t v___y_2075_; 
v_fst_2072_ = lean_ctor_get(v___y_2070_, 0);
lean_inc(v_fst_2072_);
v_snd_2073_ = lean_ctor_get(v___y_2070_, 1);
lean_inc(v_snd_2073_);
lean_dec(v___y_2070_);
lean_inc_ref(v_body_2064_);
{
struct lean_results_1 _res = l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___lam__0(v_f_1969_, v_body_2064_, v_snd_2073_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
v___y_2074_ = _res.v0;
v___y_2075_ = _res.v1;
}
if (v___y_2075_ == 0)
{
lean_object* v_fst_2076_; lean_object* v_snd_2077_; lean_object* v___x_2079_; uint8_t v_isShared_2080_; uint8_t v_isSharedCheck_2099_; 
v_fst_2076_ = lean_ctor_get(v___y_2074_, 0);
v_snd_2077_ = lean_ctor_get(v___y_2074_, 1);
v_isSharedCheck_2099_ = !lean_is_exclusive(v___y_2074_);
if (v_isSharedCheck_2099_ == 0)
{
v___x_2079_ = v___y_2074_;
v_isShared_2080_ = v_isSharedCheck_2099_;
goto v_resetjp_2078_;
}
else
{
lean_inc(v_snd_2077_);
lean_inc(v_fst_2076_);
lean_dec(v___y_2074_);
v___x_2079_ = lean_box(0);
v_isShared_2080_ = v_isSharedCheck_2099_;
goto v_resetjp_2078_;
}
v_resetjp_2078_:
{
lean_object* v___y_2082_; size_t v___x_2087_; size_t v___x_2088_; uint8_t v___x_2089_; 
v___x_2087_ = lean_ptr_addr(v_type_2062_);
v___x_2088_ = lean_ptr_addr(v_fst_2068_);
v___x_2089_ = lean_usize_dec_eq(v___x_2087_, v___x_2088_);
if (v___x_2089_ == 0)
{
lean_object* v___x_2090_; 
lean_inc(v_declName_2061_);
lean_dec_ref_known(v_x_1970_, 4);
v___x_2090_ = l_Lean_Expr_letE___override(v_declName_2061_, v_fst_2068_, v_fst_2072_, v_fst_2076_, v_nondep_2065_);
v___y_2082_ = v___x_2090_;
goto v___jp_2081_;
}
else
{
size_t v___x_2091_; size_t v___x_2092_; uint8_t v___x_2093_; 
v___x_2091_ = lean_ptr_addr(v_value_2063_);
v___x_2092_ = lean_ptr_addr(v_fst_2072_);
v___x_2093_ = lean_usize_dec_eq(v___x_2091_, v___x_2092_);
if (v___x_2093_ == 0)
{
lean_object* v___x_2094_; 
lean_inc(v_declName_2061_);
lean_dec_ref_known(v_x_1970_, 4);
v___x_2094_ = l_Lean_Expr_letE___override(v_declName_2061_, v_fst_2068_, v_fst_2072_, v_fst_2076_, v_nondep_2065_);
v___y_2082_ = v___x_2094_;
goto v___jp_2081_;
}
else
{
size_t v___x_2095_; size_t v___x_2096_; uint8_t v___x_2097_; 
v___x_2095_ = lean_ptr_addr(v_body_2064_);
v___x_2096_ = lean_ptr_addr(v_fst_2076_);
v___x_2097_ = lean_usize_dec_eq(v___x_2095_, v___x_2096_);
if (v___x_2097_ == 0)
{
lean_object* v___x_2098_; 
lean_inc(v_declName_2061_);
lean_dec_ref_known(v_x_1970_, 4);
v___x_2098_ = l_Lean_Expr_letE___override(v_declName_2061_, v_fst_2068_, v_fst_2072_, v_fst_2076_, v_nondep_2065_);
v___y_2082_ = v___x_2098_;
goto v___jp_2081_;
}
else
{
lean_dec(v_fst_2076_);
lean_dec(v_fst_2072_);
lean_dec(v_fst_2068_);
v___y_2082_ = v_x_1970_;
goto v___jp_2081_;
}
}
}
v___jp_2081_:
{
lean_object* v___x_2084_; 
if (v_isShared_2080_ == 0)
{
lean_ctor_set(v___x_2079_, 0, v___y_2082_);
v___x_2084_ = v___x_2079_;
goto v_reusejp_2083_;
}
else
{
lean_object* v_reuseFailAlloc_2086_; 
v_reuseFailAlloc_2086_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2086_, 0, v___y_2082_);
lean_ctor_set(v_reuseFailAlloc_2086_, 1, v_snd_2077_);
v___x_2084_ = v_reuseFailAlloc_2086_;
goto v_reusejp_2083_;
}
v_reusejp_2083_:
{
uint8_t v_tag_2085_; 
v_tag_2085_ = 0;
struct lean_results_1 _res = {v___x_2084_, v_tag_2085_};
return _res;
}
}
}
}
else
{
lean_dec(v_fst_2072_);
lean_dec(v_fst_2068_);
lean_dec_ref_known(v_x_1970_, 4);
struct lean_results_1 _res = {v___y_2074_, v___y_2075_};
return _res;
}
}
else
{
lean_dec(v_fst_2068_);
lean_dec_ref_known(v_x_1970_, 4);
lean_dec_ref(v_f_1969_);
struct lean_results_1 _res = {v___y_2070_, v___y_2071_};
return _res;
}
}
else
{
lean_dec_ref_known(v_x_1970_, 4);
lean_dec_ref(v_f_1969_);
struct lean_results_1 _res = {v___y_2066_, v___y_2067_};
return _res;
}
}
case 5:
{
lean_object* v_fn_2100_; lean_object* v_arg_2101_; lean_object* v___y_2102_; uint8_t v___y_2103_; 
v_fn_2100_ = lean_ctor_get(v_x_1970_, 0);
v_arg_2101_ = lean_ctor_get(v_x_1970_, 1);
lean_inc_ref(v_fn_2100_);
lean_inc_ref(v_f_1969_);
{
struct lean_results_1 _res = l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___lam__0(v_f_1969_, v_fn_2100_, v___y_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
v___y_2102_ = _res.v0;
v___y_2103_ = _res.v1;
}
if (v___y_2103_ == 0)
{
lean_object* v_fst_2104_; lean_object* v_snd_2105_; lean_object* v___y_2106_; uint8_t v___y_2107_; 
v_fst_2104_ = lean_ctor_get(v___y_2102_, 0);
lean_inc(v_fst_2104_);
v_snd_2105_ = lean_ctor_get(v___y_2102_, 1);
lean_inc(v_snd_2105_);
lean_dec(v___y_2102_);
lean_inc_ref(v_arg_2101_);
{
struct lean_results_1 _res = l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___lam__0(v_f_1969_, v_arg_2101_, v_snd_2105_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
v___y_2106_ = _res.v0;
v___y_2107_ = _res.v1;
}
if (v___y_2107_ == 0)
{
lean_object* v_fst_2108_; lean_object* v_snd_2109_; lean_object* v___x_2111_; uint8_t v_isShared_2112_; uint8_t v_isSharedCheck_2127_; 
v_fst_2108_ = lean_ctor_get(v___y_2106_, 0);
v_snd_2109_ = lean_ctor_get(v___y_2106_, 1);
v_isSharedCheck_2127_ = !lean_is_exclusive(v___y_2106_);
if (v_isSharedCheck_2127_ == 0)
{
v___x_2111_ = v___y_2106_;
v_isShared_2112_ = v_isSharedCheck_2127_;
goto v_resetjp_2110_;
}
else
{
lean_inc(v_snd_2109_);
lean_inc(v_fst_2108_);
lean_dec(v___y_2106_);
v___x_2111_ = lean_box(0);
v_isShared_2112_ = v_isSharedCheck_2127_;
goto v_resetjp_2110_;
}
v_resetjp_2110_:
{
lean_object* v___y_2114_; size_t v___x_2119_; size_t v___x_2120_; uint8_t v___x_2121_; 
v___x_2119_ = lean_ptr_addr(v_fn_2100_);
v___x_2120_ = lean_ptr_addr(v_fst_2104_);
v___x_2121_ = lean_usize_dec_eq(v___x_2119_, v___x_2120_);
if (v___x_2121_ == 0)
{
lean_object* v___x_2122_; 
lean_dec_ref_known(v_x_1970_, 2);
v___x_2122_ = l_Lean_Expr_app___override(v_fst_2104_, v_fst_2108_);
v___y_2114_ = v___x_2122_;
goto v___jp_2113_;
}
else
{
size_t v___x_2123_; size_t v___x_2124_; uint8_t v___x_2125_; 
v___x_2123_ = lean_ptr_addr(v_arg_2101_);
v___x_2124_ = lean_ptr_addr(v_fst_2108_);
v___x_2125_ = lean_usize_dec_eq(v___x_2123_, v___x_2124_);
if (v___x_2125_ == 0)
{
lean_object* v___x_2126_; 
lean_dec_ref_known(v_x_1970_, 2);
v___x_2126_ = l_Lean_Expr_app___override(v_fst_2104_, v_fst_2108_);
v___y_2114_ = v___x_2126_;
goto v___jp_2113_;
}
else
{
lean_dec(v_fst_2108_);
lean_dec(v_fst_2104_);
v___y_2114_ = v_x_1970_;
goto v___jp_2113_;
}
}
v___jp_2113_:
{
lean_object* v___x_2116_; 
if (v_isShared_2112_ == 0)
{
lean_ctor_set(v___x_2111_, 0, v___y_2114_);
v___x_2116_ = v___x_2111_;
goto v_reusejp_2115_;
}
else
{
lean_object* v_reuseFailAlloc_2118_; 
v_reuseFailAlloc_2118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2118_, 0, v___y_2114_);
lean_ctor_set(v_reuseFailAlloc_2118_, 1, v_snd_2109_);
v___x_2116_ = v_reuseFailAlloc_2118_;
goto v_reusejp_2115_;
}
v_reusejp_2115_:
{
uint8_t v_tag_2117_; 
v_tag_2117_ = 0;
struct lean_results_1 _res = {v___x_2116_, v_tag_2117_};
return _res;
}
}
}
}
else
{
lean_dec(v_fst_2104_);
lean_dec_ref_known(v_x_1970_, 2);
struct lean_results_1 _res = {v___y_2106_, v___y_2107_};
return _res;
}
}
else
{
lean_dec_ref_known(v_x_1970_, 2);
lean_dec_ref(v_f_1969_);
struct lean_results_1 _res = {v___y_2102_, v___y_2103_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_2128_; lean_object* v_idx_2129_; lean_object* v_struct_2130_; lean_object* v___y_2131_; uint8_t v___y_2132_; 
v_typeName_2128_ = lean_ctor_get(v_x_1970_, 0);
v_idx_2129_ = lean_ctor_get(v_x_1970_, 1);
v_struct_2130_ = lean_ctor_get(v_x_1970_, 2);
lean_inc_ref(v_struct_2130_);
{
struct lean_results_1 _res = l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___lam__0(v_f_1969_, v_struct_2130_, v___y_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
v___y_2131_ = _res.v0;
v___y_2132_ = _res.v1;
}
if (v___y_2132_ == 0)
{
lean_object* v_fst_2133_; lean_object* v_snd_2134_; lean_object* v___x_2136_; uint8_t v_isShared_2137_; uint8_t v_isSharedCheck_2148_; 
v_fst_2133_ = lean_ctor_get(v___y_2131_, 0);
v_snd_2134_ = lean_ctor_get(v___y_2131_, 1);
v_isSharedCheck_2148_ = !lean_is_exclusive(v___y_2131_);
if (v_isSharedCheck_2148_ == 0)
{
v___x_2136_ = v___y_2131_;
v_isShared_2137_ = v_isSharedCheck_2148_;
goto v_resetjp_2135_;
}
else
{
lean_inc(v_snd_2134_);
lean_inc(v_fst_2133_);
lean_dec(v___y_2131_);
v___x_2136_ = lean_box(0);
v_isShared_2137_ = v_isSharedCheck_2148_;
goto v_resetjp_2135_;
}
v_resetjp_2135_:
{
lean_object* v___y_2139_; size_t v___x_2144_; size_t v___x_2145_; uint8_t v___x_2146_; 
v___x_2144_ = lean_ptr_addr(v_struct_2130_);
v___x_2145_ = lean_ptr_addr(v_fst_2133_);
v___x_2146_ = lean_usize_dec_eq(v___x_2144_, v___x_2145_);
if (v___x_2146_ == 0)
{
lean_object* v___x_2147_; 
lean_inc(v_idx_2129_);
lean_inc(v_typeName_2128_);
lean_dec_ref_known(v_x_1970_, 3);
v___x_2147_ = l_Lean_Expr_proj___override(v_typeName_2128_, v_idx_2129_, v_fst_2133_);
v___y_2139_ = v___x_2147_;
goto v___jp_2138_;
}
else
{
lean_dec(v_fst_2133_);
v___y_2139_ = v_x_1970_;
goto v___jp_2138_;
}
v___jp_2138_:
{
lean_object* v___x_2141_; 
if (v_isShared_2137_ == 0)
{
lean_ctor_set(v___x_2136_, 0, v___y_2139_);
v___x_2141_ = v___x_2136_;
goto v_reusejp_2140_;
}
else
{
lean_object* v_reuseFailAlloc_2143_; 
v_reuseFailAlloc_2143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2143_, 0, v___y_2139_);
lean_ctor_set(v_reuseFailAlloc_2143_, 1, v_snd_2134_);
v___x_2141_ = v_reuseFailAlloc_2143_;
goto v_reusejp_2140_;
}
v_reusejp_2140_:
{
uint8_t v_tag_2142_; 
v_tag_2142_ = 0;
struct lean_results_1 _res = {v___x_2141_, v_tag_2142_};
return _res;
}
}
}
}
else
{
lean_dec_ref_known(v_x_1970_, 3);
struct lean_results_1 _res = {v___y_2131_, v___y_2132_};
return _res;
}
}
default: 
{
lean_object* v___x_2149_; uint8_t v_tag_2150_; 
lean_dec_ref(v_f_1969_);
v___x_2149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2149_, 0, v_x_1970_);
lean_ctor_set(v___x_2149_, 1, v___y_1971_);
v_tag_2150_ = 0;
struct lean_results_1 _res = {v___x_2149_, v_tag_2150_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg___boxed(lean_object* v_f_2151_, lean_object* v_x_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_){
_start:
{
lean_object* v_res_2159_; 
{
struct lean_results_1 _res = l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg(v_f_2151_, v_x_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_);
v_res_2159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2159_, 0, _res.v0);
}
lean_dec(v___y_2157_);
lean_dec_ref(v___y_2156_);
lean_dec(v___y_2155_);
lean_dec_ref(v___y_2154_);
return v_res_2159_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3___redArg(lean_object* v_f_2160_, lean_object* v_init_2161_, lean_object* v_e_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_){
_start:
{
lean_object* v___y_2168_; uint8_t v___y_2169_; 
{
struct lean_results_1 _res = l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg(v_f_2160_, v_e_2162_, v_init_2161_, v___y_2163_, v___y_2164_, v___y_2165_, v___y_2166_);
v___y_2168_ = _res.v0;
v___y_2169_ = _res.v1;
}
if (v___y_2169_ == 0)
{
lean_object* v_snd_2170_; uint8_t v_tag_2171_; 
v_snd_2170_ = lean_ctor_get(v___y_2168_, 1);
lean_inc(v_snd_2170_);
lean_dec(v___y_2168_);
v_tag_2171_ = 0;
struct lean_results_1 _res = {v_snd_2170_, v_tag_2171_};
return _res;
}
else
{
uint8_t v_tag_2172_; 
v_tag_2172_ = 1;
struct lean_results_1 _res = {v___y_2168_, v_tag_2172_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3___redArg___boxed(lean_object* v_f_2173_, lean_object* v_init_2174_, lean_object* v_e_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_){
_start:
{
lean_object* v_res_2181_; 
{
struct lean_results_1 _res = l_Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3___redArg(v_f_2173_, v_init_2174_, v_e_2175_, v___y_2176_, v___y_2177_, v___y_2178_, v___y_2179_);
v_res_2181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2181_, 0, _res.v0);
}
lean_dec(v___y_2179_);
lean_dec_ref(v___y_2178_);
lean_dec(v___y_2177_);
lean_dec_ref(v___y_2176_);
return v_res_2181_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__0___redArg(lean_object* v_op_2184_, lean_object* v_as_2185_, size_t v_i_2186_, size_t v_stop_2187_, lean_object* v_b_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_){
_start:
{
uint8_t v___x_2194_; 
v___x_2194_ = lean_usize_dec_eq(v_i_2186_, v_stop_2187_);
if (v___x_2194_ == 0)
{
lean_object* v___x_2195_; lean_object* v___x_2196_; 
v___x_2195_ = lean_array_uget_borrowed(v_as_2185_, v_i_2186_);
lean_inc(v___x_2195_);
v___x_2196_ = lean_infer_type(v___x_2195_, v___y_2189_, v___y_2190_, v___y_2191_, v___y_2192_);
if (lean_ptr_tag(v___x_2196_) == 0)
{
lean_object* v_a_2197_; lean_object* v___y_2198_; uint8_t v___y_2199_; 
v_a_2197_ = lean_ctor_get(v___x_2196_, 0);
lean_inc(v_a_2197_);
lean_dec_ref_known(v___x_2196_, 1);
lean_inc_ref(v_op_2184_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg(v_op_2184_, v_a_2197_, v___y_2189_, v___y_2190_, v___y_2191_, v___y_2192_);
v___y_2198_ = _res.v0;
v___y_2199_ = _res.v1;
}
if (v___y_2199_ == 0)
{
lean_object* v___x_2200_; size_t v___x_2201_; size_t v___x_2202_; 
v___x_2200_ = l_Array_append___redArg(v_b_2188_, v___y_2198_);
lean_dec(v___y_2198_);
v___x_2201_ = ((size_t)1ULL);
v___x_2202_ = lean_usize_add(v_i_2186_, v___x_2201_);
v_i_2186_ = v___x_2202_;
v_b_2188_ = v___x_2200_;
goto _start;
}
else
{
lean_dec_ref(v_b_2188_);
lean_dec_ref(v_op_2184_);
struct lean_results_1 _res = {v___y_2198_, v___y_2199_};
return _res;
}
}
else
{
lean_object* v_a_2205_; uint8_t v_tag_2206_; 
lean_dec_ref(v_b_2188_);
lean_dec_ref(v_op_2184_);
v_a_2205_ = lean_ctor_get(v___x_2196_, 0);
lean_inc(v_a_2205_);
lean_dec_ref_known(v___x_2196_, 1);
v_tag_2206_ = 1;
struct lean_results_1 _res = {v_a_2205_, v_tag_2206_};
return _res;
}
}
else
{
uint8_t v_tag_2207_; 
lean_dec_ref(v_op_2184_);
v_tag_2207_ = 0;
struct lean_results_1 _res = {v_b_2188_, v_tag_2207_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___lam__0(lean_object* v_op_2208_, lean_object* v_args_2209_, lean_object* v_body_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_){
_start:
{
lean_object* v___y_2216_; uint8_t v___y_2217_; 
lean_inc_ref(v_op_2208_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg(v_op_2208_, v_body_2210_, v___y_2211_, v___y_2212_, v___y_2213_, v___y_2214_);
v___y_2216_ = _res.v0;
v___y_2217_ = _res.v1;
}
if (v___y_2217_ == 0)
{
lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; uint8_t v___x_2221_; 
v___x_2218_ = l_Array_reverse___redArg(v___y_2216_);
v___x_2219_ = lean_unsigned_to_nat(0u);
v___x_2220_ = lean_array_get_size(v_args_2209_);
v___x_2221_ = lean_nat_dec_lt(v___x_2219_, v___x_2220_);
if (v___x_2221_ == 0)
{
uint8_t v_tag_2222_; 
lean_dec_ref(v_op_2208_);
v_tag_2222_ = 0;
struct lean_results_1 _res = {v___x_2218_, v_tag_2222_};
return _res;
}
else
{
size_t v___x_2223_; size_t v___x_2224_; 
v___x_2223_ = ((size_t)0ULL);
v___x_2224_ = lean_usize_of_nat(v___x_2220_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__0___redArg(v_op_2208_, v_args_2209_, v___x_2223_, v___x_2224_, v___x_2218_, v___y_2211_, v___y_2212_, v___y_2213_, v___y_2214_);
}
}
else
{
lean_dec_ref(v_op_2208_);
struct lean_results_1 _res = {v___y_2216_, v___y_2217_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___lam__0___boxed(lean_object* v_op_2227_, lean_object* v_args_2228_, lean_object* v_body_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_){
_start:
{
lean_object* v_res_2235_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___lam__0(v_op_2227_, v_args_2228_, v_body_2229_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_);
v_res_2235_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2235_, 0, _res.v0);
}
lean_dec(v___y_2233_);
lean_dec_ref(v___y_2232_);
lean_dec(v___y_2231_);
lean_dec_ref(v___y_2230_);
lean_dec_ref(v_args_2228_);
return v_res_2235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___lam__3___boxed(lean_object* v_op_2236_, lean_object* v_a_2237_, lean_object* v_f_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_){
_start:
{
lean_object* v_res_2244_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___lam__3(v_op_2236_, v_a_2237_, v_f_2238_, v___y_2239_, v___y_2240_, v___y_2241_, v___y_2242_);
v_res_2244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2244_, 0, _res.v0);
}
lean_dec(v___y_2242_);
lean_dec_ref(v___y_2241_);
lean_dec(v___y_2240_);
lean_dec_ref(v___y_2239_);
return v_res_2244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg(lean_object* v_op_2245_, lean_object* v_e_2246_, lean_object* v_a_2247_, lean_object* v_a_2248_, lean_object* v_a_2249_, lean_object* v_a_2250_){
_start:
{
switch(lean_ptr_tag(v_e_2246_))
{
case 0:
{
lean_object* v___x_2252_; uint8_t v_tag_2253_; 
lean_dec_ref_known(v_e_2246_, 1);
lean_dec_ref(v_op_2245_);
v___x_2252_ = ((lean_object*)(l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___closed__0));
v_tag_2253_ = 0;
struct lean_results_1 _res = {v___x_2252_, v_tag_2253_};
return _res;
}
case 7:
{
lean_object* v___f_2254_; uint8_t v___x_2255_; 
v___f_2254_ = lean_alloc_closure((void*)(l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2254_, 0, v_op_2245_);
v___x_2255_ = 0;
return l_Lean_Meta_forallTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__1___redArg(v_e_2246_, v___f_2254_, v___x_2255_, v_a_2247_, v_a_2248_, v_a_2249_, v_a_2250_);
}
case 6:
{
lean_object* v___f_2258_; uint8_t v___x_2259_; uint8_t v___x_2260_; 
v___f_2258_ = lean_alloc_closure((void*)(l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2258_, 0, v_op_2245_);
v___x_2259_ = 0;
v___x_2260_ = 1;
return l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__2___redArg(v_e_2246_, v___f_2258_, v___x_2259_, v___x_2260_, v_a_2247_, v_a_2248_, v_a_2249_, v_a_2250_);
}
case 8:
{
lean_object* v___f_2263_; uint8_t v___x_2264_; uint8_t v___x_2265_; 
v___f_2263_ = lean_alloc_closure((void*)(l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2263_, 0, v_op_2245_);
v___x_2264_ = 0;
v___x_2265_ = 1;
return l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__2___redArg(v_e_2246_, v___f_2263_, v___x_2264_, v___x_2265_, v_a_2247_, v_a_2248_, v_a_2249_, v_a_2250_);
}
default: 
{
lean_object* v___f_2268_; lean_object* v___x_2269_; 
lean_inc_ref(v_op_2245_);
v___f_2268_ = lean_alloc_closure((void*)(l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___lam__3___boxed), 8, 1);
lean_closure_set(v___f_2268_, 0, v_op_2245_);
lean_inc(v_a_2250_);
lean_inc_ref(v_a_2249_);
lean_inc(v_a_2248_);
lean_inc_ref(v_a_2247_);
lean_inc_ref(v_e_2246_);
v___x_2269_ = lean_apply_6(v_op_2245_, v_e_2246_, v_a_2247_, v_a_2248_, v_a_2249_, v_a_2250_, lean_box(0));
if (lean_ptr_tag(v___x_2269_) == 0)
{
lean_object* v_a_2270_; lean_object* v___x_2271_; 
v_a_2270_ = lean_ctor_get(v___x_2269_, 0);
lean_inc(v_a_2270_);
lean_dec_ref_known(v___x_2269_, 1);
v___x_2271_ = l_Array_reverse___redArg(v_a_2270_);
return l_Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3___redArg(v___f_2268_, v___x_2271_, v_e_2246_, v_a_2247_, v_a_2248_, v_a_2249_, v_a_2250_);
}
else
{
lean_dec_ref(v___f_2268_);
lean_dec_ref(v_e_2246_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2269_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2269_);
lean_dec_ref(v___x_2269_);
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___lam__3(lean_object* v_op_2274_, lean_object* v_a_2275_, lean_object* v_f_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_){
_start:
{
lean_object* v___y_2282_; uint8_t v___y_2283_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg(v_op_2274_, v_f_2276_, v___y_2277_, v___y_2278_, v___y_2279_, v___y_2280_);
v___y_2282_ = _res.v0;
v___y_2283_ = _res.v1;
}
if (v___y_2283_ == 0)
{
lean_object* v___x_2284_; uint8_t v_tag_2285_; 
v___x_2284_ = l_Array_append___redArg(v_a_2275_, v___y_2282_);
lean_dec(v___y_2282_);
v_tag_2285_ = 0;
struct lean_results_1 _res = {v___x_2284_, v_tag_2285_};
return _res;
}
else
{
lean_dec_ref(v_a_2275_);
struct lean_results_1 _res = {v___y_2282_, v___y_2283_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__0___redArg___boxed(lean_object* v_op_2286_, lean_object* v_as_2287_, lean_object* v_i_2288_, lean_object* v_stop_2289_, lean_object* v_b_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_, lean_object* v___y_2294_, lean_object* v___y_2295_){
_start:
{
size_t v_i_boxed_2296_; size_t v_stop_boxed_2297_; lean_object* v_res_2298_; 
v_i_boxed_2296_ = lean_unbox_usize(v_i_2288_);
lean_dec(v_i_2288_);
v_stop_boxed_2297_ = lean_unbox_usize(v_stop_2289_);
lean_dec(v_stop_2289_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__0___redArg(v_op_2286_, v_as_2287_, v_i_boxed_2296_, v_stop_boxed_2297_, v_b_2290_, v___y_2291_, v___y_2292_, v___y_2293_, v___y_2294_);
v_res_2298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2298_, 0, _res.v0);
}
lean_dec(v___y_2294_);
lean_dec_ref(v___y_2293_);
lean_dec(v___y_2292_);
lean_dec_ref(v___y_2291_);
lean_dec_ref(v_as_2287_);
return v_res_2298_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg___boxed(lean_object* v_op_2299_, lean_object* v_e_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_){
_start:
{
lean_object* v_res_2306_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg(v_op_2299_, v_e_2300_, v_a_2301_, v_a_2302_, v_a_2303_, v_a_2304_);
v_res_2306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2306_, 0, _res.v0);
}
lean_dec(v_a_2304_);
lean_dec_ref(v_a_2303_);
lean_dec(v_a_2302_);
lean_dec_ref(v_a_2301_);
return v_res_2306_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_getSubexpressionMatches(lean_object* v_00_u03b1_2307_, lean_object* v_op_2308_, lean_object* v_e_2309_, lean_object* v_a_2310_, lean_object* v_a_2311_, lean_object* v_a_2312_, lean_object* v_a_2313_){
_start:
{
return l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg(v_op_2308_, v_e_2309_, v_a_2310_, v_a_2311_, v_a_2312_, v_a_2313_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_getSubexpressionMatches___boxed(lean_object* v_00_u03b1_2317_, lean_object* v_op_2318_, lean_object* v_e_2319_, lean_object* v_a_2320_, lean_object* v_a_2321_, lean_object* v_a_2322_, lean_object* v_a_2323_, lean_object* v_a_2324_){
_start:
{
lean_object* v_res_2325_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_getSubexpressionMatches(v_00_u03b1_2317_, v_op_2318_, v_e_2319_, v_a_2320_, v_a_2321_, v_a_2322_, v_a_2323_);
v_res_2325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2325_, 0, _res.v0);
}
lean_dec(v_a_2323_);
lean_dec_ref(v_a_2322_);
lean_dec(v_a_2321_);
lean_dec_ref(v_a_2320_);
return v_res_2325_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__0(lean_object* v_00_u03b1_2326_, lean_object* v_op_2327_, lean_object* v_as_2328_, size_t v_i_2329_, size_t v_stop_2330_, lean_object* v_b_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__0___redArg(v_op_2327_, v_as_2328_, v_i_2329_, v_stop_2330_, v_b_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__0___boxed(lean_object* v_00_u03b1_2339_, lean_object* v_op_2340_, lean_object* v_as_2341_, lean_object* v_i_2342_, lean_object* v_stop_2343_, lean_object* v_b_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_){
_start:
{
size_t v_i_boxed_2350_; size_t v_stop_boxed_2351_; lean_object* v_res_2352_; 
v_i_boxed_2350_ = lean_unbox_usize(v_i_2342_);
lean_dec(v_i_2342_);
v_stop_boxed_2351_ = lean_unbox_usize(v_stop_2343_);
lean_dec(v_stop_2343_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__0(v_00_u03b1_2339_, v_op_2340_, v_as_2341_, v_i_boxed_2350_, v_stop_boxed_2351_, v_b_2344_, v___y_2345_, v___y_2346_, v___y_2347_, v___y_2348_);
v_res_2352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2352_, 0, _res.v0);
}
lean_dec(v___y_2348_);
lean_dec_ref(v___y_2347_);
lean_dec(v___y_2346_);
lean_dec_ref(v___y_2345_);
lean_dec_ref(v_as_2341_);
return v_res_2352_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3(lean_object* v_00_u03b1_2353_, lean_object* v_f_2354_, lean_object* v_x_2355_, lean_object* v___y_2356_, lean_object* v___y_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_){
_start:
{
return l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___redArg(v_f_2354_, v_x_2355_, v___y_2356_, v___y_2357_, v___y_2358_, v___y_2359_, v___y_2360_);
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3___boxed(lean_object* v_00_u03b1_2364_, lean_object* v_f_2365_, lean_object* v_x_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_){
_start:
{
lean_object* v_res_2373_; 
{
struct lean_results_1 _res = l_Lean_Expr_traverseChildren___at___00Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3_spec__3(v_00_u03b1_2364_, v_f_2365_, v_x_2366_, v___y_2367_, v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_);
v_res_2373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2373_, 0, _res.v0);
}
lean_dec(v___y_2371_);
lean_dec_ref(v___y_2370_);
lean_dec(v___y_2369_);
lean_dec_ref(v___y_2368_);
return v_res_2373_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3(lean_object* v_00_u03b1_2374_, lean_object* v_f_2375_, lean_object* v_init_2376_, lean_object* v_e_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_){
_start:
{
return l_Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3___redArg(v_f_2375_, v_init_2376_, v_e_2377_, v___y_2378_, v___y_2379_, v___y_2380_, v___y_2381_);
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3___boxed(lean_object* v_00_u03b1_2385_, lean_object* v_f_2386_, lean_object* v_init_2387_, lean_object* v_e_2388_, lean_object* v___y_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_){
_start:
{
lean_object* v_res_2394_; 
{
struct lean_results_1 _res = l_Lean_Expr_foldlM___at___00Lean_Meta_Rewrites_getSubexpressionMatches_spec__3(v_00_u03b1_2385_, v_f_2386_, v_init_2387_, v_e_2388_, v___y_2389_, v___y_2390_, v___y_2391_, v___y_2392_);
v_res_2394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2394_, 0, _res.v0);
}
lean_dec(v___y_2392_);
lean_dec_ref(v___y_2391_);
lean_dec(v___y_2390_);
lean_dec_ref(v___y_2389_);
return v_res_2394_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__3(size_t v_sz_2395_, size_t v_i_2396_, lean_object* v_bs_2397_){
_start:
{
uint8_t v___x_2398_; 
v___x_2398_ = lean_usize_dec_lt(v_i_2396_, v_sz_2395_);
if (v___x_2398_ == 0)
{
return v_bs_2397_;
}
else
{
lean_object* v_v_2399_; lean_object* v_fst_2400_; lean_object* v_snd_2401_; lean_object* v___x_2403_; uint8_t v_isShared_2404_; uint8_t v_isSharedCheck_2415_; 
v_v_2399_ = lean_array_uget(v_bs_2397_, v_i_2396_);
v_fst_2400_ = lean_ctor_get(v_v_2399_, 0);
v_snd_2401_ = lean_ctor_get(v_v_2399_, 1);
v_isSharedCheck_2415_ = !lean_is_exclusive(v_v_2399_);
if (v_isSharedCheck_2415_ == 0)
{
v___x_2403_ = v_v_2399_;
v_isShared_2404_ = v_isSharedCheck_2415_;
goto v_resetjp_2402_;
}
else
{
lean_inc(v_snd_2401_);
lean_inc(v_fst_2400_);
lean_dec(v_v_2399_);
v___x_2403_ = lean_box(0);
v_isShared_2404_ = v_isSharedCheck_2415_;
goto v_resetjp_2402_;
}
v_resetjp_2402_:
{
lean_object* v___x_2405_; lean_object* v_bs_x27_2406_; lean_object* v___x_2407_; lean_object* v___x_2409_; 
v___x_2405_ = lean_unsigned_to_nat(0u);
v_bs_x27_2406_ = lean_array_uset(v_bs_2397_, v_i_2396_, v___x_2405_);
v___x_2407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2407_, 0, v_fst_2400_);
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 0, v___x_2407_);
v___x_2409_ = v___x_2403_;
goto v_reusejp_2408_;
}
else
{
lean_object* v_reuseFailAlloc_2414_; 
v_reuseFailAlloc_2414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2414_, 0, v___x_2407_);
lean_ctor_set(v_reuseFailAlloc_2414_, 1, v_snd_2401_);
v___x_2409_ = v_reuseFailAlloc_2414_;
goto v_reusejp_2408_;
}
v_reusejp_2408_:
{
size_t v___x_2410_; size_t v___x_2411_; lean_object* v___x_2412_; 
v___x_2410_ = ((size_t)1ULL);
v___x_2411_ = lean_usize_add(v_i_2396_, v___x_2410_);
v___x_2412_ = lean_array_uset(v_bs_x27_2406_, v_i_2396_, v___x_2409_);
v_i_2396_ = v___x_2411_;
v_bs_2397_ = v___x_2412_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__3___boxed(lean_object* v_sz_2416_, lean_object* v_i_2417_, lean_object* v_bs_2418_){
_start:
{
size_t v_sz_boxed_2419_; size_t v_i_boxed_2420_; lean_object* v_res_2421_; 
v_sz_boxed_2419_ = lean_unbox_usize(v_sz_2416_);
lean_dec(v_sz_2416_);
v_i_boxed_2420_ = lean_unbox_usize(v_i_2417_);
lean_dec(v_i_2417_);
v_res_2421_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__3(v_sz_boxed_2419_, v_i_boxed_2420_, v_bs_2418_);
return v_res_2421_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_InsertionSort_0__Array_insertionSort_swapLoop___at___00__private_Init_Data_Array_InsertionSort_0__Array_insertionSort_traverse___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__0_spec__0___redArg(lean_object* v_xs_2422_, lean_object* v_j_2423_){
_start:
{
lean_object* v_zero_2424_; uint8_t v_isZero_2425_; 
v_zero_2424_ = lean_unsigned_to_nat(0u);
v_isZero_2425_ = lean_nat_dec_eq(v_j_2423_, v_zero_2424_);
if (v_isZero_2425_ == 1)
{
lean_dec(v_j_2423_);
return v_xs_2422_;
}
else
{
lean_object* v___x_2426_; lean_object* v_snd_2427_; lean_object* v_snd_2428_; lean_object* v_one_2429_; lean_object* v_n_2430_; lean_object* v___x_2431_; lean_object* v_snd_2432_; lean_object* v_snd_2433_; uint8_t v___x_2434_; 
v___x_2426_ = lean_array_fget_borrowed(v_xs_2422_, v_j_2423_);
v_snd_2427_ = lean_ctor_get(v___x_2426_, 1);
v_snd_2428_ = lean_ctor_get(v_snd_2427_, 1);
v_one_2429_ = lean_unsigned_to_nat(1u);
v_n_2430_ = lean_nat_sub(v_j_2423_, v_one_2429_);
v___x_2431_ = lean_array_fget_borrowed(v_xs_2422_, v_n_2430_);
v_snd_2432_ = lean_ctor_get(v___x_2431_, 1);
v_snd_2433_ = lean_ctor_get(v_snd_2432_, 1);
v___x_2434_ = lean_nat_dec_lt(v_snd_2433_, v_snd_2428_);
if (v___x_2434_ == 0)
{
lean_dec(v_n_2430_);
lean_dec(v_j_2423_);
return v_xs_2422_;
}
else
{
lean_object* v___x_2435_; 
v___x_2435_ = lean_array_fswap(v_xs_2422_, v_j_2423_, v_n_2430_);
lean_dec(v_j_2423_);
v_xs_2422_ = v___x_2435_;
v_j_2423_ = v_n_2430_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_InsertionSort_0__Array_insertionSort_traverse___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__0(lean_object* v_xs_2437_, lean_object* v_i_2438_, lean_object* v_fuel_2439_){
_start:
{
lean_object* v_zero_2440_; uint8_t v_isZero_2441_; 
v_zero_2440_ = lean_unsigned_to_nat(0u);
v_isZero_2441_ = lean_nat_dec_eq(v_fuel_2439_, v_zero_2440_);
if (v_isZero_2441_ == 1)
{
lean_dec(v_fuel_2439_);
lean_dec(v_i_2438_);
return v_xs_2437_;
}
else
{
lean_object* v___x_2442_; uint8_t v___x_2443_; 
v___x_2442_ = lean_array_get_size(v_xs_2437_);
v___x_2443_ = lean_nat_dec_lt(v_i_2438_, v___x_2442_);
if (v___x_2443_ == 0)
{
lean_dec(v_fuel_2439_);
lean_dec(v_i_2438_);
return v_xs_2437_;
}
else
{
lean_object* v_one_2444_; lean_object* v_n_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; 
v_one_2444_ = lean_unsigned_to_nat(1u);
v_n_2445_ = lean_nat_sub(v_fuel_2439_, v_one_2444_);
lean_dec(v_fuel_2439_);
lean_inc(v_i_2438_);
v___x_2446_ = l___private_Init_Data_Array_InsertionSort_0__Array_insertionSort_swapLoop___at___00__private_Init_Data_Array_InsertionSort_0__Array_insertionSort_traverse___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__0_spec__0___redArg(v_xs_2437_, v_i_2438_);
v___x_2447_ = lean_nat_add(v_i_2438_, v_one_2444_);
lean_dec(v_i_2438_);
v_xs_2437_ = v___x_2446_;
v_i_2438_ = v___x_2447_;
v_fuel_2439_ = v_n_2445_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__2(size_t v_sz_2449_, size_t v_i_2450_, lean_object* v_bs_2451_){
_start:
{
uint8_t v___x_2452_; 
v___x_2452_ = lean_usize_dec_lt(v_i_2450_, v_sz_2449_);
if (v___x_2452_ == 0)
{
return v_bs_2451_;
}
else
{
lean_object* v_v_2453_; lean_object* v_fst_2454_; lean_object* v_snd_2455_; lean_object* v___x_2457_; uint8_t v_isShared_2458_; uint8_t v_isSharedCheck_2469_; 
v_v_2453_ = lean_array_uget(v_bs_2451_, v_i_2450_);
v_fst_2454_ = lean_ctor_get(v_v_2453_, 0);
v_snd_2455_ = lean_ctor_get(v_v_2453_, 1);
v_isSharedCheck_2469_ = !lean_is_exclusive(v_v_2453_);
if (v_isSharedCheck_2469_ == 0)
{
v___x_2457_ = v_v_2453_;
v_isShared_2458_ = v_isSharedCheck_2469_;
goto v_resetjp_2456_;
}
else
{
lean_inc(v_snd_2455_);
lean_inc(v_fst_2454_);
lean_dec(v_v_2453_);
v___x_2457_ = lean_box(0);
v_isShared_2458_ = v_isSharedCheck_2469_;
goto v_resetjp_2456_;
}
v_resetjp_2456_:
{
lean_object* v___x_2459_; lean_object* v_bs_x27_2460_; lean_object* v___x_2461_; lean_object* v___x_2463_; 
v___x_2459_ = lean_unsigned_to_nat(0u);
v_bs_x27_2460_ = lean_array_uset(v_bs_2451_, v_i_2450_, v___x_2459_);
v___x_2461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2461_, 0, v_fst_2454_);
if (v_isShared_2458_ == 0)
{
lean_ctor_set(v___x_2457_, 0, v___x_2461_);
v___x_2463_ = v___x_2457_;
goto v_reusejp_2462_;
}
else
{
lean_object* v_reuseFailAlloc_2468_; 
v_reuseFailAlloc_2468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2468_, 0, v___x_2461_);
lean_ctor_set(v_reuseFailAlloc_2468_, 1, v_snd_2455_);
v___x_2463_ = v_reuseFailAlloc_2468_;
goto v_reusejp_2462_;
}
v_reusejp_2462_:
{
size_t v___x_2464_; size_t v___x_2465_; lean_object* v___x_2466_; 
v___x_2464_ = ((size_t)1ULL);
v___x_2465_ = lean_usize_add(v_i_2450_, v___x_2464_);
v___x_2466_ = lean_array_uset(v_bs_x27_2460_, v_i_2450_, v___x_2463_);
v_i_2450_ = v___x_2465_;
v_bs_2451_ = v___x_2466_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__2___boxed(lean_object* v_sz_2470_, lean_object* v_i_2471_, lean_object* v_bs_2472_){
_start:
{
size_t v_sz_boxed_2473_; size_t v_i_boxed_2474_; lean_object* v_res_2475_; 
v_sz_boxed_2473_ = lean_unbox_usize(v_sz_2470_);
lean_dec(v_sz_2470_);
v_i_boxed_2474_ = lean_unbox_usize(v_i_2471_);
lean_dec(v_i_2471_);
v_res_2475_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__2(v_sz_boxed_2473_, v_i_boxed_2474_, v_bs_2472_);
return v_res_2475_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__1___redArg(lean_object* v_forbidden_2476_, lean_object* v_as_2477_, size_t v_sz_2478_, size_t v_i_2479_, lean_object* v_b_2480_){
_start:
{
lean_object* v_a_2483_; uint8_t v___x_2488_; 
v___x_2488_ = lean_usize_dec_lt(v_i_2479_, v_sz_2478_);
if (v___x_2488_ == 0)
{
uint8_t v_tag_2489_; 
v_tag_2489_ = 0;
struct lean_results_1 _res = {v_b_2480_, v_tag_2489_};
return _res;
}
else
{
lean_object* v_a_2490_; lean_object* v_snd_2491_; lean_object* v_snd_2492_; lean_object* v_fst_2493_; lean_object* v_fst_2494_; lean_object* v_fst_2495_; lean_object* v___x_2497_; uint8_t v_isShared_2498_; uint8_t v_isSharedCheck_2543_; 
v_a_2490_ = lean_array_uget_borrowed(v_as_2477_, v_i_2479_);
v_snd_2491_ = lean_ctor_get(v_a_2490_, 1);
v_snd_2492_ = lean_ctor_get(v_b_2480_, 1);
lean_inc(v_snd_2492_);
v_fst_2493_ = lean_ctor_get(v_a_2490_, 0);
v_fst_2494_ = lean_ctor_get(v_snd_2491_, 0);
v_fst_2495_ = lean_ctor_get(v_b_2480_, 0);
v_isSharedCheck_2543_ = !lean_is_exclusive(v_b_2480_);
if (v_isSharedCheck_2543_ == 0)
{
lean_object* v_unused_2544_; 
v_unused_2544_ = lean_ctor_get(v_b_2480_, 1);
lean_dec(v_unused_2544_);
v___x_2497_ = v_b_2480_;
v_isShared_2498_ = v_isSharedCheck_2543_;
goto v_resetjp_2496_;
}
else
{
lean_inc(v_fst_2495_);
lean_dec(v_b_2480_);
v___x_2497_ = lean_box(0);
v_isShared_2498_ = v_isSharedCheck_2543_;
goto v_resetjp_2496_;
}
v_resetjp_2496_:
{
lean_object* v_fst_2499_; lean_object* v_snd_2500_; lean_object* v___x_2502_; uint8_t v_isShared_2503_; uint8_t v_isSharedCheck_2542_; 
v_fst_2499_ = lean_ctor_get(v_snd_2492_, 0);
v_snd_2500_ = lean_ctor_get(v_snd_2492_, 1);
v_isSharedCheck_2542_ = !lean_is_exclusive(v_snd_2492_);
if (v_isSharedCheck_2542_ == 0)
{
v___x_2502_ = v_snd_2492_;
v_isShared_2503_ = v_isSharedCheck_2542_;
goto v_resetjp_2501_;
}
else
{
lean_inc(v_snd_2500_);
lean_inc(v_fst_2499_);
lean_dec(v_snd_2492_);
v___x_2502_ = lean_box(0);
v_isShared_2503_ = v_isSharedCheck_2542_;
goto v_resetjp_2501_;
}
v_resetjp_2501_:
{
uint8_t v___x_2504_; 
v___x_2504_ = l_Lean_NameSet_contains(v_forbidden_2476_, v_fst_2493_);
if (v___x_2504_ == 0)
{
uint8_t v___x_2505_; 
v___x_2505_ = lean_unbox(v_fst_2494_);
if (v___x_2505_ == 0)
{
uint8_t v___x_2506_; 
v___x_2506_ = l_Lean_NameSet_contains(v_fst_2495_, v_fst_2493_);
if (v___x_2506_ == 0)
{
lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2510_; 
lean_inc(v_a_2490_);
v___x_2507_ = lean_array_push(v_snd_2500_, v_a_2490_);
lean_inc(v_fst_2493_);
v___x_2508_ = l_Lean_NameSet_insert(v_fst_2495_, v_fst_2493_);
if (v_isShared_2503_ == 0)
{
lean_ctor_set(v___x_2502_, 1, v___x_2507_);
v___x_2510_ = v___x_2502_;
goto v_reusejp_2509_;
}
else
{
lean_object* v_reuseFailAlloc_2514_; 
v_reuseFailAlloc_2514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2514_, 0, v_fst_2499_);
lean_ctor_set(v_reuseFailAlloc_2514_, 1, v___x_2507_);
v___x_2510_ = v_reuseFailAlloc_2514_;
goto v_reusejp_2509_;
}
v_reusejp_2509_:
{
lean_object* v___x_2512_; 
if (v_isShared_2498_ == 0)
{
lean_ctor_set(v___x_2497_, 1, v___x_2510_);
lean_ctor_set(v___x_2497_, 0, v___x_2508_);
v___x_2512_ = v___x_2497_;
goto v_reusejp_2511_;
}
else
{
lean_object* v_reuseFailAlloc_2513_; 
v_reuseFailAlloc_2513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2513_, 0, v___x_2508_);
lean_ctor_set(v_reuseFailAlloc_2513_, 1, v___x_2510_);
v___x_2512_ = v_reuseFailAlloc_2513_;
goto v_reusejp_2511_;
}
v_reusejp_2511_:
{
v_a_2483_ = v___x_2512_;
goto v___jp_2482_;
}
}
}
else
{
lean_object* v___x_2516_; 
if (v_isShared_2503_ == 0)
{
v___x_2516_ = v___x_2502_;
goto v_reusejp_2515_;
}
else
{
lean_object* v_reuseFailAlloc_2520_; 
v_reuseFailAlloc_2520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2520_, 0, v_fst_2499_);
lean_ctor_set(v_reuseFailAlloc_2520_, 1, v_snd_2500_);
v___x_2516_ = v_reuseFailAlloc_2520_;
goto v_reusejp_2515_;
}
v_reusejp_2515_:
{
lean_object* v___x_2518_; 
if (v_isShared_2498_ == 0)
{
lean_ctor_set(v___x_2497_, 1, v___x_2516_);
v___x_2518_ = v___x_2497_;
goto v_reusejp_2517_;
}
else
{
lean_object* v_reuseFailAlloc_2519_; 
v_reuseFailAlloc_2519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2519_, 0, v_fst_2495_);
lean_ctor_set(v_reuseFailAlloc_2519_, 1, v___x_2516_);
v___x_2518_ = v_reuseFailAlloc_2519_;
goto v_reusejp_2517_;
}
v_reusejp_2517_:
{
v_a_2483_ = v___x_2518_;
goto v___jp_2482_;
}
}
}
}
else
{
uint8_t v___x_2521_; 
v___x_2521_ = l_Lean_NameSet_contains(v_fst_2499_, v_fst_2493_);
if (v___x_2521_ == 0)
{
lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2525_; 
lean_inc(v_a_2490_);
v___x_2522_ = lean_array_push(v_snd_2500_, v_a_2490_);
lean_inc(v_fst_2493_);
v___x_2523_ = l_Lean_NameSet_insert(v_fst_2499_, v_fst_2493_);
if (v_isShared_2503_ == 0)
{
lean_ctor_set(v___x_2502_, 1, v___x_2522_);
lean_ctor_set(v___x_2502_, 0, v___x_2523_);
v___x_2525_ = v___x_2502_;
goto v_reusejp_2524_;
}
else
{
lean_object* v_reuseFailAlloc_2529_; 
v_reuseFailAlloc_2529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2529_, 0, v___x_2523_);
lean_ctor_set(v_reuseFailAlloc_2529_, 1, v___x_2522_);
v___x_2525_ = v_reuseFailAlloc_2529_;
goto v_reusejp_2524_;
}
v_reusejp_2524_:
{
lean_object* v___x_2527_; 
if (v_isShared_2498_ == 0)
{
lean_ctor_set(v___x_2497_, 1, v___x_2525_);
v___x_2527_ = v___x_2497_;
goto v_reusejp_2526_;
}
else
{
lean_object* v_reuseFailAlloc_2528_; 
v_reuseFailAlloc_2528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2528_, 0, v_fst_2495_);
lean_ctor_set(v_reuseFailAlloc_2528_, 1, v___x_2525_);
v___x_2527_ = v_reuseFailAlloc_2528_;
goto v_reusejp_2526_;
}
v_reusejp_2526_:
{
v_a_2483_ = v___x_2527_;
goto v___jp_2482_;
}
}
}
else
{
lean_object* v___x_2531_; 
if (v_isShared_2503_ == 0)
{
v___x_2531_ = v___x_2502_;
goto v_reusejp_2530_;
}
else
{
lean_object* v_reuseFailAlloc_2535_; 
v_reuseFailAlloc_2535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2535_, 0, v_fst_2499_);
lean_ctor_set(v_reuseFailAlloc_2535_, 1, v_snd_2500_);
v___x_2531_ = v_reuseFailAlloc_2535_;
goto v_reusejp_2530_;
}
v_reusejp_2530_:
{
lean_object* v___x_2533_; 
if (v_isShared_2498_ == 0)
{
lean_ctor_set(v___x_2497_, 1, v___x_2531_);
v___x_2533_ = v___x_2497_;
goto v_reusejp_2532_;
}
else
{
lean_object* v_reuseFailAlloc_2534_; 
v_reuseFailAlloc_2534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2534_, 0, v_fst_2495_);
lean_ctor_set(v_reuseFailAlloc_2534_, 1, v___x_2531_);
v___x_2533_ = v_reuseFailAlloc_2534_;
goto v_reusejp_2532_;
}
v_reusejp_2532_:
{
v_a_2483_ = v___x_2533_;
goto v___jp_2482_;
}
}
}
}
}
else
{
lean_object* v___x_2537_; 
if (v_isShared_2503_ == 0)
{
v___x_2537_ = v___x_2502_;
goto v_reusejp_2536_;
}
else
{
lean_object* v_reuseFailAlloc_2541_; 
v_reuseFailAlloc_2541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2541_, 0, v_fst_2499_);
lean_ctor_set(v_reuseFailAlloc_2541_, 1, v_snd_2500_);
v___x_2537_ = v_reuseFailAlloc_2541_;
goto v_reusejp_2536_;
}
v_reusejp_2536_:
{
lean_object* v___x_2539_; 
if (v_isShared_2498_ == 0)
{
lean_ctor_set(v___x_2497_, 1, v___x_2537_);
v___x_2539_ = v___x_2497_;
goto v_reusejp_2538_;
}
else
{
lean_object* v_reuseFailAlloc_2540_; 
v_reuseFailAlloc_2540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2540_, 0, v_fst_2495_);
lean_ctor_set(v_reuseFailAlloc_2540_, 1, v___x_2537_);
v___x_2539_ = v_reuseFailAlloc_2540_;
goto v_reusejp_2538_;
}
v_reusejp_2538_:
{
v_a_2483_ = v___x_2539_;
goto v___jp_2482_;
}
}
}
}
}
}
v___jp_2482_:
{
size_t v___x_2484_; size_t v___x_2485_; 
v___x_2484_ = ((size_t)1ULL);
v___x_2485_ = lean_usize_add(v_i_2479_, v___x_2484_);
v_i_2479_ = v___x_2485_;
v_b_2480_ = v_a_2483_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__1___redArg___boxed(lean_object* v_forbidden_2545_, lean_object* v_as_2546_, lean_object* v_sz_2547_, lean_object* v_i_2548_, lean_object* v_b_2549_, lean_object* v___y_2550_){
_start:
{
size_t v_sz_boxed_2551_; size_t v_i_boxed_2552_; lean_object* v_res_2553_; 
v_sz_boxed_2551_ = lean_unbox_usize(v_sz_2547_);
lean_dec(v_sz_2547_);
v_i_boxed_2552_ = lean_unbox_usize(v_i_2548_);
lean_dec(v_i_2548_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__1___redArg(v_forbidden_2545_, v_as_2546_, v_sz_boxed_2551_, v_i_boxed_2552_, v_b_2549_);
v_res_2553_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2553_, 0, _res.v0);
}
lean_dec_ref(v_as_2546_);
lean_dec(v_forbidden_2545_);
return v_res_2553_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4(lean_object* v_a_2563_, lean_object* v_a_2564_){
_start:
{
if (!lean_is_scalar(v_a_2563_))
{
lean_object* v_head_2566_; lean_object* v_snd_2567_; lean_object* v_tail_2568_; lean_object* v___x_2570_; uint8_t v_isShared_2571_; uint8_t v_isSharedCheck_2613_; 
v_head_2566_ = lean_ctor_get(v_a_2563_, 0);
lean_inc(v_head_2566_);
v_snd_2567_ = lean_ctor_get(v_head_2566_, 1);
lean_inc(v_snd_2567_);
v_tail_2568_ = lean_ctor_get(v_a_2563_, 1);
v_isSharedCheck_2613_ = !lean_is_exclusive(v_a_2563_);
if (v_isSharedCheck_2613_ == 0)
{
lean_object* v_unused_2614_; 
v_unused_2614_ = lean_ctor_get(v_a_2563_, 0);
lean_dec(v_unused_2614_);
v___x_2570_ = v_a_2563_;
v_isShared_2571_ = v_isSharedCheck_2613_;
goto v_resetjp_2569_;
}
else
{
lean_inc(v_tail_2568_);
lean_dec(v_a_2563_);
v___x_2570_ = lean_box(0);
v_isShared_2571_ = v_isSharedCheck_2613_;
goto v_resetjp_2569_;
}
v_resetjp_2569_:
{
lean_object* v_fst_2572_; lean_object* v___x_2574_; uint8_t v_isShared_2575_; uint8_t v_isSharedCheck_2611_; 
v_fst_2572_ = lean_ctor_get(v_head_2566_, 0);
v_isSharedCheck_2611_ = !lean_is_exclusive(v_head_2566_);
if (v_isSharedCheck_2611_ == 0)
{
lean_object* v_unused_2612_; 
v_unused_2612_ = lean_ctor_get(v_head_2566_, 1);
lean_dec(v_unused_2612_);
v___x_2574_ = v_head_2566_;
v_isShared_2575_ = v_isSharedCheck_2611_;
goto v_resetjp_2573_;
}
else
{
lean_inc(v_fst_2572_);
lean_dec(v_head_2566_);
v___x_2574_ = lean_box(0);
v_isShared_2575_ = v_isSharedCheck_2611_;
goto v_resetjp_2573_;
}
v_resetjp_2573_:
{
lean_object* v_fst_2576_; lean_object* v_snd_2577_; lean_object* v___x_2579_; uint8_t v_isShared_2580_; uint8_t v_isSharedCheck_2610_; 
v_fst_2576_ = lean_ctor_get(v_snd_2567_, 0);
v_snd_2577_ = lean_ctor_get(v_snd_2567_, 1);
v_isSharedCheck_2610_ = !lean_is_exclusive(v_snd_2567_);
if (v_isSharedCheck_2610_ == 0)
{
v___x_2579_ = v_snd_2567_;
v_isShared_2580_ = v_isSharedCheck_2610_;
goto v_resetjp_2578_;
}
else
{
lean_inc(v_snd_2577_);
lean_inc(v_fst_2576_);
lean_dec(v_snd_2567_);
v___x_2579_ = lean_box(0);
v_isShared_2580_ = v_isSharedCheck_2610_;
goto v_resetjp_2578_;
}
v_resetjp_2578_:
{
lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2584_; 
v___x_2581_ = l_Lean_MessageData_ofName(v_fst_2572_);
v___x_2582_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__2));
if (v_isShared_2580_ == 0)
{
lean_ctor_set_tag(v___x_2579_, 8);
lean_ctor_set(v___x_2579_, 1, v___x_2582_);
lean_ctor_set(v___x_2579_, 0, v___x_2581_);
v___x_2584_ = v___x_2579_;
goto v_reusejp_2583_;
}
else
{
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v___x_2581_);
lean_ctor_set(v_reuseFailAlloc_2609_, 1, v___x_2582_);
v___x_2584_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2583_;
}
v_reusejp_2583_:
{
lean_object* v___x_2585_; lean_object* v___x_2587_; 
v___x_2585_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__3));
if (v_isShared_2575_ == 0)
{
lean_ctor_set_tag(v___x_2574_, 8);
lean_ctor_set(v___x_2574_, 1, v___x_2585_);
lean_ctor_set(v___x_2574_, 0, v___x_2584_);
v___x_2587_ = v___x_2574_;
goto v_reusejp_2586_;
}
else
{
lean_object* v_reuseFailAlloc_2608_; 
v_reuseFailAlloc_2608_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2608_, 0, v___x_2584_);
lean_ctor_set(v_reuseFailAlloc_2608_, 1, v___x_2585_);
v___x_2587_ = v_reuseFailAlloc_2608_;
goto v_reusejp_2586_;
}
v_reusejp_2586_:
{
lean_object* v___y_2589_; uint8_t v___x_2605_; 
v___x_2605_ = lean_unbox(v_fst_2576_);
lean_dec(v_fst_2576_);
if (v___x_2605_ == 0)
{
lean_object* v___x_2606_; 
v___x_2606_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__4));
v___y_2589_ = v___x_2606_;
goto v___jp_2588_;
}
else
{
lean_object* v___x_2607_; 
v___x_2607_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4___closed__5));
v___y_2589_ = v___x_2607_;
goto v___jp_2588_;
}
v___jp_2588_:
{
lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v___x_2602_; 
lean_inc_ref(v___y_2589_);
v___x_2590_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2590_, 0, v___y_2589_);
v___x_2591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2591_, 0, v___x_2590_);
v___x_2592_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2592_, 0, v___x_2591_);
lean_ctor_set(v___x_2592_, 1, v___x_2582_);
v___x_2593_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2593_, 0, v___x_2592_);
lean_ctor_set(v___x_2593_, 1, v___x_2585_);
v___x_2594_ = l_Nat_reprFast(v_snd_2577_);
lean_dec(v_snd_2577_);
v___x_2595_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2595_, 0, v___x_2594_);
v___x_2596_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2596_, 0, v___x_2595_);
v___x_2597_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2597_, 0, v___x_2593_);
lean_ctor_set(v___x_2597_, 1, v___x_2596_);
v___x_2598_ = l_Lean_MessageData_paren(v___x_2597_);
v___x_2599_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2599_, 0, v___x_2587_);
lean_ctor_set(v___x_2599_, 1, v___x_2598_);
v___x_2600_ = l_Lean_MessageData_paren(v___x_2599_);
if (v_isShared_2571_ == 0)
{
lean_ctor_set(v___x_2570_, 1, v_a_2564_);
lean_ctor_set(v___x_2570_, 0, v___x_2600_);
v___x_2602_ = v___x_2570_;
goto v_reusejp_2601_;
}
else
{
lean_object* v_reuseFailAlloc_2604_; 
v_reuseFailAlloc_2604_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2604_, 0, v___x_2600_);
lean_ctor_set(v_reuseFailAlloc_2604_, 1, v_a_2564_);
v___x_2602_ = v_reuseFailAlloc_2604_;
goto v_reusejp_2601_;
}
v_reusejp_2601_:
{
v_a_2563_ = v_tail_2568_;
v_a_2564_ = v___x_2602_;
goto _start;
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
lean_object* v___x_2565_; 
v___x_2565_ = l_List_reverse___redArg(v_a_2564_);
return v___x_2565_;
}
}
}
static lean_object* _init_l_Lean_Meta_Rewrites_rewriteCandidates___closed__1(void){
_start:
{
lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; 
v___x_2617_ = ((lean_object*)(l_Lean_Meta_Rewrites_rewriteCandidates___closed__0));
v___x_2618_ = l_Lean_NameSet_empty;
v___x_2619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2619_, 0, v___x_2618_);
lean_ctor_set(v___x_2619_, 1, v___x_2617_);
return v___x_2619_;
}
}
static lean_object* _init_l_Lean_Meta_Rewrites_rewriteCandidates___closed__2(void){
_start:
{
lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; 
v___x_2620_ = lean_obj_once(&l_Lean_Meta_Rewrites_rewriteCandidates___closed__1, &l_Lean_Meta_Rewrites_rewriteCandidates___closed__1_once, _init_l_Lean_Meta_Rewrites_rewriteCandidates___closed__1);
v___x_2621_ = l_Lean_NameSet_empty;
v___x_2622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2622_, 0, v___x_2621_);
lean_ctor_set(v___x_2622_, 1, v___x_2620_);
return v___x_2622_;
}
}
static lean_object* _init_l_Lean_Meta_Rewrites_rewriteCandidates___closed__3(void){
_start:
{
lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; 
v___x_2623_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__1_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2_));
v___x_2624_ = ((lean_object*)(l_Lean_Meta_Rewrites_rwLemma___lam__0___closed__4));
v___x_2625_ = l_Lean_Name_append(v___x_2624_, v___x_2623_);
return v___x_2625_;
}
}
static lean_object* _init_l_Lean_Meta_Rewrites_rewriteCandidates___closed__5(void){
_start:
{
lean_object* v___x_2627_; lean_object* v___x_2628_; 
v___x_2627_ = ((lean_object*)(l_Lean_Meta_Rewrites_rewriteCandidates___closed__4));
v___x_2628_ = l_Lean_stringToMessageData(v___x_2627_);
return v___x_2628_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_rewriteCandidates(lean_object* v_hyps_2629_, lean_object* v_moduleRef_2630_, lean_object* v_target_2631_, lean_object* v_forbidden_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_){
_start:
{
lean_object* v___x_2638_; lean_object* v___y_2639_; uint8_t v___y_2640_; 
v___x_2638_ = lean_alloc_closure((void*)(l_Lean_Meta_Rewrites_rwFindDecls___boxed), 7, 1);
lean_closure_set(v___x_2638_, 0, v_moduleRef_2630_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_getSubexpressionMatches___redArg(v___x_2638_, v_target_2631_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_);
v___y_2639_ = _res.v0;
v___y_2640_ = _res.v1;
}
if (v___y_2640_ == 0)
{
lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; size_t v_sz_2645_; size_t v___x_2646_; lean_object* v___y_2647_; uint8_t v___y_2648_; 
v___x_2641_ = lean_unsigned_to_nat(0u);
v___x_2642_ = lean_array_get_size(v___y_2639_);
v___x_2643_ = l___private_Init_Data_Array_InsertionSort_0__Array_insertionSort_traverse___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__0(v___y_2639_, v___x_2641_, v___x_2642_);
v___x_2644_ = lean_obj_once(&l_Lean_Meta_Rewrites_rewriteCandidates___closed__2, &l_Lean_Meta_Rewrites_rewriteCandidates___closed__2_once, _init_l_Lean_Meta_Rewrites_rewriteCandidates___closed__2);
v_sz_2645_ = lean_array_size(v___x_2643_);
v___x_2646_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__1___redArg(v_forbidden_2632_, v___x_2643_, v_sz_2645_, v___x_2646_, v___x_2644_);
v___y_2647_ = _res.v0;
v___y_2648_ = _res.v1;
}
lean_dec_ref(v___x_2643_);
if (v___y_2648_ == 0)
{
lean_object* v_snd_2649_; lean_object* v_snd_2650_; lean_object* v___x_2652_; uint8_t v_isShared_2653_; uint8_t v_isSharedCheck_2679_; 
v_snd_2649_ = lean_ctor_get(v___y_2647_, 1);
lean_inc(v_snd_2649_);
lean_dec(v___y_2647_);
v_snd_2650_ = lean_ctor_get(v_snd_2649_, 1);
v_isSharedCheck_2679_ = !lean_is_exclusive(v_snd_2649_);
if (v_isSharedCheck_2679_ == 0)
{
lean_object* v_unused_2680_; 
v_unused_2680_ = lean_ctor_get(v_snd_2649_, 0);
lean_dec(v_unused_2680_);
v___x_2652_ = v_snd_2649_;
v_isShared_2653_ = v_isSharedCheck_2679_;
goto v_resetjp_2651_;
}
else
{
lean_inc(v_snd_2650_);
lean_dec(v_snd_2649_);
v___x_2652_ = lean_box(0);
v_isShared_2653_ = v_isSharedCheck_2679_;
goto v_resetjp_2651_;
}
v_resetjp_2651_:
{
lean_object* v_toCold_2661_; lean_object* v_options_2662_; uint8_t v_hasTrace_2663_; 
v_toCold_2661_ = lean_ctor_get(v_a_2635_, 0);
v_options_2662_ = lean_ctor_get(v_toCold_2661_, 2);
v_hasTrace_2663_ = lean_ctor_get_uint8(v_options_2662_, sizeof(void*)*1);
if (v_hasTrace_2663_ == 0)
{
lean_del_object(v___x_2652_);
goto v___jp_2654_;
}
else
{
lean_object* v_inheritedTraceOptions_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; uint8_t v___x_2667_; 
v_inheritedTraceOptions_2664_ = lean_ctor_get(v_toCold_2661_, 11);
v___x_2665_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn___closed__1_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2_));
v___x_2666_ = lean_obj_once(&l_Lean_Meta_Rewrites_rewriteCandidates___closed__3, &l_Lean_Meta_Rewrites_rewriteCandidates___closed__3_once, _init_l_Lean_Meta_Rewrites_rewriteCandidates___closed__3);
v___x_2667_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2664_, v_options_2662_, v___x_2666_);
if (v___x_2667_ == 0)
{
lean_del_object(v___x_2652_);
goto v___jp_2654_;
}
else
{
lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2674_; 
v___x_2668_ = lean_obj_once(&l_Lean_Meta_Rewrites_rewriteCandidates___closed__5, &l_Lean_Meta_Rewrites_rewriteCandidates___closed__5_once, _init_l_Lean_Meta_Rewrites_rewriteCandidates___closed__5);
lean_inc(v_snd_2650_);
v___x_2669_ = lean_array_to_list(v_snd_2650_);
v___x_2670_ = lean_box(0);
v___x_2671_ = l_List_mapTR_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__4(v___x_2669_, v___x_2670_);
v___x_2672_ = l_Lean_MessageData_ofList(v___x_2671_);
if (v_isShared_2653_ == 0)
{
lean_ctor_set_tag(v___x_2652_, 8);
lean_ctor_set(v___x_2652_, 1, v___x_2672_);
lean_ctor_set(v___x_2652_, 0, v___x_2668_);
v___x_2674_ = v___x_2652_;
goto v_reusejp_2673_;
}
else
{
lean_object* v_reuseFailAlloc_2678_; 
v_reuseFailAlloc_2678_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2678_, 0, v___x_2668_);
lean_ctor_set(v_reuseFailAlloc_2678_, 1, v___x_2672_);
v___x_2674_ = v_reuseFailAlloc_2678_;
goto v_reusejp_2673_;
}
v_reusejp_2673_:
{
lean_object* v___y_2675_; uint8_t v___y_2676_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Rewrites_rwLemma_spec__2(v___x_2665_, v___x_2674_, v_a_2633_, v_a_2634_, v_a_2635_, v_a_2636_);
v___y_2675_ = _res.v0;
v___y_2676_ = _res.v1;
}
if (v___y_2676_ == 0)
{
lean_dec(v___y_2675_);
goto v___jp_2654_;
}
else
{
uint8_t v_tag_2677_; 
lean_dec(v_snd_2650_);
lean_dec_ref(v_hyps_2629_);
v_tag_2677_ = 1;
struct lean_results_1 _res = {v___y_2675_, v_tag_2677_};
return _res;
}
}
}
}
v___jp_2654_:
{
size_t v_sz_2655_; lean_object* v___x_2656_; size_t v_sz_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; uint8_t v_tag_2660_; 
v_sz_2655_ = lean_array_size(v_hyps_2629_);
v___x_2656_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__2(v_sz_2655_, v___x_2646_, v_hyps_2629_);
v_sz_2657_ = lean_array_size(v_snd_2650_);
v___x_2658_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__3(v_sz_2657_, v___x_2646_, v_snd_2650_);
v___x_2659_ = l_Array_append___redArg(v___x_2656_, v___x_2658_);
lean_dec_ref(v___x_2658_);
v_tag_2660_ = 0;
struct lean_results_1 _res = {v___x_2659_, v_tag_2660_};
return _res;
}
}
}
else
{
uint8_t v_tag_2681_; 
lean_dec_ref(v_hyps_2629_);
v_tag_2681_ = 1;
struct lean_results_1 _res = {v___y_2647_, v_tag_2681_};
return _res;
}
}
else
{
uint8_t v_tag_2682_; 
lean_dec_ref(v_hyps_2629_);
v_tag_2682_ = 1;
struct lean_results_1 _res = {v___y_2639_, v_tag_2682_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_rewriteCandidates___boxed(lean_object* v_hyps_2683_, lean_object* v_moduleRef_2684_, lean_object* v_target_2685_, lean_object* v_forbidden_2686_, lean_object* v_a_2687_, lean_object* v_a_2688_, lean_object* v_a_2689_, lean_object* v_a_2690_, lean_object* v_a_2691_){
_start:
{
lean_object* v_res_2692_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_rewriteCandidates(v_hyps_2683_, v_moduleRef_2684_, v_target_2685_, v_forbidden_2686_, v_a_2687_, v_a_2688_, v_a_2689_, v_a_2690_);
v_res_2692_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2692_, 0, _res.v0);
}
lean_dec(v_a_2690_);
lean_dec_ref(v_a_2689_);
lean_dec(v_a_2688_);
lean_dec_ref(v_a_2687_);
lean_dec(v_forbidden_2686_);
return v_res_2692_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__1(lean_object* v_forbidden_2693_, lean_object* v_as_2694_, size_t v_sz_2695_, size_t v_i_2696_, lean_object* v_b_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__1___redArg(v_forbidden_2693_, v_as_2694_, v_sz_2695_, v_i_2696_, v_b_2697_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__1___boxed(lean_object* v_forbidden_2705_, lean_object* v_as_2706_, lean_object* v_sz_2707_, lean_object* v_i_2708_, lean_object* v_b_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_){
_start:
{
size_t v_sz_boxed_2715_; size_t v_i_boxed_2716_; lean_object* v_res_2717_; 
v_sz_boxed_2715_ = lean_unbox_usize(v_sz_2707_);
lean_dec(v_sz_2707_);
v_i_boxed_2716_ = lean_unbox_usize(v_i_2708_);
lean_dec(v_i_2708_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__1(v_forbidden_2705_, v_as_2706_, v_sz_boxed_2715_, v_i_boxed_2716_, v_b_2709_, v___y_2710_, v___y_2711_, v___y_2712_, v___y_2713_);
v_res_2717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2717_, 0, _res.v0);
}
lean_dec(v___y_2713_);
lean_dec_ref(v___y_2712_);
lean_dec(v___y_2711_);
lean_dec_ref(v___y_2710_);
lean_dec_ref(v_as_2706_);
lean_dec(v_forbidden_2705_);
return v_res_2717_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_InsertionSort_0__Array_insertionSort_swapLoop___at___00__private_Init_Data_Array_InsertionSort_0__Array_insertionSort_traverse___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__0_spec__0(lean_object* v_xs_2718_, lean_object* v_j_2719_, lean_object* v_h_2720_){
_start:
{
lean_object* v___x_2721_; 
v___x_2721_ = l___private_Init_Data_Array_InsertionSort_0__Array_insertionSort_swapLoop___at___00__private_Init_Data_Array_InsertionSort_0__Array_insertionSort_traverse___at___00Lean_Meta_Rewrites_rewriteCandidates_spec__0_spec__0___redArg(v_xs_2718_, v_j_2719_);
return v___x_2721_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RewriteResult_newGoal(lean_object* v_r_2722_){
_start:
{
uint8_t v_rfl_x3f_2723_; 
v_rfl_x3f_2723_ = lean_ctor_get_uint8(v_r_2722_, sizeof(void*)*4 + 1);
if (v_rfl_x3f_2723_ == 0)
{
lean_object* v_result_2724_; lean_object* v_eNew_2725_; lean_object* v___x_2726_; 
v_result_2724_ = lean_ctor_get(v_r_2722_, 2);
v_eNew_2725_ = lean_ctor_get(v_result_2724_, 0);
lean_inc_ref(v_eNew_2725_);
v___x_2726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2726_, 0, v_eNew_2725_);
return v___x_2726_;
}
else
{
lean_object* v___x_2727_; 
v___x_2727_ = lean_box(0);
return v___x_2727_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RewriteResult_newGoal___boxed(lean_object* v_r_2728_){
_start:
{
lean_object* v_res_2729_; 
v_res_2729_ = l_Lean_Meta_Rewrites_RewriteResult_newGoal(v_r_2728_);
lean_dec_ref(v_r_2728_);
return v_res_2729_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0___redArg___lam__0(lean_object* v_x_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_){
_start:
{
lean_object* v___x_2740_; 
lean_inc(v___y_2734_);
lean_inc_ref(v___y_2733_);
lean_inc(v___y_2732_);
lean_inc_ref(v___y_2731_);
v___x_2740_ = lean_apply_9(v_x_2730_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2740_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2740_);
lean_dec_ref(v___x_2740_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0___redArg___lam__0___boxed(lean_object* v_x_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_, lean_object* v___y_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_, lean_object* v___y_2749_, lean_object* v___y_2750_){
_start:
{
lean_object* v_res_2751_; 
{
struct lean_results_1 _res = l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0___redArg___lam__0(v_x_2741_, v___y_2742_, v___y_2743_, v___y_2744_, v___y_2745_, v___y_2746_, v___y_2747_, v___y_2748_, v___y_2749_);
v_res_2751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2751_, 0, _res.v0);
}
lean_dec(v___y_2745_);
lean_dec_ref(v___y_2744_);
lean_dec(v___y_2743_);
lean_dec_ref(v___y_2742_);
return v_res_2751_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0___redArg(lean_object* v_mctx_2752_, lean_object* v_x_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_, lean_object* v___y_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_){
_start:
{
lean_object* v___f_2763_; lean_object* v___y_2764_; uint8_t v___y_2765_; 
lean_inc(v___y_2757_);
lean_inc_ref(v___y_2756_);
lean_inc(v___y_2755_);
lean_inc_ref(v___y_2754_);
v___f_2763_ = lean_alloc_closure((void*)(l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0___redArg___lam__0___boxed), 10, 5);
lean_closure_set(v___f_2763_, 0, v_x_2753_);
lean_closure_set(v___f_2763_, 1, v___y_2754_);
lean_closure_set(v___f_2763_, 2, v___y_2755_);
lean_closure_set(v___f_2763_, 3, v___y_2756_);
lean_closure_set(v___f_2763_, 4, v___y_2757_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMCtxImp(lean_box(0), v_mctx_2752_, v___f_2763_, v___y_2758_, v___y_2759_, v___y_2760_, v___y_2761_);
v___y_2764_ = _res.v0;
v___y_2765_ = _res.v1;
}
if (v___y_2765_ == 0)
{
struct lean_results_1 _res = {v___y_2764_, v___y_2765_};
return _res;
}
else
{
uint8_t v_tag_2766_; 
v_tag_2766_ = 1;
struct lean_results_1 _res = {v___y_2764_, v_tag_2766_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0___redArg___boxed(lean_object* v_mctx_2767_, lean_object* v_x_2768_, lean_object* v___y_2769_, lean_object* v___y_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_, lean_object* v___y_2774_, lean_object* v___y_2775_, lean_object* v___y_2776_, lean_object* v___y_2777_){
_start:
{
lean_object* v_res_2778_; 
{
struct lean_results_1 _res = l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0___redArg(v_mctx_2767_, v_x_2768_, v___y_2769_, v___y_2770_, v___y_2771_, v___y_2772_, v___y_2773_, v___y_2774_, v___y_2775_, v___y_2776_);
v_res_2778_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2778_, 0, _res.v0);
}
lean_dec(v___y_2776_);
lean_dec_ref(v___y_2775_);
lean_dec(v___y_2774_);
lean_dec_ref(v___y_2773_);
lean_dec(v___y_2772_);
lean_dec_ref(v___y_2771_);
lean_dec(v___y_2770_);
lean_dec_ref(v___y_2769_);
return v_res_2778_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0(lean_object* v_00_u03b1_2779_, lean_object* v_mctx_2780_, lean_object* v_x_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_){
_start:
{
return l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0___redArg(v_mctx_2780_, v_x_2781_, v___y_2782_, v___y_2783_, v___y_2784_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_, v___y_2789_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0___boxed(lean_object* v_00_u03b1_2793_, lean_object* v_mctx_2794_, lean_object* v_x_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_, lean_object* v___y_2800_, lean_object* v___y_2801_, lean_object* v___y_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_){
_start:
{
lean_object* v_res_2805_; 
{
struct lean_results_1 _res = l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0(v_00_u03b1_2793_, v_mctx_2794_, v_x_2795_, v___y_2796_, v___y_2797_, v___y_2798_, v___y_2799_, v___y_2800_, v___y_2801_, v___y_2802_, v___y_2803_);
v_res_2805_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2805_, 0, _res.v0);
}
lean_dec(v___y_2803_);
lean_dec_ref(v___y_2802_);
lean_dec(v___y_2801_);
lean_dec_ref(v___y_2800_);
lean_dec(v___y_2799_);
lean_dec_ref(v___y_2798_);
lean_dec(v___y_2797_);
lean_dec_ref(v___y_2796_);
return v_res_2805_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_RewriteResult_addSuggestion___lam__0(lean_object* v_expr_2806_, uint8_t v_symm_2807_, lean_object* v_r_2808_, lean_object* v_ref_2809_, lean_object* v_checkState_x3f_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_){
_start:
{
lean_object* v_ref_2820_; lean_object* v___y_2821_; uint8_t v___y_2822_; 
v_ref_2820_ = lean_ctor_get(v___y_2817_, 2);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_saveState___redArg(v___y_2812_, v___y_2814_, v___y_2816_, v___y_2818_);
v___y_2821_ = _res.v0;
v___y_2822_ = _res.v1;
}
if (v___y_2822_ == 0)
{
lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___y_2832_; 
v___x_2823_ = lean_box(v_symm_2807_);
v___x_2824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2824_, 0, v_expr_2806_);
lean_ctor_set(v___x_2824_, 1, v___x_2823_);
v___x_2825_ = lean_box(0);
v___x_2826_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2826_, 0, v___x_2824_);
lean_ctor_set(v___x_2826_, 1, v___x_2825_);
v___x_2827_ = l_Lean_Meta_Rewrites_RewriteResult_newGoal(v_r_2808_);
v___x_2828_ = l_Lean_Option_toLOption___redArg(v___x_2827_);
v___x_2829_ = lean_box(0);
lean_inc(v_ref_2820_);
v___x_2830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2830_, 0, v_ref_2820_);
if (!lean_is_scalar(v_checkState_x3f_2810_))
{
lean_object* v_val_2836_; 
lean_dec(v___y_2821_);
v_val_2836_ = lean_ctor_get(v_checkState_x3f_2810_, 0);
lean_inc(v_val_2836_);
lean_dec_ref_known(v_checkState_x3f_2810_, 1);
v___y_2832_ = v_val_2836_;
goto v___jp_2831_;
}
else
{
v___y_2832_ = v___y_2821_;
goto v___jp_2831_;
}
v___jp_2831_:
{
lean_object* v___x_2833_; 
v___x_2833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2833_, 0, v___y_2832_);
return l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion(v_ref_2809_, v___x_2826_, v___x_2828_, v___x_2829_, v___x_2830_, v___x_2833_, v___y_2811_, v___y_2812_, v___y_2813_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_, v___y_2818_);
}
}
else
{
uint8_t v_tag_2837_; 
lean_dec(v_checkState_x3f_2810_);
lean_dec(v_ref_2809_);
lean_dec_ref(v_expr_2806_);
v_tag_2837_ = 1;
struct lean_results_1 _res = {v___y_2821_, v_tag_2837_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RewriteResult_addSuggestion___lam__0___boxed(lean_object* v_expr_2838_, lean_object* v_symm_2839_, lean_object* v_r_2840_, lean_object* v_ref_2841_, lean_object* v_checkState_x3f_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_, lean_object* v___y_2851_){
_start:
{
uint8_t v_symm_boxed_2852_; lean_object* v_res_2853_; 
v_symm_boxed_2852_ = lean_unbox(v_symm_2839_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_RewriteResult_addSuggestion___lam__0(v_expr_2838_, v_symm_boxed_2852_, v_r_2840_, v_ref_2841_, v_checkState_x3f_2842_, v___y_2843_, v___y_2844_, v___y_2845_, v___y_2846_, v___y_2847_, v___y_2848_, v___y_2849_, v___y_2850_);
v_res_2853_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2853_, 0, _res.v0);
}
lean_dec(v___y_2850_);
lean_dec_ref(v___y_2849_);
lean_dec(v___y_2848_);
lean_dec_ref(v___y_2847_);
lean_dec(v___y_2846_);
lean_dec_ref(v___y_2845_);
lean_dec(v___y_2844_);
lean_dec_ref(v___y_2843_);
lean_dec_ref(v_r_2840_);
return v_res_2853_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_RewriteResult_addSuggestion(lean_object* v_ref_2854_, lean_object* v_r_2855_, lean_object* v_checkState_x3f_2856_, lean_object* v_a_2857_, lean_object* v_a_2858_, lean_object* v_a_2859_, lean_object* v_a_2860_, lean_object* v_a_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_, lean_object* v_a_2864_){
_start:
{
lean_object* v_expr_2866_; uint8_t v_symm_2867_; lean_object* v_mctx_2868_; lean_object* v___x_2869_; lean_object* v___f_2870_; 
v_expr_2866_ = lean_ctor_get(v_r_2855_, 0);
lean_inc_ref(v_expr_2866_);
v_symm_2867_ = lean_ctor_get_uint8(v_r_2855_, sizeof(void*)*4);
v_mctx_2868_ = lean_ctor_get(v_r_2855_, 3);
lean_inc_ref(v_mctx_2868_);
v___x_2869_ = lean_box(v_symm_2867_);
v___f_2870_ = lean_alloc_closure((void*)(l_Lean_Meta_Rewrites_RewriteResult_addSuggestion___lam__0___boxed), 14, 5);
lean_closure_set(v___f_2870_, 0, v_expr_2866_);
lean_closure_set(v___f_2870_, 1, v___x_2869_);
lean_closure_set(v___f_2870_, 2, v_r_2855_);
lean_closure_set(v___f_2870_, 3, v_ref_2854_);
lean_closure_set(v___f_2870_, 4, v_checkState_x3f_2856_);
return l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_RewriteResult_addSuggestion_spec__0___redArg(v_mctx_2868_, v___f_2870_, v_a_2857_, v_a_2858_, v_a_2859_, v_a_2860_, v_a_2861_, v_a_2862_, v_a_2863_, v_a_2864_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_RewriteResult_addSuggestion___boxed(lean_object* v_ref_2873_, lean_object* v_r_2874_, lean_object* v_checkState_x3f_2875_, lean_object* v_a_2876_, lean_object* v_a_2877_, lean_object* v_a_2878_, lean_object* v_a_2879_, lean_object* v_a_2880_, lean_object* v_a_2881_, lean_object* v_a_2882_, lean_object* v_a_2883_, lean_object* v_a_2884_){
_start:
{
lean_object* v_res_2885_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_RewriteResult_addSuggestion(v_ref_2873_, v_r_2874_, v_checkState_x3f_2875_, v_a_2876_, v_a_2877_, v_a_2878_, v_a_2879_, v_a_2880_, v_a_2881_, v_a_2882_, v_a_2883_);
v_res_2885_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2885_, 0, _res.v0);
}
lean_dec(v_a_2883_);
lean_dec_ref(v_a_2882_);
lean_dec(v_a_2881_);
lean_dec_ref(v_a_2880_);
lean_dec(v_a_2879_);
lean_dec_ref(v_a_2878_);
lean_dec(v_a_2877_);
lean_dec_ref(v_a_2876_);
return v_res_2885_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__3___redArg(lean_object* v_a_2886_, lean_object* v_b_2887_, lean_object* v_x_2888_){
_start:
{
if (!lean_is_scalar(v_x_2888_))
{
lean_object* v_key_2889_; lean_object* v_value_2890_; lean_object* v_tail_2891_; lean_object* v___x_2893_; uint8_t v_isShared_2894_; uint8_t v_isSharedCheck_2903_; 
v_key_2889_ = lean_ctor_get(v_x_2888_, 0);
v_value_2890_ = lean_ctor_get(v_x_2888_, 1);
v_tail_2891_ = lean_ctor_get(v_x_2888_, 2);
v_isSharedCheck_2903_ = !lean_is_exclusive(v_x_2888_);
if (v_isSharedCheck_2903_ == 0)
{
v___x_2893_ = v_x_2888_;
v_isShared_2894_ = v_isSharedCheck_2903_;
goto v_resetjp_2892_;
}
else
{
lean_inc(v_tail_2891_);
lean_inc(v_value_2890_);
lean_inc(v_key_2889_);
lean_dec(v_x_2888_);
v___x_2893_ = lean_box(0);
v_isShared_2894_ = v_isSharedCheck_2903_;
goto v_resetjp_2892_;
}
v_resetjp_2892_:
{
uint8_t v___x_2895_; 
v___x_2895_ = lean_string_dec_eq(v_key_2889_, v_a_2886_);
if (v___x_2895_ == 0)
{
lean_object* v___x_2896_; lean_object* v___x_2898_; 
v___x_2896_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__3___redArg(v_a_2886_, v_b_2887_, v_tail_2891_);
if (v_isShared_2894_ == 0)
{
lean_ctor_set(v___x_2893_, 2, v___x_2896_);
v___x_2898_ = v___x_2893_;
goto v_reusejp_2897_;
}
else
{
lean_object* v_reuseFailAlloc_2899_; 
v_reuseFailAlloc_2899_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2899_, 0, v_key_2889_);
lean_ctor_set(v_reuseFailAlloc_2899_, 1, v_value_2890_);
lean_ctor_set(v_reuseFailAlloc_2899_, 2, v___x_2896_);
v___x_2898_ = v_reuseFailAlloc_2899_;
goto v_reusejp_2897_;
}
v_reusejp_2897_:
{
return v___x_2898_;
}
}
else
{
lean_object* v___x_2901_; 
lean_dec(v_value_2890_);
lean_dec(v_key_2889_);
if (v_isShared_2894_ == 0)
{
lean_ctor_set(v___x_2893_, 1, v_b_2887_);
lean_ctor_set(v___x_2893_, 0, v_a_2886_);
v___x_2901_ = v___x_2893_;
goto v_reusejp_2900_;
}
else
{
lean_object* v_reuseFailAlloc_2902_; 
v_reuseFailAlloc_2902_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2902_, 0, v_a_2886_);
lean_ctor_set(v_reuseFailAlloc_2902_, 1, v_b_2887_);
lean_ctor_set(v_reuseFailAlloc_2902_, 2, v_tail_2891_);
v___x_2901_ = v_reuseFailAlloc_2902_;
goto v_reusejp_2900_;
}
v_reusejp_2900_:
{
return v___x_2901_;
}
}
}
}
else
{
lean_dec(v_b_2887_);
lean_dec_ref(v_a_2886_);
return v_x_2888_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_x_2904_, lean_object* v_x_2905_){
_start:
{
if (!lean_is_scalar(v_x_2905_))
{
lean_object* v_key_2906_; lean_object* v_value_2907_; lean_object* v_tail_2908_; lean_object* v___x_2910_; uint8_t v_isShared_2911_; uint8_t v_isSharedCheck_2931_; 
v_key_2906_ = lean_ctor_get(v_x_2905_, 0);
v_value_2907_ = lean_ctor_get(v_x_2905_, 1);
v_tail_2908_ = lean_ctor_get(v_x_2905_, 2);
v_isSharedCheck_2931_ = !lean_is_exclusive(v_x_2905_);
if (v_isSharedCheck_2931_ == 0)
{
v___x_2910_ = v_x_2905_;
v_isShared_2911_ = v_isSharedCheck_2931_;
goto v_resetjp_2909_;
}
else
{
lean_inc(v_tail_2908_);
lean_inc(v_value_2907_);
lean_inc(v_key_2906_);
lean_dec(v_x_2905_);
v___x_2910_ = lean_box(0);
v_isShared_2911_ = v_isSharedCheck_2931_;
goto v_resetjp_2909_;
}
v_resetjp_2909_:
{
lean_object* v___x_2912_; uint64_t v___x_2913_; uint64_t v___x_2914_; uint64_t v___x_2915_; uint64_t v_fold_2916_; uint64_t v___x_2917_; uint64_t v___x_2918_; uint64_t v___x_2919_; size_t v___x_2920_; size_t v___x_2921_; size_t v___x_2922_; size_t v___x_2923_; size_t v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2927_; 
v___x_2912_ = lean_array_get_size(v_x_2904_);
v___x_2913_ = lean_string_hash(v_key_2906_);
v___x_2914_ = 32ULL;
v___x_2915_ = lean_uint64_shift_right(v___x_2913_, v___x_2914_);
v_fold_2916_ = lean_uint64_xor(v___x_2913_, v___x_2915_);
v___x_2917_ = 16ULL;
v___x_2918_ = lean_uint64_shift_right(v_fold_2916_, v___x_2917_);
v___x_2919_ = lean_uint64_xor(v_fold_2916_, v___x_2918_);
v___x_2920_ = lean_uint64_to_usize(v___x_2919_);
v___x_2921_ = lean_usize_of_nat(v___x_2912_);
v___x_2922_ = ((size_t)1ULL);
v___x_2923_ = lean_usize_sub(v___x_2921_, v___x_2922_);
v___x_2924_ = lean_usize_land(v___x_2920_, v___x_2923_);
v___x_2925_ = lean_array_uget_borrowed(v_x_2904_, v___x_2924_);
lean_inc(v___x_2925_);
if (v_isShared_2911_ == 0)
{
lean_ctor_set(v___x_2910_, 2, v___x_2925_);
v___x_2927_ = v___x_2910_;
goto v_reusejp_2926_;
}
else
{
lean_object* v_reuseFailAlloc_2930_; 
v_reuseFailAlloc_2930_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2930_, 0, v_key_2906_);
lean_ctor_set(v_reuseFailAlloc_2930_, 1, v_value_2907_);
lean_ctor_set(v_reuseFailAlloc_2930_, 2, v___x_2925_);
v___x_2927_ = v_reuseFailAlloc_2930_;
goto v_reusejp_2926_;
}
v_reusejp_2926_:
{
lean_object* v___x_2928_; 
v___x_2928_ = lean_array_uset(v_x_2904_, v___x_2924_, v___x_2927_);
v_x_2904_ = v___x_2928_;
v_x_2905_ = v_tail_2908_;
goto _start;
}
}
}
else
{
return v_x_2904_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2_spec__3___redArg(lean_object* v_i_2932_, lean_object* v_source_2933_, lean_object* v_target_2934_){
_start:
{
lean_object* v___x_2935_; uint8_t v___x_2936_; 
v___x_2935_ = lean_array_get_size(v_source_2933_);
v___x_2936_ = lean_nat_dec_lt(v_i_2932_, v___x_2935_);
if (v___x_2936_ == 0)
{
lean_dec_ref(v_source_2933_);
lean_dec(v_i_2932_);
return v_target_2934_;
}
else
{
lean_object* v_xs_2937_; lean_object* v_es_2938_; lean_object* v___x_2939_; lean_object* v_source_2940_; lean_object* v_target_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; 
v_xs_2937_ = lean_ensure_exclusive_array(v_source_2933_);
v_es_2938_ = lean_array_fget_borrowed(v_xs_2937_, v_i_2932_);
v___x_2939_ = lean_box(0);
v_source_2940_ = lean_array_fset_exclusive_no_dec(v_xs_2937_, v_i_2932_, v___x_2939_);
v_target_2941_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2_spec__3_spec__5___redArg(v_target_2934_, v_es_2938_);
v___x_2942_ = lean_unsigned_to_nat(1u);
v___x_2943_ = lean_nat_add(v_i_2932_, v___x_2942_);
lean_dec(v_i_2932_);
v_i_2932_ = v___x_2943_;
v_source_2933_ = v_source_2940_;
v_target_2934_ = v_target_2941_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2___redArg(lean_object* v_data_2945_){
_start:
{
lean_object* v___x_2946_; lean_object* v___x_2947_; lean_object* v_nbuckets_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; 
v___x_2946_ = lean_array_get_size(v_data_2945_);
v___x_2947_ = lean_unsigned_to_nat(2u);
v_nbuckets_2948_ = lean_nat_mul(v___x_2946_, v___x_2947_);
v___x_2949_ = lean_unsigned_to_nat(0u);
v___x_2950_ = lean_box(0);
v___x_2951_ = lean_mk_array(v_nbuckets_2948_, v___x_2950_);
v___x_2952_ = lean_array_propagate_mark(v_data_2945_, v___x_2951_);
v___x_2953_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2_spec__3___redArg(v___x_2949_, v_data_2945_, v___x_2952_);
return v___x_2953_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0_spec__0___redArg(lean_object* v_a_2954_, lean_object* v_x_2955_){
_start:
{
if (!lean_is_scalar(v_x_2955_))
{
lean_object* v_key_2957_; lean_object* v_tail_2958_; uint8_t v___x_2959_; 
v_key_2957_ = lean_ctor_get(v_x_2955_, 0);
v_tail_2958_ = lean_ctor_get(v_x_2955_, 2);
v___x_2959_ = lean_string_dec_eq(v_key_2957_, v_a_2954_);
if (v___x_2959_ == 0)
{
v_x_2955_ = v_tail_2958_;
goto _start;
}
else
{
return v___x_2959_;
}
}
else
{
uint8_t v___x_2956_; 
v___x_2956_ = 0;
return v___x_2956_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0_spec__0___redArg___boxed(lean_object* v_a_2961_, lean_object* v_x_2962_){
_start:
{
uint8_t v_res_2963_; lean_object* v_r_2964_; 
v_res_2963_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0_spec__0___redArg(v_a_2961_, v_x_2962_);
lean_dec(v_x_2962_);
lean_dec_ref(v_a_2961_);
v_r_2964_ = lean_box(v_res_2963_);
return v_r_2964_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1___redArg(lean_object* v_m_2965_, lean_object* v_a_2966_, lean_object* v_b_2967_){
_start:
{
lean_object* v_size_2968_; lean_object* v_buckets_2969_; lean_object* v___x_2971_; uint8_t v_isShared_2972_; uint8_t v_isSharedCheck_3012_; 
v_size_2968_ = lean_ctor_get(v_m_2965_, 0);
v_buckets_2969_ = lean_ctor_get(v_m_2965_, 1);
v_isSharedCheck_3012_ = !lean_is_exclusive(v_m_2965_);
if (v_isSharedCheck_3012_ == 0)
{
v___x_2971_ = v_m_2965_;
v_isShared_2972_ = v_isSharedCheck_3012_;
goto v_resetjp_2970_;
}
else
{
lean_inc(v_buckets_2969_);
lean_inc(v_size_2968_);
lean_dec(v_m_2965_);
v___x_2971_ = lean_box(0);
v_isShared_2972_ = v_isSharedCheck_3012_;
goto v_resetjp_2970_;
}
v_resetjp_2970_:
{
lean_object* v___x_2973_; uint64_t v___x_2974_; uint64_t v___x_2975_; uint64_t v___x_2976_; uint64_t v_fold_2977_; uint64_t v___x_2978_; uint64_t v___x_2979_; uint64_t v___x_2980_; size_t v___x_2981_; size_t v___x_2982_; size_t v___x_2983_; size_t v___x_2984_; size_t v___x_2985_; lean_object* v_bkt_2986_; uint8_t v___x_2987_; 
v___x_2973_ = lean_array_get_size(v_buckets_2969_);
v___x_2974_ = lean_string_hash(v_a_2966_);
v___x_2975_ = 32ULL;
v___x_2976_ = lean_uint64_shift_right(v___x_2974_, v___x_2975_);
v_fold_2977_ = lean_uint64_xor(v___x_2974_, v___x_2976_);
v___x_2978_ = 16ULL;
v___x_2979_ = lean_uint64_shift_right(v_fold_2977_, v___x_2978_);
v___x_2980_ = lean_uint64_xor(v_fold_2977_, v___x_2979_);
v___x_2981_ = lean_uint64_to_usize(v___x_2980_);
v___x_2982_ = lean_usize_of_nat(v___x_2973_);
v___x_2983_ = ((size_t)1ULL);
v___x_2984_ = lean_usize_sub(v___x_2982_, v___x_2983_);
v___x_2985_ = lean_usize_land(v___x_2981_, v___x_2984_);
v_bkt_2986_ = lean_array_uget_borrowed(v_buckets_2969_, v___x_2985_);
v___x_2987_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0_spec__0___redArg(v_a_2966_, v_bkt_2986_);
if (v___x_2987_ == 0)
{
lean_object* v___x_2988_; lean_object* v_size_x27_2989_; lean_object* v___x_2990_; lean_object* v_buckets_x27_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; uint8_t v___x_2997_; 
v___x_2988_ = lean_unsigned_to_nat(1u);
v_size_x27_2989_ = lean_nat_add(v_size_2968_, v___x_2988_);
lean_dec(v_size_2968_);
lean_inc(v_bkt_2986_);
v___x_2990_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2990_, 0, v_a_2966_);
lean_ctor_set(v___x_2990_, 1, v_b_2967_);
lean_ctor_set(v___x_2990_, 2, v_bkt_2986_);
v_buckets_x27_2991_ = lean_array_uset(v_buckets_2969_, v___x_2985_, v___x_2990_);
v___x_2992_ = lean_unsigned_to_nat(4u);
v___x_2993_ = lean_nat_mul(v_size_x27_2989_, v___x_2992_);
v___x_2994_ = lean_unsigned_to_nat(3u);
v___x_2995_ = lean_nat_div(v___x_2993_, v___x_2994_);
lean_dec(v___x_2993_);
v___x_2996_ = lean_array_get_size(v_buckets_x27_2991_);
v___x_2997_ = lean_nat_dec_le(v___x_2995_, v___x_2996_);
lean_dec(v___x_2995_);
if (v___x_2997_ == 0)
{
lean_object* v_val_2998_; lean_object* v___x_3000_; 
v_val_2998_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2___redArg(v_buckets_x27_2991_);
if (v_isShared_2972_ == 0)
{
lean_ctor_set(v___x_2971_, 1, v_val_2998_);
lean_ctor_set(v___x_2971_, 0, v_size_x27_2989_);
v___x_3000_ = v___x_2971_;
goto v_reusejp_2999_;
}
else
{
lean_object* v_reuseFailAlloc_3001_; 
v_reuseFailAlloc_3001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3001_, 0, v_size_x27_2989_);
lean_ctor_set(v_reuseFailAlloc_3001_, 1, v_val_2998_);
v___x_3000_ = v_reuseFailAlloc_3001_;
goto v_reusejp_2999_;
}
v_reusejp_2999_:
{
return v___x_3000_;
}
}
else
{
lean_object* v___x_3003_; 
if (v_isShared_2972_ == 0)
{
lean_ctor_set(v___x_2971_, 1, v_buckets_x27_2991_);
lean_ctor_set(v___x_2971_, 0, v_size_x27_2989_);
v___x_3003_ = v___x_2971_;
goto v_reusejp_3002_;
}
else
{
lean_object* v_reuseFailAlloc_3004_; 
v_reuseFailAlloc_3004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3004_, 0, v_size_x27_2989_);
lean_ctor_set(v_reuseFailAlloc_3004_, 1, v_buckets_x27_2991_);
v___x_3003_ = v_reuseFailAlloc_3004_;
goto v_reusejp_3002_;
}
v_reusejp_3002_:
{
return v___x_3003_;
}
}
}
else
{
lean_object* v___x_3005_; lean_object* v_buckets_x27_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3010_; 
lean_inc(v_bkt_2986_);
v___x_3005_ = lean_box(0);
v_buckets_x27_3006_ = lean_array_uset(v_buckets_2969_, v___x_2985_, v___x_3005_);
v___x_3007_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__3___redArg(v_a_2966_, v_b_2967_, v_bkt_2986_);
v___x_3008_ = lean_array_uset(v_buckets_x27_3006_, v___x_2985_, v___x_3007_);
if (v_isShared_2972_ == 0)
{
lean_ctor_set(v___x_2971_, 1, v___x_3008_);
v___x_3010_ = v___x_2971_;
goto v_reusejp_3009_;
}
else
{
lean_object* v_reuseFailAlloc_3011_; 
v_reuseFailAlloc_3011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3011_, 0, v_size_2968_);
lean_ctor_set(v_reuseFailAlloc_3011_, 1, v___x_3008_);
v___x_3010_ = v_reuseFailAlloc_3011_;
goto v_reusejp_3009_;
}
v_reusejp_3009_:
{
return v___x_3010_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0___redArg(lean_object* v_m_3013_, lean_object* v_a_3014_){
_start:
{
lean_object* v_buckets_3015_; lean_object* v___x_3016_; uint64_t v___x_3017_; uint64_t v___x_3018_; uint64_t v___x_3019_; uint64_t v_fold_3020_; uint64_t v___x_3021_; uint64_t v___x_3022_; uint64_t v___x_3023_; size_t v___x_3024_; size_t v___x_3025_; size_t v___x_3026_; size_t v___x_3027_; size_t v___x_3028_; lean_object* v___x_3029_; uint8_t v___x_3030_; 
v_buckets_3015_ = lean_ctor_get(v_m_3013_, 1);
v___x_3016_ = lean_array_get_size(v_buckets_3015_);
v___x_3017_ = lean_string_hash(v_a_3014_);
v___x_3018_ = 32ULL;
v___x_3019_ = lean_uint64_shift_right(v___x_3017_, v___x_3018_);
v_fold_3020_ = lean_uint64_xor(v___x_3017_, v___x_3019_);
v___x_3021_ = 16ULL;
v___x_3022_ = lean_uint64_shift_right(v_fold_3020_, v___x_3021_);
v___x_3023_ = lean_uint64_xor(v_fold_3020_, v___x_3022_);
v___x_3024_ = lean_uint64_to_usize(v___x_3023_);
v___x_3025_ = lean_usize_of_nat(v___x_3016_);
v___x_3026_ = ((size_t)1ULL);
v___x_3027_ = lean_usize_sub(v___x_3025_, v___x_3026_);
v___x_3028_ = lean_usize_land(v___x_3024_, v___x_3027_);
v___x_3029_ = lean_array_uget_borrowed(v_buckets_3015_, v___x_3028_);
v___x_3030_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0_spec__0___redArg(v_a_3014_, v___x_3029_);
return v___x_3030_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0___redArg___boxed(lean_object* v_m_3031_, lean_object* v_a_3032_){
_start:
{
uint8_t v_res_3033_; lean_object* v_r_3034_; 
v_res_3033_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0___redArg(v_m_3031_, v_a_3032_);
lean_dec_ref(v_a_3032_);
lean_dec_ref(v_m_3031_);
v_r_3034_ = lean_box(v_res_3033_);
return v_r_3034_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Rewrites_takeListAux_spec__2___redArg(lean_object* v_cfg_3035_, lean_object* v_as_x27_3036_, lean_object* v_b_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_){
_start:
{
if (!lean_is_scalar(v_as_x27_3036_))
{
lean_object* v_head_3044_; lean_object* v_snd_3045_; lean_object* v_snd_3046_; lean_object* v___x_3048_; uint8_t v_isShared_3049_; uint8_t v_isSharedCheck_3165_; 
v_head_3044_ = lean_ctor_get(v_as_x27_3036_, 0);
v_snd_3045_ = lean_ctor_get(v_head_3044_, 1);
v_snd_3046_ = lean_ctor_get(v_b_3037_, 1);
v_isSharedCheck_3165_ = !lean_is_exclusive(v_b_3037_);
if (v_isSharedCheck_3165_ == 0)
{
lean_object* v_unused_3166_; 
v_unused_3166_ = lean_ctor_get(v_b_3037_, 0);
lean_dec(v_unused_3166_);
v___x_3048_ = v_b_3037_;
v_isShared_3049_ = v_isSharedCheck_3165_;
goto v_resetjp_3047_;
}
else
{
lean_inc(v_snd_3046_);
lean_dec(v_b_3037_);
v___x_3048_ = lean_box(0);
v_isShared_3049_ = v_isSharedCheck_3165_;
goto v_resetjp_3047_;
}
v_resetjp_3047_:
{
lean_object* v_tail_3050_; lean_object* v_fst_3051_; lean_object* v_fst_3052_; lean_object* v_snd_3053_; lean_object* v_fst_3054_; lean_object* v_snd_3055_; lean_object* v___x_3057_; uint8_t v_isShared_3058_; uint8_t v_isSharedCheck_3164_; 
v_tail_3050_ = lean_ctor_get(v_as_x27_3036_, 1);
v_fst_3051_ = lean_ctor_get(v_head_3044_, 0);
v_fst_3052_ = lean_ctor_get(v_snd_3045_, 0);
v_snd_3053_ = lean_ctor_get(v_snd_3045_, 1);
v_fst_3054_ = lean_ctor_get(v_snd_3046_, 0);
v_snd_3055_ = lean_ctor_get(v_snd_3046_, 1);
v_isSharedCheck_3164_ = !lean_is_exclusive(v_snd_3046_);
if (v_isSharedCheck_3164_ == 0)
{
v___x_3057_ = v_snd_3046_;
v_isShared_3058_ = v_isSharedCheck_3164_;
goto v_resetjp_3056_;
}
else
{
lean_inc(v_snd_3055_);
lean_inc(v_fst_3054_);
lean_dec(v_snd_3046_);
v___x_3057_ = lean_box(0);
v_isShared_3058_ = v_isSharedCheck_3164_;
goto v_resetjp_3056_;
}
v_resetjp_3056_:
{
lean_object* v___x_3059_; lean_object* v___y_3060_; uint8_t v___y_3061_; 
v___x_3059_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_getRemainingHeartbeats___redArg(v___y_3040_);
v___y_3060_ = _res.v0;
v___y_3061_ = _res.v1;
}
if (v___y_3061_ == 0)
{
uint8_t v_stopAtRfl_3062_; lean_object* v_max_3063_; lean_object* v_minHeartbeats_3064_; lean_object* v_goal_3065_; lean_object* v_target_3066_; uint8_t v_side_3067_; lean_object* v_mctx_3068_; uint8_t v___x_3069_; 
v_stopAtRfl_3062_ = lean_ctor_get_uint8(v_cfg_3035_, sizeof(void*)*5);
v_max_3063_ = lean_ctor_get(v_cfg_3035_, 0);
v_minHeartbeats_3064_ = lean_ctor_get(v_cfg_3035_, 1);
v_goal_3065_ = lean_ctor_get(v_cfg_3035_, 2);
v_target_3066_ = lean_ctor_get(v_cfg_3035_, 3);
v_side_3067_ = lean_ctor_get_uint8(v_cfg_3035_, sizeof(void*)*5 + 1);
v_mctx_3068_ = lean_ctor_get(v_cfg_3035_, 4);
v___x_3069_ = lean_nat_dec_lt(v___y_3060_, v_minHeartbeats_3064_);
lean_dec(v___y_3060_);
if (v___x_3069_ == 0)
{
lean_object* v___x_3070_; uint8_t v___x_3071_; 
v___x_3070_ = lean_array_get_size(v_snd_3055_);
v___x_3071_ = lean_nat_dec_le(v_max_3063_, v___x_3070_);
if (v___x_3071_ == 0)
{
lean_object* v___x_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; lean_object* v___y_3075_; uint8_t v___y_3076_; 
v___x_3072_ = lean_box(v_side_3067_);
lean_inc(v_snd_3053_);
lean_inc(v_fst_3052_);
lean_inc(v_fst_3051_);
lean_inc_ref(v_target_3066_);
lean_inc(v_goal_3065_);
lean_inc_ref_n(v_mctx_3068_, 2);
v___x_3073_ = lean_alloc_closure((void*)(l_Lean_Meta_Rewrites_rwLemma___boxed), 12, 7);
lean_closure_set(v___x_3073_, 0, v_mctx_3068_);
lean_closure_set(v___x_3073_, 1, v_goal_3065_);
lean_closure_set(v___x_3073_, 2, v_target_3066_);
lean_closure_set(v___x_3073_, 3, v___x_3072_);
lean_closure_set(v___x_3073_, 4, v_fst_3051_);
lean_closure_set(v___x_3073_, 5, v_fst_3052_);
lean_closure_set(v___x_3073_, 6, v_snd_3053_);
v___x_3074_ = lean_alloc_closure((void*)(l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__0___boxed), 8, 3);
lean_closure_set(v___x_3074_, 0, lean_box(0));
lean_closure_set(v___x_3074_, 1, v_mctx_3068_);
lean_closure_set(v___x_3074_, 2, v___x_3073_);
{
struct lean_results_1 _res = l_Lean_withoutModifyingState___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__1___redArg(v___x_3074_, v___y_3038_, v___y_3039_, v___y_3040_, v___y_3041_);
v___y_3075_ = _res.v0;
v___y_3076_ = _res.v1;
}
if (v___y_3076_ == 0)
{
if (!lean_is_scalar(v___y_3075_))
{
lean_object* v_val_3085_; lean_object* v___x_3087_; uint8_t v_isShared_3088_; uint8_t v_isSharedCheck_3145_; 
v_val_3085_ = lean_ctor_get(v___y_3075_, 0);
v_isSharedCheck_3145_ = !lean_is_exclusive(v___y_3075_);
if (v_isSharedCheck_3145_ == 0)
{
v___x_3087_ = v___y_3075_;
v_isShared_3088_ = v_isSharedCheck_3145_;
goto v_resetjp_3086_;
}
else
{
lean_inc(v_val_3085_);
lean_dec(v___y_3075_);
v___x_3087_ = lean_box(0);
v_isShared_3088_ = v_isSharedCheck_3145_;
goto v_resetjp_3086_;
}
v_resetjp_3086_:
{
lean_object* v_result_3089_; lean_object* v_mctx_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___y_3093_; uint8_t v___y_3094_; 
v_result_3089_ = lean_ctor_get(v_val_3085_, 2);
v_mctx_3090_ = lean_ctor_get(v_val_3085_, 3);
lean_inc(v_val_3085_);
v___x_3091_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_RewriteResult_ppResult___boxed), 6, 1);
lean_closure_set(v___x_3091_, 0, v_val_3085_);
lean_inc_ref(v_mctx_3090_);
v___x_3092_ = lean_alloc_closure((void*)(l_Lean_Meta_withMCtx___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__0___boxed), 8, 3);
lean_closure_set(v___x_3092_, 0, lean_box(0));
lean_closure_set(v___x_3092_, 1, v_mctx_3090_);
lean_closure_set(v___x_3092_, 2, v___x_3091_);
{
struct lean_results_1 _res = l_Lean_withoutModifyingState___at___00Lean_Meta_Rewrites_dischargableWithRfl_x3f_spec__1___redArg(v___x_3092_, v___y_3038_, v___y_3039_, v___y_3040_, v___y_3041_);
v___y_3093_ = _res.v0;
v___y_3094_ = _res.v1;
}
if (v___y_3094_ == 0)
{
uint8_t v___x_3095_; 
v___x_3095_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0___redArg(v_fst_3054_, v___y_3093_);
if (v___x_3095_ == 0)
{
lean_object* v_eNew_3096_; lean_object* v___y_3097_; uint8_t v___y_3098_; 
v_eNew_3096_ = lean_ctor_get(v_result_3089_, 0);
lean_inc_ref(v_eNew_3096_);
lean_inc_ref(v_mctx_3090_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_dischargableWithRfl_x3f(v_mctx_3090_, v_eNew_3096_, v___y_3038_, v___y_3039_, v___y_3040_, v___y_3041_);
v___y_3097_ = _res.v0;
v___y_3098_ = _res.v1;
}
if (v___y_3098_ == 0)
{
if (v_stopAtRfl_3062_ == 0)
{
lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___x_3103_; 
lean_dec(v___y_3097_);
lean_del_object(v___x_3087_);
v___x_3099_ = lean_box(0);
v___x_3100_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1___redArg(v_fst_3054_, v___y_3093_, v___x_3099_);
v___x_3101_ = lean_array_push(v_snd_3055_, v_val_3085_);
if (v_isShared_3058_ == 0)
{
lean_ctor_set(v___x_3057_, 1, v___x_3101_);
lean_ctor_set(v___x_3057_, 0, v___x_3100_);
v___x_3103_ = v___x_3057_;
goto v_reusejp_3102_;
}
else
{
lean_object* v_reuseFailAlloc_3109_; 
v_reuseFailAlloc_3109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3109_, 0, v___x_3100_);
lean_ctor_set(v_reuseFailAlloc_3109_, 1, v___x_3101_);
v___x_3103_ = v_reuseFailAlloc_3109_;
goto v_reusejp_3102_;
}
v_reusejp_3102_:
{
lean_object* v___x_3105_; 
if (v_isShared_3049_ == 0)
{
lean_ctor_set(v___x_3048_, 1, v___x_3103_);
lean_ctor_set(v___x_3048_, 0, v___x_3059_);
v___x_3105_ = v___x_3048_;
goto v_reusejp_3104_;
}
else
{
lean_object* v_reuseFailAlloc_3108_; 
v_reuseFailAlloc_3108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3108_, 0, v___x_3059_);
lean_ctor_set(v_reuseFailAlloc_3108_, 1, v___x_3103_);
v___x_3105_ = v_reuseFailAlloc_3108_;
goto v_reusejp_3104_;
}
v_reusejp_3104_:
{
v_as_x27_3036_ = v_tail_3050_;
v_b_3037_ = v___x_3105_;
goto _start;
}
}
}
else
{
uint8_t v___x_3110_; 
v___x_3110_ = lean_unbox(v___y_3097_);
lean_dec(v___y_3097_);
if (v___x_3110_ == 0)
{
lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3115_; 
lean_del_object(v___x_3087_);
v___x_3111_ = lean_box(0);
v___x_3112_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1___redArg(v_fst_3054_, v___y_3093_, v___x_3111_);
v___x_3113_ = lean_array_push(v_snd_3055_, v_val_3085_);
if (v_isShared_3058_ == 0)
{
lean_ctor_set(v___x_3057_, 1, v___x_3113_);
lean_ctor_set(v___x_3057_, 0, v___x_3112_);
v___x_3115_ = v___x_3057_;
goto v_reusejp_3114_;
}
else
{
lean_object* v_reuseFailAlloc_3121_; 
v_reuseFailAlloc_3121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3121_, 0, v___x_3112_);
lean_ctor_set(v_reuseFailAlloc_3121_, 1, v___x_3113_);
v___x_3115_ = v_reuseFailAlloc_3121_;
goto v_reusejp_3114_;
}
v_reusejp_3114_:
{
lean_object* v___x_3117_; 
if (v_isShared_3049_ == 0)
{
lean_ctor_set(v___x_3048_, 1, v___x_3115_);
lean_ctor_set(v___x_3048_, 0, v___x_3059_);
v___x_3117_ = v___x_3048_;
goto v_reusejp_3116_;
}
else
{
lean_object* v_reuseFailAlloc_3120_; 
v_reuseFailAlloc_3120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3120_, 0, v___x_3059_);
lean_ctor_set(v_reuseFailAlloc_3120_, 1, v___x_3115_);
v___x_3117_ = v_reuseFailAlloc_3120_;
goto v_reusejp_3116_;
}
v_reusejp_3116_:
{
v_as_x27_3036_ = v_tail_3050_;
v_b_3037_ = v___x_3117_;
goto _start;
}
}
}
else
{
lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___x_3126_; 
lean_dec(v___y_3093_);
lean_dec_ref(v_cfg_3035_);
v___x_3122_ = lean_unsigned_to_nat(1u);
v___x_3123_ = lean_mk_empty_array_with_capacity(v___x_3122_);
v___x_3124_ = lean_array_push(v___x_3123_, v_val_3085_);
if (v_isShared_3088_ == 0)
{
lean_ctor_set(v___x_3087_, 0, v___x_3124_);
v___x_3126_ = v___x_3087_;
goto v_reusejp_3125_;
}
else
{
lean_object* v_reuseFailAlloc_3134_; 
v_reuseFailAlloc_3134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3134_, 0, v___x_3124_);
v___x_3126_ = v_reuseFailAlloc_3134_;
goto v_reusejp_3125_;
}
v_reusejp_3125_:
{
lean_object* v___x_3128_; 
if (v_isShared_3058_ == 0)
{
v___x_3128_ = v___x_3057_;
goto v_reusejp_3127_;
}
else
{
lean_object* v_reuseFailAlloc_3133_; 
v_reuseFailAlloc_3133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3133_, 0, v_fst_3054_);
lean_ctor_set(v_reuseFailAlloc_3133_, 1, v_snd_3055_);
v___x_3128_ = v_reuseFailAlloc_3133_;
goto v_reusejp_3127_;
}
v_reusejp_3127_:
{
lean_object* v___x_3130_; 
if (v_isShared_3049_ == 0)
{
lean_ctor_set(v___x_3048_, 1, v___x_3128_);
lean_ctor_set(v___x_3048_, 0, v___x_3126_);
v___x_3130_ = v___x_3048_;
goto v_reusejp_3129_;
}
else
{
lean_object* v_reuseFailAlloc_3132_; 
v_reuseFailAlloc_3132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3132_, 0, v___x_3126_);
lean_ctor_set(v_reuseFailAlloc_3132_, 1, v___x_3128_);
v___x_3130_ = v_reuseFailAlloc_3132_;
goto v_reusejp_3129_;
}
v_reusejp_3129_:
{
uint8_t v_tag_3131_; 
v_tag_3131_ = 0;
struct lean_results_1 _res = {v___x_3130_, v_tag_3131_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_3135_; 
lean_dec(v___y_3093_);
lean_del_object(v___x_3087_);
lean_dec(v_val_3085_);
lean_del_object(v___x_3057_);
lean_dec(v_snd_3055_);
lean_dec(v_fst_3054_);
lean_del_object(v___x_3048_);
lean_dec_ref(v_cfg_3035_);
v_tag_3135_ = 1;
struct lean_results_1 _res = {v___y_3097_, v_tag_3135_};
return _res;
}
}
else
{
lean_object* v___x_3137_; 
lean_dec(v___y_3093_);
lean_del_object(v___x_3087_);
lean_dec(v_val_3085_);
if (v_isShared_3058_ == 0)
{
v___x_3137_ = v___x_3057_;
goto v_reusejp_3136_;
}
else
{
lean_object* v_reuseFailAlloc_3143_; 
v_reuseFailAlloc_3143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3143_, 0, v_fst_3054_);
lean_ctor_set(v_reuseFailAlloc_3143_, 1, v_snd_3055_);
v___x_3137_ = v_reuseFailAlloc_3143_;
goto v_reusejp_3136_;
}
v_reusejp_3136_:
{
lean_object* v___x_3139_; 
if (v_isShared_3049_ == 0)
{
lean_ctor_set(v___x_3048_, 1, v___x_3137_);
lean_ctor_set(v___x_3048_, 0, v___x_3059_);
v___x_3139_ = v___x_3048_;
goto v_reusejp_3138_;
}
else
{
lean_object* v_reuseFailAlloc_3142_; 
v_reuseFailAlloc_3142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3142_, 0, v___x_3059_);
lean_ctor_set(v_reuseFailAlloc_3142_, 1, v___x_3137_);
v___x_3139_ = v_reuseFailAlloc_3142_;
goto v_reusejp_3138_;
}
v_reusejp_3138_:
{
v_as_x27_3036_ = v_tail_3050_;
v_b_3037_ = v___x_3139_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_3144_; 
lean_del_object(v___x_3087_);
lean_dec(v_val_3085_);
lean_del_object(v___x_3057_);
lean_dec(v_snd_3055_);
lean_dec(v_fst_3054_);
lean_del_object(v___x_3048_);
lean_dec_ref(v_cfg_3035_);
v_tag_3144_ = 1;
struct lean_results_1 _res = {v___y_3093_, v_tag_3144_};
return _res;
}
}
}
else
{
lean_object* v___x_3078_; 
if (v_isShared_3058_ == 0)
{
v___x_3078_ = v___x_3057_;
goto v_reusejp_3077_;
}
else
{
lean_object* v_reuseFailAlloc_3084_; 
v_reuseFailAlloc_3084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3084_, 0, v_fst_3054_);
lean_ctor_set(v_reuseFailAlloc_3084_, 1, v_snd_3055_);
v___x_3078_ = v_reuseFailAlloc_3084_;
goto v_reusejp_3077_;
}
v_reusejp_3077_:
{
lean_object* v___x_3080_; 
if (v_isShared_3049_ == 0)
{
lean_ctor_set(v___x_3048_, 1, v___x_3078_);
lean_ctor_set(v___x_3048_, 0, v___x_3059_);
v___x_3080_ = v___x_3048_;
goto v_reusejp_3079_;
}
else
{
lean_object* v_reuseFailAlloc_3083_; 
v_reuseFailAlloc_3083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3083_, 0, v___x_3059_);
lean_ctor_set(v_reuseFailAlloc_3083_, 1, v___x_3078_);
v___x_3080_ = v_reuseFailAlloc_3083_;
goto v_reusejp_3079_;
}
v_reusejp_3079_:
{
v_as_x27_3036_ = v_tail_3050_;
v_b_3037_ = v___x_3080_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_3146_; 
lean_del_object(v___x_3057_);
lean_dec(v_snd_3055_);
lean_dec(v_fst_3054_);
lean_del_object(v___x_3048_);
lean_dec_ref(v_cfg_3035_);
v_tag_3146_ = 1;
struct lean_results_1 _res = {v___y_3075_, v_tag_3146_};
return _res;
}
}
else
{
lean_object* v___x_3147_; lean_object* v___x_3149_; 
lean_dec_ref(v_cfg_3035_);
lean_inc(v_snd_3055_);
v___x_3147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3147_, 0, v_snd_3055_);
if (v_isShared_3058_ == 0)
{
v___x_3149_ = v___x_3057_;
goto v_reusejp_3148_;
}
else
{
lean_object* v_reuseFailAlloc_3154_; 
v_reuseFailAlloc_3154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3154_, 0, v_fst_3054_);
lean_ctor_set(v_reuseFailAlloc_3154_, 1, v_snd_3055_);
v___x_3149_ = v_reuseFailAlloc_3154_;
goto v_reusejp_3148_;
}
v_reusejp_3148_:
{
lean_object* v___x_3151_; 
if (v_isShared_3049_ == 0)
{
lean_ctor_set(v___x_3048_, 1, v___x_3149_);
lean_ctor_set(v___x_3048_, 0, v___x_3147_);
v___x_3151_ = v___x_3048_;
goto v_reusejp_3150_;
}
else
{
lean_object* v_reuseFailAlloc_3153_; 
v_reuseFailAlloc_3153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3153_, 0, v___x_3147_);
lean_ctor_set(v_reuseFailAlloc_3153_, 1, v___x_3149_);
v___x_3151_ = v_reuseFailAlloc_3153_;
goto v_reusejp_3150_;
}
v_reusejp_3150_:
{
uint8_t v_tag_3152_; 
v_tag_3152_ = 0;
struct lean_results_1 _res = {v___x_3151_, v_tag_3152_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3155_; lean_object* v___x_3157_; 
lean_dec_ref(v_cfg_3035_);
lean_inc(v_snd_3055_);
v___x_3155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3155_, 0, v_snd_3055_);
if (v_isShared_3058_ == 0)
{
v___x_3157_ = v___x_3057_;
goto v_reusejp_3156_;
}
else
{
lean_object* v_reuseFailAlloc_3162_; 
v_reuseFailAlloc_3162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3162_, 0, v_fst_3054_);
lean_ctor_set(v_reuseFailAlloc_3162_, 1, v_snd_3055_);
v___x_3157_ = v_reuseFailAlloc_3162_;
goto v_reusejp_3156_;
}
v_reusejp_3156_:
{
lean_object* v___x_3159_; 
if (v_isShared_3049_ == 0)
{
lean_ctor_set(v___x_3048_, 1, v___x_3157_);
lean_ctor_set(v___x_3048_, 0, v___x_3155_);
v___x_3159_ = v___x_3048_;
goto v_reusejp_3158_;
}
else
{
lean_object* v_reuseFailAlloc_3161_; 
v_reuseFailAlloc_3161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3161_, 0, v___x_3155_);
lean_ctor_set(v_reuseFailAlloc_3161_, 1, v___x_3157_);
v___x_3159_ = v_reuseFailAlloc_3161_;
goto v_reusejp_3158_;
}
v_reusejp_3158_:
{
uint8_t v_tag_3160_; 
v_tag_3160_ = 0;
struct lean_results_1 _res = {v___x_3159_, v_tag_3160_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3163_; 
lean_del_object(v___x_3057_);
lean_dec(v_snd_3055_);
lean_dec(v_fst_3054_);
lean_del_object(v___x_3048_);
lean_dec_ref(v_cfg_3035_);
v_tag_3163_ = 1;
struct lean_results_1 _res = {v___y_3060_, v_tag_3163_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3043_; 
lean_dec_ref(v_cfg_3035_);
v_tag_3043_ = 0;
struct lean_results_1 _res = {v_b_3037_, v_tag_3043_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Rewrites_takeListAux_spec__2___redArg___boxed(lean_object* v_cfg_3167_, lean_object* v_as_x27_3168_, lean_object* v_b_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_, lean_object* v___y_3174_){
_start:
{
lean_object* v_res_3175_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Rewrites_takeListAux_spec__2___redArg(v_cfg_3167_, v_as_x27_3168_, v_b_3169_, v___y_3170_, v___y_3171_, v___y_3172_, v___y_3173_);
v_res_3175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3175_, 0, _res.v0);
}
lean_dec(v___y_3173_);
lean_dec_ref(v___y_3172_);
lean_dec(v___y_3171_);
lean_dec_ref(v___y_3170_);
lean_dec(v_as_x27_3168_);
return v_res_3175_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_takeListAux(lean_object* v_cfg_3176_, lean_object* v_seen_3177_, lean_object* v_acc_3178_, lean_object* v_xs_3179_, lean_object* v_a_3180_, lean_object* v_a_3181_, lean_object* v_a_3182_, lean_object* v_a_3183_){
_start:
{
lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___y_3188_; uint8_t v___y_3189_; 
v___x_3185_ = lean_box(0);
v___x_3186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3186_, 0, v_seen_3177_);
lean_ctor_set(v___x_3186_, 1, v_acc_3178_);
v___x_3187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3187_, 0, v___x_3185_);
lean_ctor_set(v___x_3187_, 1, v___x_3186_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Rewrites_takeListAux_spec__2___redArg(v_cfg_3176_, v_xs_3179_, v___x_3187_, v_a_3180_, v_a_3181_, v_a_3182_, v_a_3183_);
v___y_3188_ = _res.v0;
v___y_3189_ = _res.v1;
}
if (v___y_3189_ == 0)
{
lean_object* v_fst_3190_; 
v_fst_3190_ = lean_ctor_get(v___y_3188_, 0);
if (!lean_is_scalar(v_fst_3190_))
{
lean_object* v_val_3194_; uint8_t v_tag_3195_; 
lean_inc_ref(v_fst_3190_);
lean_dec(v___y_3188_);
v_val_3194_ = lean_ctor_get(v_fst_3190_, 0);
lean_inc(v_val_3194_);
lean_dec_ref_known(v_fst_3190_, 1);
v_tag_3195_ = 0;
struct lean_results_1 _res = {v_val_3194_, v_tag_3195_};
return _res;
}
else
{
lean_object* v_snd_3191_; lean_object* v_snd_3192_; uint8_t v_tag_3193_; 
v_snd_3191_ = lean_ctor_get(v___y_3188_, 1);
lean_inc(v_snd_3191_);
lean_dec(v___y_3188_);
v_snd_3192_ = lean_ctor_get(v_snd_3191_, 1);
lean_inc(v_snd_3192_);
lean_dec(v_snd_3191_);
v_tag_3193_ = 0;
struct lean_results_1 _res = {v_snd_3192_, v_tag_3193_};
return _res;
}
}
else
{
uint8_t v_tag_3196_; 
v_tag_3196_ = 1;
struct lean_results_1 _res = {v___y_3188_, v_tag_3196_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_takeListAux___boxed(lean_object* v_cfg_3197_, lean_object* v_seen_3198_, lean_object* v_acc_3199_, lean_object* v_xs_3200_, lean_object* v_a_3201_, lean_object* v_a_3202_, lean_object* v_a_3203_, lean_object* v_a_3204_, lean_object* v_a_3205_){
_start:
{
lean_object* v_res_3206_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_takeListAux(v_cfg_3197_, v_seen_3198_, v_acc_3199_, v_xs_3200_, v_a_3201_, v_a_3202_, v_a_3203_, v_a_3204_);
v_res_3206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3206_, 0, _res.v0);
}
lean_dec(v_a_3204_);
lean_dec_ref(v_a_3203_);
lean_dec(v_a_3202_);
lean_dec_ref(v_a_3201_);
lean_dec(v_xs_3200_);
return v_res_3206_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0(lean_object* v_00_u03b2_3207_, lean_object* v_m_3208_, lean_object* v_a_3209_){
_start:
{
uint8_t v___x_3210_; 
v___x_3210_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0___redArg(v_m_3208_, v_a_3209_);
return v___x_3210_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0___boxed(lean_object* v_00_u03b2_3211_, lean_object* v_m_3212_, lean_object* v_a_3213_){
_start:
{
uint8_t v_res_3214_; lean_object* v_r_3215_; 
v_res_3214_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0(v_00_u03b2_3211_, v_m_3212_, v_a_3213_);
lean_dec_ref(v_a_3213_);
lean_dec_ref(v_m_3212_);
v_r_3215_ = lean_box(v_res_3214_);
return v_r_3215_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1(lean_object* v_00_u03b2_3216_, lean_object* v_m_3217_, lean_object* v_a_3218_, lean_object* v_b_3219_){
_start:
{
lean_object* v___x_3220_; 
v___x_3220_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1___redArg(v_m_3217_, v_a_3218_, v_b_3219_);
return v___x_3220_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Rewrites_takeListAux_spec__2(lean_object* v_cfg_3221_, lean_object* v_as_3222_, lean_object* v_as_x27_3223_, lean_object* v_b_3224_, lean_object* v_a_3225_, lean_object* v___y_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Meta_Rewrites_takeListAux_spec__2___redArg(v_cfg_3221_, v_as_x27_3223_, v_b_3224_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Rewrites_takeListAux_spec__2___boxed(lean_object* v_cfg_3233_, lean_object* v_as_3234_, lean_object* v_as_x27_3235_, lean_object* v_b_3236_, lean_object* v_a_3237_, lean_object* v___y_3238_, lean_object* v___y_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_){
_start:
{
lean_object* v_res_3243_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Rewrites_takeListAux_spec__2(v_cfg_3233_, v_as_3234_, v_as_x27_3235_, v_b_3236_, v_a_3237_, v___y_3238_, v___y_3239_, v___y_3240_, v___y_3241_);
v_res_3243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3243_, 0, _res.v0);
}
lean_dec(v___y_3241_);
lean_dec_ref(v___y_3240_);
lean_dec(v___y_3239_);
lean_dec_ref(v___y_3238_);
lean_dec(v_as_x27_3235_);
lean_dec(v_as_3234_);
return v_res_3243_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0_spec__0(lean_object* v_00_u03b2_3244_, lean_object* v_a_3245_, lean_object* v_x_3246_){
_start:
{
uint8_t v___x_3247_; 
v___x_3247_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0_spec__0___redArg(v_a_3245_, v_x_3246_);
return v___x_3247_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3248_, lean_object* v_a_3249_, lean_object* v_x_3250_){
_start:
{
uint8_t v_res_3251_; lean_object* v_r_3252_; 
v_res_3251_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Rewrites_takeListAux_spec__0_spec__0(v_00_u03b2_3248_, v_a_3249_, v_x_3250_);
lean_dec(v_x_3250_);
lean_dec_ref(v_a_3249_);
v_r_3252_ = lean_box(v_res_3251_);
return v_r_3252_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2(lean_object* v_00_u03b2_3253_, lean_object* v_data_3254_){
_start:
{
lean_object* v___x_3255_; 
v___x_3255_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2___redArg(v_data_3254_);
return v___x_3255_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__3(lean_object* v_00_u03b2_3256_, lean_object* v_a_3257_, lean_object* v_b_3258_, lean_object* v_x_3259_){
_start:
{
lean_object* v___x_3260_; 
v___x_3260_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__3___redArg(v_a_3257_, v_b_3258_, v_x_3259_);
return v___x_3260_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_3261_, lean_object* v_i_3262_, lean_object* v_source_3263_, lean_object* v_target_3264_){
_start:
{
lean_object* v___x_3265_; 
v___x_3265_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2_spec__3___redArg(v_i_3262_, v_source_3263_, v_target_3264_);
return v___x_3265_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_3266_, lean_object* v_x_3267_, lean_object* v_x_3268_){
_start:
{
lean_object* v___x_3269_; 
v___x_3269_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Rewrites_takeListAux_spec__1_spec__2_spec__3_spec__5___redArg(v_x_3267_, v_x_3268_);
return v___x_3269_;
}
}
static lean_object* _init_l_Lean_Meta_Rewrites_findRewrites___closed__0(void){
_start:
{
lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; 
v___x_3270_ = lean_box(0);
v___x_3271_ = lean_unsigned_to_nat(16u);
v___x_3272_ = lean_mk_array(v___x_3271_, v___x_3270_);
return v___x_3272_;
}
}
static lean_object* _init_l_Lean_Meta_Rewrites_findRewrites___closed__1(void){
_start:
{
lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; 
v___x_3273_ = lean_obj_once(&l_Lean_Meta_Rewrites_findRewrites___closed__0, &l_Lean_Meta_Rewrites_findRewrites___closed__0_once, _init_l_Lean_Meta_Rewrites_findRewrites___closed__0);
v___x_3274_ = lean_unsigned_to_nat(0u);
v___x_3275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3275_, 0, v___x_3274_);
lean_ctor_set(v___x_3275_, 1, v___x_3273_);
return v___x_3275_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Rewrites_findRewrites(lean_object* v_hyps_3276_, lean_object* v_moduleRef_3277_, lean_object* v_goal_3278_, lean_object* v_target_3279_, lean_object* v_forbidden_3280_, uint8_t v_side_3281_, uint8_t v_stopAtRfl_3282_, lean_object* v_max_3283_, lean_object* v_leavePercentHeartbeats_3284_, lean_object* v_a_3285_, lean_object* v_a_3286_, lean_object* v_a_3287_, lean_object* v_a_3288_){
_start:
{
lean_object* v___x_3290_; lean_object* v_mctx_3291_; lean_object* v___y_3292_; uint8_t v___y_3293_; 
v___x_3290_ = lean_st_ref_get(v_a_3286_);
v_mctx_3291_ = lean_ctor_get(v___x_3290_, 0);
lean_inc_ref(v_mctx_3291_);
lean_dec(v___x_3290_);
lean_inc_ref(v_target_3279_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_rewriteCandidates(v_hyps_3276_, v_moduleRef_3277_, v_target_3279_, v_forbidden_3280_, v_a_3285_, v_a_3286_, v_a_3287_, v_a_3288_);
v___y_3292_ = _res.v0;
v___y_3293_ = _res.v1;
}
if (v___y_3293_ == 0)
{
lean_object* v_minHeartbeats_3295_; lean_object* v___y_3296_; lean_object* v___y_3297_; lean_object* v___y_3298_; lean_object* v___y_3299_; lean_object* v___y_3309_; uint8_t v___y_3310_; 
{
struct lean_results_1 _res = l_Lean_getMaxHeartbeats___redArg(v_a_3287_);
v___y_3309_ = _res.v0;
v___y_3310_ = _res.v1;
}
if (v___y_3310_ == 0)
{
lean_object* v___x_3311_; uint8_t v___x_3312_; 
v___x_3311_ = lean_unsigned_to_nat(0u);
v___x_3312_ = lean_nat_dec_eq(v___y_3309_, v___x_3311_);
lean_dec(v___y_3309_);
if (v___x_3312_ == 0)
{
lean_object* v___y_3313_; uint8_t v___y_3314_; 
{
struct lean_results_1 _res = l_Lean_getRemainingHeartbeats___redArg(v_a_3287_);
v___y_3313_ = _res.v0;
v___y_3314_ = _res.v1;
}
if (v___y_3314_ == 0)
{
lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; 
v___x_3315_ = lean_nat_mul(v_leavePercentHeartbeats_3284_, v___y_3313_);
lean_dec(v___y_3313_);
v___x_3316_ = lean_unsigned_to_nat(100u);
v___x_3317_ = lean_nat_div(v___x_3315_, v___x_3316_);
lean_dec(v___x_3315_);
v_minHeartbeats_3295_ = v___x_3317_;
v___y_3296_ = v_a_3285_;
v___y_3297_ = v_a_3286_;
v___y_3298_ = v_a_3287_;
v___y_3299_ = v_a_3288_;
goto v___jp_3294_;
}
else
{
uint8_t v_tag_3318_; 
lean_dec(v___y_3292_);
lean_dec_ref(v_mctx_3291_);
lean_dec(v_max_3283_);
lean_dec_ref(v_target_3279_);
lean_dec(v_goal_3278_);
v_tag_3318_ = 1;
struct lean_results_1 _res = {v___y_3313_, v_tag_3318_};
return _res;
}
}
else
{
v_minHeartbeats_3295_ = v___x_3311_;
v___y_3296_ = v_a_3285_;
v___y_3297_ = v_a_3286_;
v___y_3298_ = v_a_3287_;
v___y_3299_ = v_a_3288_;
goto v___jp_3294_;
}
}
else
{
uint8_t v_tag_3319_; 
lean_dec(v___y_3292_);
lean_dec_ref(v_mctx_3291_);
lean_dec(v_max_3283_);
lean_dec_ref(v_target_3279_);
lean_dec(v_goal_3278_);
v_tag_3319_ = 1;
struct lean_results_1 _res = {v___y_3309_, v_tag_3319_};
return _res;
}
v___jp_3294_:
{
lean_object* v___x_3300_; lean_object* v___x_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; lean_object* v___y_3304_; uint8_t v___y_3305_; 
lean_inc(v_max_3283_);
v___x_3300_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_3300_, 0, v_max_3283_);
lean_ctor_set(v___x_3300_, 1, v_minHeartbeats_3295_);
lean_ctor_set(v___x_3300_, 2, v_goal_3278_);
lean_ctor_set(v___x_3300_, 3, v_target_3279_);
lean_ctor_set(v___x_3300_, 4, v_mctx_3291_);
lean_ctor_set_uint8(v___x_3300_, sizeof(void*)*5, v_stopAtRfl_3282_);
lean_ctor_set_uint8(v___x_3300_, sizeof(void*)*5 + 1, v_side_3281_);
v___x_3301_ = lean_obj_once(&l_Lean_Meta_Rewrites_findRewrites___closed__1, &l_Lean_Meta_Rewrites_findRewrites___closed__1_once, _init_l_Lean_Meta_Rewrites_findRewrites___closed__1);
v___x_3302_ = lean_mk_empty_array_with_capacity(v_max_3283_);
lean_dec(v_max_3283_);
v___x_3303_ = lean_array_to_list(v___y_3292_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_takeListAux(v___x_3300_, v___x_3301_, v___x_3302_, v___x_3303_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_);
v___y_3304_ = _res.v0;
v___y_3305_ = _res.v1;
}
lean_dec(v___x_3303_);
if (v___y_3305_ == 0)
{
lean_object* v___x_3306_; uint8_t v_tag_3307_; 
v___x_3306_ = lean_array_to_list(v___y_3304_);
v_tag_3307_ = 0;
struct lean_results_1 _res = {v___x_3306_, v_tag_3307_};
return _res;
}
else
{
uint8_t v_tag_3308_; 
v_tag_3308_ = 1;
struct lean_results_1 _res = {v___y_3304_, v_tag_3308_};
return _res;
}
}
}
else
{
uint8_t v_tag_3320_; 
lean_dec_ref(v_mctx_3291_);
lean_dec(v_max_3283_);
lean_dec_ref(v_target_3279_);
lean_dec(v_goal_3278_);
v_tag_3320_ = 1;
struct lean_results_1 _res = {v___y_3292_, v_tag_3320_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Rewrites_findRewrites___boxed(lean_object* v_hyps_3321_, lean_object* v_moduleRef_3322_, lean_object* v_goal_3323_, lean_object* v_target_3324_, lean_object* v_forbidden_3325_, lean_object* v_side_3326_, lean_object* v_stopAtRfl_3327_, lean_object* v_max_3328_, lean_object* v_leavePercentHeartbeats_3329_, lean_object* v_a_3330_, lean_object* v_a_3331_, lean_object* v_a_3332_, lean_object* v_a_3333_, lean_object* v_a_3334_){
_start:
{
uint8_t v_side_boxed_3335_; uint8_t v_stopAtRfl_boxed_3336_; lean_object* v_res_3337_; 
v_side_boxed_3335_ = lean_unbox(v_side_3326_);
v_stopAtRfl_boxed_3336_ = lean_unbox(v_stopAtRfl_3327_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_findRewrites(v_hyps_3321_, v_moduleRef_3322_, v_goal_3323_, v_target_3324_, v_forbidden_3325_, v_side_boxed_3335_, v_stopAtRfl_boxed_3336_, v_max_3328_, v_leavePercentHeartbeats_3329_, v_a_3330_, v_a_3331_, v_a_3332_, v_a_3333_);
v_res_3337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3337_, 0, _res.v0);
}
lean_dec(v_a_3333_);
lean_dec_ref(v_a_3332_);
lean_dec(v_a_3331_);
lean_dec_ref(v_a_3330_);
lean_dec(v_leavePercentHeartbeats_3329_);
lean_dec(v_forbidden_3325_);
return v_res_3337_;
}
}
lean_object* runtime_initialize_Lean_Meta_LazyDiscrTree(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Rewrite(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_SolveByElim(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_Heartbeats(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Rewrites(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_LazyDiscrTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_SolveByElim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_Heartbeats(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_2316440083____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_414759425____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Rewrites_forwardWeight = _init_l_Lean_Meta_Rewrites_forwardWeight();
lean_mark_persistent(l_Lean_Meta_Rewrites_forwardWeight);
l_Lean_Meta_Rewrites_backwardWeight = _init_l_Lean_Meta_Rewrites_backwardWeight();
lean_mark_persistent(l_Lean_Meta_Rewrites_backwardWeight);
res = l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_initFn_00___x40_Lean_Meta_Tactic_Rewrites_1824551397____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_ext = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_ext);
lean_dec_ref(res);
l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_constantsPerImportTask = _init_l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_constantsPerImportTask();
lean_mark_persistent(l___private_Lean_Meta_Tactic_Rewrites_0__Lean_Meta_Rewrites_constantsPerImportTask);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Rewrites(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_LazyDiscrTree(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Rewrite(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_SolveByElim(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin);
lean_object* initialize_Lean_Util_Heartbeats(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Rewrites(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_LazyDiscrTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_SolveByElim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_Heartbeats(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Rewrites(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Rewrites(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Rewrites(builtin);
}
#ifdef __cplusplus
}
#endif
