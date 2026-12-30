// Lean compiler output
// Module: Lean.Elab.PreDefinition.WF.PackMutual
// Imports: public import Lean.Meta.ArgsPacker public import Lean.Elab.PreDefinition.WF.Eqns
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
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_FixedParamPerm_pickVarying___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_ArgsPacker_pack(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* lean_usize_to_nat(size_t);
struct lean_results_1 l_Lean_Elab_FixedParamPerm_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_FixedParamPerm_instantiateLambda(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_ArgsPacker_uncurryType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_addAsAxiom___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_ArgsPacker_uncurryWithType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_ArgsPacker_curryProj(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_instInhabitedPreDefinition_default;
lean_object* l_Lean_Meta_ArgsPacker_numFuncs(lean_object*);
uint8_t l_Lean_Elab_FixedParamPerms_fixedArePrefix(lean_object*);
uint8_t l_Lean_Meta_ArgsPacker_onlyOneUnary(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_unlockAsync(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_WF_withAppN___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Failed to eta-expand partial application"};
static const lean_object* l_Lean_Elab_WF_withAppN___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_WF_withAppN___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_WF_withAppN___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_withAppN___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_withAppN___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_withAppN___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_WF_withAppN___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_WF_withAppN___closed__0 = (const lean_object*)&l_Lean_Elab_WF_withAppN___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_withAppN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_withAppN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_Elab_WF_packCalls_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Elab_WF_packCalls_spec__1___closed__0 = (const lean_object*)&l_panic___at___00Lean_Elab_WF_packCalls_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_WF_packCalls_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_WF_packCalls_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_WF_packCalls___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_WF_packCalls___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_WF_packCalls___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_packCalls___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_packCalls___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_packCalls___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_packCalls___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_packCalls_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_packCalls_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_WF_packCalls___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Lean.Elab.PreDefinition.WF.PackMutual"};
static const lean_object* l_Lean_Elab_WF_packCalls___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_WF_packCalls___lam__2___closed__0_value;
static const lean_string_object l_Lean_Elab_WF_packCalls___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.Elab.WF.packCalls"};
static const lean_object* l_Lean_Elab_WF_packCalls___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_WF_packCalls___lam__2___closed__1_value;
static const lean_string_object l_Lean_Elab_WF_packCalls___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "assertion violation: fidx < fixedParamPerms.perms.size\n      "};
static const lean_object* l_Lean_Elab_WF_packCalls___lam__2___closed__2 = (const lean_object*)&l_Lean_Elab_WF_packCalls___lam__2___closed__2_value;
static lean_once_cell_t l_Lean_Elab_WF_packCalls___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_packCalls___lam__2___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_packCalls___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_packCalls___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__19___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__19___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20_spec__21_spec__22___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20_spec__21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__7(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__8(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__11___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__11___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__11(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__1(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__0;
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__1;
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_WF_packCalls___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_WF_packCalls___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_WF_packCalls___closed__0 = (const lean_object*)&l_Lean_Elab_WF_packCalls___closed__0_value;
static lean_once_cell_t l_Lean_Elab_WF_packCalls___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_packCalls___closed__1;
static const lean_string_object l_Lean_Elab_WF_packCalls___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Not a forall: "};
static const lean_object* l_Lean_Elab_WF_packCalls___closed__2 = (const lean_object*)&l_Lean_Elab_WF_packCalls___closed__2_value;
static lean_once_cell_t l_Lean_Elab_WF_packCalls___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_packCalls___closed__3;
static const lean_string_object l_Lean_Elab_WF_packCalls___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l_Lean_Elab_WF_packCalls___closed__4 = (const lean_object*)&l_Lean_Elab_WF_packCalls___closed__4_value;
static lean_once_cell_t l_Lean_Elab_WF_packCalls___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_packCalls___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_packCalls(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_packCalls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__19(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__19___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20_spec__21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20_spec__21_spec__22(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_WF_mutualName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "_unary"};
static const lean_object* l_Lean_Elab_WF_mutualName___closed__0 = (const lean_object*)&l_Lean_Elab_WF_mutualName___closed__0_value;
static const lean_ctor_object l_Lean_Elab_WF_mutualName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_WF_mutualName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(110, 103, 179, 87, 16, 42, 175, 175)}};
static const lean_object* l_Lean_Elab_WF_mutualName___closed__1 = (const lean_object*)&l_Lean_Elab_WF_mutualName___closed__1_value;
static const lean_string_object l_Lean_Elab_WF_mutualName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_mutual"};
static const lean_object* l_Lean_Elab_WF_mutualName___closed__2 = (const lean_object*)&l_Lean_Elab_WF_mutualName___closed__2_value;
static const lean_ctor_object l_Lean_Elab_WF_mutualName___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_WF_mutualName___closed__2_value),LEAN_SCALAR_PTR_LITERAL(60, 96, 167, 116, 153, 200, 47, 59)}};
static const lean_object* l_Lean_Elab_WF_mutualName___closed__3 = (const lean_object*)&l_Lean_Elab_WF_mutualName___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mutualName(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mutualName___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_WF_packMutual_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_packMutual___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_packMutual___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_packMutual(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_packMutual___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_varyingVarNames_spec__0___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_varyingVarNames_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_varyingVarNames_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_varyingVarNames_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_WF_varyingVarNames_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_WF_varyingVarNames_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_varyingVarNames___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_varyingVarNames___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_varyingVarNames_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_varyingVarNames_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_WF_varyingVarNames___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Elab.WF.varyingVarNames"};
static const lean_object* l_Lean_Elab_WF_varyingVarNames___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_WF_varyingVarNames___lam__1___closed__0_value;
static const lean_string_object l_Lean_Elab_WF_varyingVarNames___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "assertion violation: xs.size = arity\n    "};
static const lean_object* l_Lean_Elab_WF_varyingVarNames___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_WF_varyingVarNames___lam__1___closed__1_value;
static lean_once_cell_t l_Lean_Elab_WF_varyingVarNames___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_varyingVarNames___lam__1___closed__2;
static const lean_string_object l_Lean_Elab_WF_varyingVarNames___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 73, .m_capacity = 73, .m_length = 72, .m_data = "assertion violation: fixedParamPerms.perms[preDefIdx]!.size = arity\n    "};
static const lean_object* l_Lean_Elab_WF_varyingVarNames___lam__1___closed__3 = (const lean_object*)&l_Lean_Elab_WF_varyingVarNames___lam__1___closed__3_value;
static lean_once_cell_t l_Lean_Elab_WF_varyingVarNames___lam__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_WF_varyingVarNames___lam__1___closed__4;
static const lean_array_object l_Lean_Elab_WF_varyingVarNames___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_WF_varyingVarNames___lam__1___closed__5 = (const lean_object*)&l_Lean_Elab_WF_varyingVarNames___lam__1___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_varyingVarNames___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_varyingVarNames___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_WF_varyingVarNames___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_WF_varyingVarNames___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_WF_varyingVarNames___closed__0 = (const lean_object*)&l_Lean_Elab_WF_varyingVarNames___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_varyingVarNames(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_varyingVarNames___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_varyingVarNames_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_varyingVarNames_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__1___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__1___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__1___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Elab.WF.preDefsFromUnaryNonRec"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "assertion violation: arity = params.size\n        "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "wf"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__3_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(127, 238, 145, 63, 173, 125, 183, 95)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__3_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(235, 76, 232, 241, 91, 21, 77, 227)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__5_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__6;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__7_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__8;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_preDefsFromUnaryNonRec___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_preDefsFromUnaryNonRec___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__5___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__5___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__0;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__1;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__2;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__3;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__4;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__5;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__6;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_preDefsFromUnaryNonRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_preDefsFromUnaryNonRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__5(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___redArg___lam__0(lean_object* v_k_1_, lean_object* v_b_2_, lean_object* v_c_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_){
_start:
{
lean_object* v___x_9_; 
lean_inc(v___y_7_);
lean_inc_ref(v___y_6_);
lean_inc(v___y_5_);
lean_inc_ref(v___y_4_);
v___x_9_ = lean_apply_7(v_k_1_, v_b_2_, v_c_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_9_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_9_);
lean_dec_ref(v___x_9_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___redArg___lam__0___boxed(lean_object* v_k_10_, lean_object* v_b_11_, lean_object* v_c_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_){
_start:
{
lean_object* v_res_18_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___redArg___lam__0(v_k_10_, v_b_11_, v_c_12_, v___y_13_, v___y_14_, v___y_15_, v___y_16_);
v_res_18_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_18_, 0, _res.v0);
}
lean_dec(v___y_16_);
lean_dec_ref(v___y_15_);
lean_dec(v___y_14_);
lean_dec_ref(v___y_13_);
return v_res_18_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___redArg(lean_object* v_type_19_, lean_object* v_maxFVars_x3f_20_, lean_object* v_k_21_, uint8_t v_cleanupAnnotations_22_, uint8_t v_whnfType_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_){
_start:
{
lean_object* v___f_29_; lean_object* v___y_30_; uint8_t v___y_31_; 
v___f_29_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_29_, 0, v_k_21_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_19_, v_maxFVars_x3f_20_, v___f_29_, v_cleanupAnnotations_22_, v_whnfType_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_);
v___y_30_ = _res.v0;
v___y_31_ = _res.v1;
}
if (v___y_31_ == 0)
{
uint8_t v_tag_32_; 
v_tag_32_ = 0;
struct lean_results_1 _res = {v___y_30_, v_tag_32_};
return _res;
}
else
{
uint8_t v_tag_33_; 
v_tag_33_ = 1;
struct lean_results_1 _res = {v___y_30_, v_tag_33_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___redArg___boxed(lean_object* v_type_34_, lean_object* v_maxFVars_x3f_35_, lean_object* v_k_36_, lean_object* v_cleanupAnnotations_37_, lean_object* v_whnfType_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_44_; uint8_t v_whnfType_boxed_45_; lean_object* v_res_46_; 
v_cleanupAnnotations_boxed_44_ = lean_unbox(v_cleanupAnnotations_37_);
v_whnfType_boxed_45_ = lean_unbox(v_whnfType_38_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___redArg(v_type_34_, v_maxFVars_x3f_35_, v_k_36_, v_cleanupAnnotations_boxed_44_, v_whnfType_boxed_45_, v___y_39_, v___y_40_, v___y_41_, v___y_42_);
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
lean_dec(v___y_42_);
lean_dec_ref(v___y_41_);
lean_dec(v___y_40_);
lean_dec_ref(v___y_39_);
return v_res_46_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1(lean_object* v_00_u03b1_47_, lean_object* v_type_48_, lean_object* v_maxFVars_x3f_49_, lean_object* v_k_50_, uint8_t v_cleanupAnnotations_51_, uint8_t v_whnfType_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___redArg(v_type_48_, v_maxFVars_x3f_49_, v_k_50_, v_cleanupAnnotations_51_, v_whnfType_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___boxed(lean_object* v_00_u03b1_60_, lean_object* v_type_61_, lean_object* v_maxFVars_x3f_62_, lean_object* v_k_63_, lean_object* v_cleanupAnnotations_64_, lean_object* v_whnfType_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_71_; uint8_t v_whnfType_boxed_72_; lean_object* v_res_73_; 
v_cleanupAnnotations_boxed_71_ = lean_unbox(v_cleanupAnnotations_64_);
v_whnfType_boxed_72_ = lean_unbox(v_whnfType_65_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1(v_00_u03b1_60_, v_type_61_, v_maxFVars_x3f_62_, v_k_63_, v_cleanupAnnotations_boxed_71_, v_whnfType_boxed_72_, v___y_66_, v___y_67_, v___y_68_, v___y_69_);
v_res_73_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_73_, 0, _res.v0);
}
lean_dec(v___y_69_);
lean_dec_ref(v___y_68_);
lean_dec(v___y_67_);
lean_dec_ref(v___y_66_);
return v_res_73_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0_spec__0(lean_object* v_msgData_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_){
_start:
{
lean_object* v___x_80_; lean_object* v_env_81_; uint8_t v___x_82_; lean_object* v_env_83_; lean_object* v___x_84_; lean_object* v_toCold_85_; lean_object* v_mctx_86_; lean_object* v_lctx_87_; lean_object* v_options_88_; lean_object* v___x_89_; lean_object* v___x_90_; uint8_t v_tag_91_; 
v___x_80_ = lean_st_ref_get(v___y_78_);
v_env_81_ = lean_ctor_get(v___x_80_, 0);
lean_inc_ref(v_env_81_);
lean_dec(v___x_80_);
v___x_82_ = 0;
v_env_83_ = l_Lean_Environment_setRecordingDeps(v_env_81_, v___x_82_);
v___x_84_ = lean_st_ref_get(v___y_76_);
v_toCold_85_ = lean_ctor_get(v___y_77_, 0);
v_mctx_86_ = lean_ctor_get(v___x_84_, 0);
lean_inc_ref(v_mctx_86_);
lean_dec(v___x_84_);
v_lctx_87_ = lean_ctor_get(v___y_75_, 2);
v_options_88_ = lean_ctor_get(v_toCold_85_, 2);
lean_inc_ref(v_options_88_);
lean_inc_ref(v_lctx_87_);
v___x_89_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_89_, 0, v_env_83_);
lean_ctor_set(v___x_89_, 1, v_mctx_86_);
lean_ctor_set(v___x_89_, 2, v_lctx_87_);
lean_ctor_set(v___x_89_, 3, v_options_88_);
v___x_90_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_90_, 0, v___x_89_);
lean_ctor_set(v___x_90_, 1, v_msgData_74_);
v_tag_91_ = 0;
struct lean_results_1 _res = {v___x_90_, v_tag_91_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0_spec__0___boxed(lean_object* v_msgData_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_){
_start:
{
lean_object* v_res_98_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0_spec__0(v_msgData_92_, v___y_93_, v___y_94_, v___y_95_, v___y_96_);
v_res_98_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_98_, 0, _res.v0);
}
lean_dec(v___y_96_);
lean_dec_ref(v___y_95_);
lean_dec(v___y_94_);
lean_dec_ref(v___y_93_);
return v_res_98_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0___redArg(lean_object* v_msg_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_){
_start:
{
lean_object* v_ref_105_; lean_object* v___y_106_; uint8_t v___y_107_; lean_object* v___x_108_; uint8_t v_tag_109_; 
v_ref_105_ = lean_ctor_get(v___y_102_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0_spec__0(v_msg_99_, v___y_100_, v___y_101_, v___y_102_, v___y_103_);
v___y_106_ = _res.v0;
v___y_107_ = _res.v1;
}
lean_inc(v_ref_105_);
v___x_108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_108_, 0, v_ref_105_);
lean_ctor_set(v___x_108_, 1, v___y_106_);
v_tag_109_ = 1;
struct lean_results_1 _res = {v___x_108_, v_tag_109_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0___redArg___boxed(lean_object* v_msg_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_){
_start:
{
lean_object* v_res_116_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0___redArg(v_msg_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_);
v_res_116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_116_, 0, _res.v0);
}
lean_dec(v___y_114_);
lean_dec_ref(v___y_113_);
lean_dec(v___y_112_);
lean_dec_ref(v___y_111_);
return v_res_116_;
}
}
static lean_object* _init_l_Lean_Elab_WF_withAppN___lam__0___closed__1(void){
_start:
{
lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_118_ = ((lean_object*)(l_Lean_Elab_WF_withAppN___lam__0___closed__0));
v___x_119_ = l_Lean_stringToMessageData(v___x_118_);
return v___x_119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_withAppN___lam__0(lean_object* v___y_120_, lean_object* v_k_121_, uint8_t v___x_122_, lean_object* v_missing_123_, lean_object* v_xs_124_, lean_object* v_x_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_){
_start:
{
lean_object* v___x_139_; uint8_t v___x_140_; 
v___x_139_ = lean_array_get_size(v_xs_124_);
v___x_140_ = lean_nat_dec_lt(v___x_139_, v_missing_123_);
if (v___x_140_ == 0)
{
goto v___jp_131_;
}
else
{
lean_object* v___x_141_; lean_object* v___y_142_; uint8_t v___y_143_; uint8_t v_tag_144_; 
lean_dec_ref(v_k_121_);
lean_dec_ref(v___y_120_);
v___x_141_ = lean_obj_once(&l_Lean_Elab_WF_withAppN___lam__0___closed__1, &l_Lean_Elab_WF_withAppN___lam__0___closed__1_once, _init_l_Lean_Elab_WF_withAppN___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0___redArg(v___x_141_, v___y_126_, v___y_127_, v___y_128_, v___y_129_);
v___y_142_ = _res.v0;
v___y_143_ = _res.v1;
}
v_tag_144_ = 1;
struct lean_results_1 _res = {v___y_142_, v_tag_144_};
return _res;
}
v___jp_131_:
{
lean_object* v___x_132_; lean_object* v___x_133_; 
v___x_132_ = l_Array_append___redArg(v___y_120_, v_xs_124_);
lean_inc(v___y_129_);
lean_inc_ref(v___y_128_);
lean_inc(v___y_127_);
lean_inc_ref(v___y_126_);
v___x_133_ = lean_apply_6(v_k_121_, v___x_132_, v___y_126_, v___y_127_, v___y_128_, v___y_129_, lean_box(0));
if (lean_ptr_tag(v___x_133_) == 0)
{
lean_object* v_a_134_; uint8_t v___x_135_; uint8_t v___x_136_; 
v_a_134_ = lean_ctor_get(v___x_133_, 0);
lean_inc(v_a_134_);
lean_dec_ref_known(v___x_133_, 1);
v___x_135_ = 1;
v___x_136_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_xs_124_, v_a_134_, v___x_122_, v___x_135_, v___x_122_, v___x_135_, v___x_136_, v___y_126_, v___y_127_, v___y_128_, v___y_129_);
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_133_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_133_);
lean_dec_ref(v___x_133_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_withAppN___lam__0___boxed(lean_object* v___y_145_, lean_object* v_k_146_, lean_object* v___x_147_, lean_object* v_missing_148_, lean_object* v_xs_149_, lean_object* v_x_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_){
_start:
{
uint8_t v___x_1743__boxed_156_; lean_object* v_res_157_; 
v___x_1743__boxed_156_ = lean_unbox(v___x_147_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_withAppN___lam__0(v___y_145_, v_k_146_, v___x_1743__boxed_156_, v_missing_148_, v_xs_149_, v_x_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_);
v_res_157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_157_, 0, _res.v0);
}
lean_dec(v___y_154_);
lean_dec_ref(v___y_153_);
lean_dec(v___y_152_);
lean_dec_ref(v___y_151_);
lean_dec_ref(v_x_150_);
lean_dec_ref(v_xs_149_);
lean_dec(v_missing_148_);
return v_res_157_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_withAppN(lean_object* v_n_160_, lean_object* v_e_161_, lean_object* v_k_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_){
_start:
{
lean_object* v___y_169_; lean_object* v___y_170_; lean_object* v_lower_171_; lean_object* v_upper_172_; lean_object* v___y_178_; uint8_t v___x_201_; 
v___x_201_ = l_Lean_Expr_isApp(v_e_161_);
if (v___x_201_ == 0)
{
lean_object* v___x_202_; 
v___x_202_ = ((lean_object*)(l_Lean_Elab_WF_withAppN___closed__0));
v___y_178_ = v___x_202_;
goto v___jp_177_;
}
else
{
lean_object* v___x_203_; lean_object* v___x_204_; 
v___x_203_ = l_Lean_Expr_getAppNumArgs(v_e_161_);
v___x_204_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_203_, v_e_161_);
lean_dec(v___x_203_);
v___y_178_ = v___x_204_;
goto v___jp_177_;
}
v___jp_168_:
{
lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; uint8_t v_tag_176_; 
v___x_173_ = l_Array_toSubarray___redArg(v___y_169_, v_lower_171_, v_upper_172_);
v___x_174_ = l_Subarray_copy___redArg(v___x_173_);
v___x_175_ = l_Lean_mkAppN(v___y_170_, v___x_174_);
lean_dec_ref(v___x_174_);
v_tag_176_ = 0;
struct lean_results_1 _res = {v___x_175_, v_tag_176_};
return _res;
}
v___jp_177_:
{
lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_179_ = lean_array_get_size(v___y_178_);
v___x_180_ = lean_nat_dec_le(v_n_160_, v___x_179_);
if (v___x_180_ == 0)
{
lean_object* v_missing_181_; lean_object* v___x_182_; lean_object* v___f_183_; lean_object* v___x_184_; 
v_missing_181_ = lean_nat_sub(v_n_160_, v___x_179_);
lean_dec(v_n_160_);
v___x_182_ = lean_box(v___x_180_);
lean_inc(v_missing_181_);
v___f_183_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_withAppN___lam__0___boxed), 11, 4);
lean_closure_set(v___f_183_, 0, v___y_178_);
lean_closure_set(v___f_183_, 1, v_k_162_);
lean_closure_set(v___f_183_, 2, v___x_182_);
lean_closure_set(v___f_183_, 3, v_missing_181_);
v___x_184_ = lean_infer_type(v_e_161_, v_a_163_, v_a_164_, v_a_165_, v_a_166_);
if (lean_ptr_tag(v___x_184_) == 0)
{
lean_object* v_a_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_194_; 
v_a_185_ = lean_ctor_get(v___x_184_, 0);
v_isSharedCheck_194_ = !lean_is_exclusive(v___x_184_);
if (v_isSharedCheck_194_ == 0)
{
v___x_187_ = v___x_184_;
v_isShared_188_ = v_isSharedCheck_194_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_a_185_);
lean_dec(v___x_184_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_194_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_190_; 
if (v_isShared_188_ == 0)
{
lean_ctor_set_tag(v___x_187_, 1);
lean_ctor_set(v___x_187_, 0, v_missing_181_);
v___x_190_ = v___x_187_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v_missing_181_);
v___x_190_ = v_reuseFailAlloc_193_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___redArg(v_a_185_, v___x_190_, v___f_183_, v___x_180_, v___x_180_, v_a_163_, v_a_164_, v_a_165_, v_a_166_);
}
}
}
else
{
lean_dec_ref(v___f_183_);
lean_dec(v_missing_181_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_184_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_184_);
lean_dec_ref(v___x_184_);
return _res;
}
}
else
{
lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; 
lean_dec_ref(v_e_161_);
v___x_195_ = lean_unsigned_to_nat(0u);
lean_inc(v_n_160_);
lean_inc_ref(v___y_178_);
v___x_196_ = l_Array_toSubarray___redArg(v___y_178_, v___x_195_, v_n_160_);
v___x_197_ = l_Subarray_copy___redArg(v___x_196_);
lean_inc(v_a_166_);
lean_inc_ref(v_a_165_);
lean_inc(v_a_164_);
lean_inc_ref(v_a_163_);
v___x_198_ = lean_apply_6(v_k_162_, v___x_197_, v_a_163_, v_a_164_, v_a_165_, v_a_166_, lean_box(0));
if (lean_ptr_tag(v___x_198_) == 0)
{
lean_object* v_a_199_; uint8_t v___x_200_; 
v_a_199_ = lean_ctor_get(v___x_198_, 0);
lean_inc(v_a_199_);
lean_dec_ref_known(v___x_198_, 1);
v___x_200_ = lean_nat_dec_le(v_n_160_, v___x_195_);
if (v___x_200_ == 0)
{
v___y_169_ = v___y_178_;
v___y_170_ = v_a_199_;
v_lower_171_ = v_n_160_;
v_upper_172_ = v___x_179_;
goto v___jp_168_;
}
else
{
lean_dec(v_n_160_);
v___y_169_ = v___y_178_;
v___y_170_ = v_a_199_;
v_lower_171_ = v___x_195_;
v_upper_172_ = v___x_179_;
goto v___jp_168_;
}
}
else
{
lean_dec_ref(v___y_178_);
lean_dec(v_n_160_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_198_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_198_);
lean_dec_ref(v___x_198_);
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_withAppN___boxed(lean_object* v_n_205_, lean_object* v_e_206_, lean_object* v_k_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_){
_start:
{
lean_object* v_res_213_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_withAppN(v_n_205_, v_e_206_, v_k_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_);
v_res_213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_213_, 0, _res.v0);
}
lean_dec(v_a_211_);
lean_dec_ref(v_a_210_);
lean_dec(v_a_209_);
lean_dec_ref(v_a_208_);
return v_res_213_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0(lean_object* v_00_u03b1_214_, lean_object* v_msg_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0___redArg(v_msg_215_, v___y_216_, v___y_217_, v___y_218_, v___y_219_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0___boxed(lean_object* v_00_u03b1_223_, lean_object* v_msg_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_){
_start:
{
lean_object* v_res_230_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0(v_00_u03b1_223_, v_msg_224_, v___y_225_, v___y_226_, v___y_227_, v___y_228_);
v_res_230_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_230_, 0, _res.v0);
}
lean_dec(v___y_228_);
lean_dec_ref(v___y_227_);
lean_dec(v___y_226_);
lean_dec_ref(v___y_225_);
return v_res_230_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_WF_packCalls_spec__1(lean_object* v_msg_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_){
_start:
{
lean_object* v___f_238_; lean_object* v___x_870__overap_239_; lean_object* v___x_240_; 
v___f_238_ = ((lean_object*)(l_panic___at___00Lean_Elab_WF_packCalls_spec__1___closed__0));
v___x_870__overap_239_ = lean_panic_fn_borrowed(v___f_238_, v_msg_232_);
lean_inc(v___y_236_);
lean_inc_ref(v___y_235_);
lean_inc(v___y_234_);
lean_inc_ref(v___y_233_);
v___x_240_ = lean_apply_5(v___x_870__overap_239_, v___y_233_, v___y_234_, v___y_235_, v___y_236_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_240_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_240_);
lean_dec_ref(v___x_240_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_WF_packCalls_spec__1___boxed(lean_object* v_msg_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_){
_start:
{
lean_object* v_res_247_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_WF_packCalls_spec__1(v_msg_241_, v___y_242_, v___y_243_, v___y_244_, v___y_245_);
v_res_247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_247_, 0, _res.v0);
}
lean_dec(v___y_245_);
lean_dec_ref(v___y_244_);
lean_dec(v___y_243_);
lean_dec_ref(v___y_242_);
return v_res_247_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_packCalls___lam__0(lean_object* v_x_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_){
_start:
{
lean_object* v___x_256_; uint8_t v_tag_257_; 
v___x_256_ = ((lean_object*)(l_Lean_Elab_WF_packCalls___lam__0___closed__0));
v_tag_257_ = 0;
struct lean_results_1 _res = {v___x_256_, v_tag_257_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_packCalls___lam__0___boxed(lean_object* v_x_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_){
_start:
{
lean_object* v_res_264_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_packCalls___lam__0(v_x_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_);
v_res_264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_264_, 0, _res.v0);
}
lean_dec(v___y_262_);
lean_dec_ref(v___y_261_);
lean_dec(v___y_260_);
lean_dec_ref(v___y_259_);
lean_dec_ref(v_x_258_);
return v_res_264_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_packCalls___lam__1(lean_object* v___x_265_, lean_object* v_argsPacker_266_, lean_object* v___x_267_, lean_object* v_val_268_, lean_object* v_newF_269_, lean_object* v_args_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_){
_start:
{
lean_object* v___x_276_; lean_object* v___y_277_; uint8_t v___y_278_; 
v___x_276_ = l_Lean_Elab_FixedParamPerm_pickVarying___redArg(v___x_265_, v_args_270_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_pack(v_argsPacker_266_, v___x_267_, v_val_268_, v___x_276_, v___y_271_, v___y_272_, v___y_273_, v___y_274_);
v___y_277_ = _res.v0;
v___y_278_ = _res.v1;
}
lean_dec_ref(v___x_276_);
if (v___y_278_ == 0)
{
lean_object* v___x_279_; uint8_t v_tag_280_; 
v___x_279_ = l_Lean_Expr_app___override(v_newF_269_, v___y_277_);
v_tag_280_ = 0;
struct lean_results_1 _res = {v___x_279_, v_tag_280_};
return _res;
}
else
{
lean_dec_ref(v_newF_269_);
struct lean_results_1 _res = {v___y_277_, v___y_278_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_packCalls___lam__1___boxed(lean_object* v___x_281_, lean_object* v_argsPacker_282_, lean_object* v___x_283_, lean_object* v_val_284_, lean_object* v_newF_285_, lean_object* v_args_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_){
_start:
{
lean_object* v_res_292_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_packCalls___lam__1(v___x_281_, v_argsPacker_282_, v___x_283_, v_val_284_, v_newF_285_, v_args_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_);
v_res_292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_292_, 0, _res.v0);
}
lean_dec(v___y_290_);
lean_dec_ref(v___y_289_);
lean_dec(v___y_288_);
lean_dec_ref(v___y_287_);
lean_dec_ref(v_args_286_);
lean_dec_ref(v_argsPacker_282_);
lean_dec_ref(v___x_281_);
return v_res_292_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0_spec__0_spec__2(lean_object* v_xs_293_, lean_object* v_v_294_, lean_object* v_i_295_){
_start:
{
lean_object* v___x_296_; uint8_t v___x_297_; 
v___x_296_ = lean_array_get_size(v_xs_293_);
v___x_297_ = lean_nat_dec_lt(v_i_295_, v___x_296_);
if (v___x_297_ == 0)
{
lean_object* v___x_298_; 
lean_dec(v_i_295_);
v___x_298_ = lean_box(0);
return v___x_298_;
}
else
{
lean_object* v___x_299_; uint8_t v___x_300_; 
v___x_299_ = lean_array_fget_borrowed(v_xs_293_, v_i_295_);
v___x_300_ = lean_name_eq(v___x_299_, v_v_294_);
if (v___x_300_ == 0)
{
lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_301_ = lean_unsigned_to_nat(1u);
v___x_302_ = lean_nat_add(v_i_295_, v___x_301_);
lean_dec(v_i_295_);
v_i_295_ = v___x_302_;
goto _start;
}
else
{
lean_object* v___x_304_; 
v___x_304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_304_, 0, v_i_295_);
return v___x_304_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0_spec__0_spec__2___boxed(lean_object* v_xs_305_, lean_object* v_v_306_, lean_object* v_i_307_){
_start:
{
lean_object* v_res_308_; 
v_res_308_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0_spec__0_spec__2(v_xs_305_, v_v_306_, v_i_307_);
lean_dec(v_v_306_);
lean_dec_ref(v_xs_305_);
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0_spec__0(lean_object* v_xs_309_, lean_object* v_v_310_){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_311_ = lean_unsigned_to_nat(0u);
v___x_312_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0_spec__0_spec__2(v_xs_309_, v_v_310_, v___x_311_);
return v___x_312_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0_spec__0___boxed(lean_object* v_xs_313_, lean_object* v_v_314_){
_start:
{
lean_object* v_res_315_; 
v_res_315_ = l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0_spec__0(v_xs_313_, v_v_314_);
lean_dec(v_v_314_);
lean_dec_ref(v_xs_313_);
return v_res_315_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0(lean_object* v_xs_316_, lean_object* v_v_317_){
_start:
{
lean_object* v___x_318_; 
v___x_318_ = l_Array_finIdxOf_x3f___at___00Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0_spec__0(v_xs_316_, v_v_317_);
if (!lean_is_scalar(v___x_318_))
{
lean_object* v_val_320_; lean_object* v___x_322_; uint8_t v_isShared_323_; uint8_t v_isSharedCheck_327_; 
v_val_320_ = lean_ctor_get(v___x_318_, 0);
v_isSharedCheck_327_ = !lean_is_exclusive(v___x_318_);
if (v_isSharedCheck_327_ == 0)
{
v___x_322_ = v___x_318_;
v_isShared_323_ = v_isSharedCheck_327_;
goto v_resetjp_321_;
}
else
{
lean_inc(v_val_320_);
lean_dec(v___x_318_);
v___x_322_ = lean_box(0);
v_isShared_323_ = v_isSharedCheck_327_;
goto v_resetjp_321_;
}
v_resetjp_321_:
{
lean_object* v___x_325_; 
if (v_isShared_323_ == 0)
{
v___x_325_ = v___x_322_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_326_; 
v_reuseFailAlloc_326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_326_, 0, v_val_320_);
v___x_325_ = v_reuseFailAlloc_326_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
return v___x_325_;
}
}
}
else
{
lean_object* v___x_319_; 
v___x_319_ = lean_box(0);
return v___x_319_;
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0___boxed(lean_object* v_xs_328_, lean_object* v_v_329_){
_start:
{
lean_object* v_res_330_; 
v_res_330_ = l_Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0(v_xs_328_, v_v_329_);
lean_dec(v_v_329_);
lean_dec_ref(v_xs_328_);
return v_res_330_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_packCalls_spec__2(lean_object* v_val_331_, lean_object* v___x_332_, size_t v_sz_333_, size_t v_i_334_, lean_object* v_bs_335_){
_start:
{
uint8_t v___x_336_; 
v___x_336_ = lean_usize_dec_lt(v_i_334_, v_sz_333_);
if (v___x_336_ == 0)
{
return v_bs_335_;
}
else
{
lean_object* v_v_337_; lean_object* v___x_338_; lean_object* v_bs_x27_339_; uint8_t v___y_341_; 
v_v_337_ = lean_array_uget(v_bs_335_, v_i_334_);
v___x_338_ = lean_unsigned_to_nat(0u);
v_bs_x27_339_ = lean_array_uset(v_bs_335_, v_i_334_, v___x_338_);
if (!lean_is_scalar(v_v_337_))
{
uint8_t v___x_348_; 
lean_dec_ref_known(v_v_337_, 1);
v___x_348_ = lean_nat_dec_lt(v_val_331_, v___x_332_);
v___y_341_ = v___x_348_;
goto v___jp_340_;
}
else
{
uint8_t v___x_347_; 
v___x_347_ = 0;
v___y_341_ = v___x_347_;
goto v___jp_340_;
}
v___jp_340_:
{
size_t v___x_342_; size_t v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_342_ = ((size_t)1ULL);
v___x_343_ = lean_usize_add(v_i_334_, v___x_342_);
v___x_344_ = lean_box(v___y_341_);
v___x_345_ = lean_array_uset(v_bs_x27_339_, v_i_334_, v___x_344_);
v_i_334_ = v___x_343_;
v_bs_335_ = v___x_345_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_packCalls_spec__2___boxed(lean_object* v_val_349_, lean_object* v___x_350_, lean_object* v_sz_351_, lean_object* v_i_352_, lean_object* v_bs_353_){
_start:
{
size_t v_sz_boxed_354_; size_t v_i_boxed_355_; lean_object* v_res_356_; 
v_sz_boxed_354_ = lean_unbox_usize(v_sz_351_);
lean_dec(v_sz_351_);
v_i_boxed_355_ = lean_unbox_usize(v_i_352_);
lean_dec(v_i_352_);
v_res_356_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_packCalls_spec__2(v_val_349_, v___x_350_, v_sz_boxed_354_, v_i_boxed_355_, v_bs_353_);
lean_dec(v___x_350_);
lean_dec(v_val_349_);
return v_res_356_;
}
}
static lean_object* _init_l_Lean_Elab_WF_packCalls___lam__2___closed__3(void){
_start:
{
lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_360_ = ((lean_object*)(l_Lean_Elab_WF_packCalls___lam__2___closed__2));
v___x_361_ = lean_unsigned_to_nat(6u);
v___x_362_ = lean_unsigned_to_nat(55u);
v___x_363_ = ((lean_object*)(l_Lean_Elab_WF_packCalls___lam__2___closed__1));
v___x_364_ = ((lean_object*)(l_Lean_Elab_WF_packCalls___lam__2___closed__0));
v___x_365_ = l_mkPanicMessageWithDecl(v___x_364_, v___x_363_, v___x_362_, v___x_361_, v___x_360_);
return v___x_365_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_packCalls___lam__2(lean_object* v_funNames_366_, lean_object* v_fixedParamPerms_367_, lean_object* v___x_368_, lean_object* v_argsPacker_369_, lean_object* v___x_370_, lean_object* v_newF_371_, lean_object* v_e_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_){
_start:
{
lean_object* v___x_378_; uint8_t v___x_379_; 
v___x_378_ = l_Lean_Expr_getAppFn(v_e_372_);
v___x_379_ = l_Lean_Expr_isConst(v___x_378_);
if (v___x_379_ == 0)
{
lean_object* v___x_380_; uint8_t v_tag_381_; 
lean_dec_ref(v___x_378_);
lean_dec_ref(v_newF_371_);
lean_dec_ref(v___x_370_);
lean_dec_ref(v_argsPacker_369_);
v___x_380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_380_, 0, v_e_372_);
v_tag_381_ = 0;
struct lean_results_1 _res = {v___x_380_, v_tag_381_};
return _res;
}
else
{
lean_object* v___x_382_; lean_object* v___x_383_; 
v___x_382_ = l_Lean_Expr_constName_x21(v___x_378_);
lean_dec_ref(v___x_378_);
v___x_383_ = l_Array_idxOf_x3f___at___00Lean_Elab_WF_packCalls_spec__0(v_funNames_366_, v___x_382_);
lean_dec(v___x_382_);
if (lean_obj_tag(v___x_383_) == 1)
{
lean_object* v_val_384_; lean_object* v___x_386_; uint8_t v_isShared_387_; uint8_t v_isSharedCheck_407_; 
v_val_384_ = lean_ctor_get(v___x_383_, 0);
v_isSharedCheck_407_ = !lean_is_exclusive(v___x_383_);
if (v_isSharedCheck_407_ == 0)
{
v___x_386_ = v___x_383_;
v_isShared_387_ = v_isSharedCheck_407_;
goto v_resetjp_385_;
}
else
{
lean_inc(v_val_384_);
lean_dec(v___x_383_);
v___x_386_ = lean_box(0);
v_isShared_387_ = v_isSharedCheck_407_;
goto v_resetjp_385_;
}
v_resetjp_385_:
{
lean_object* v_perms_388_; lean_object* v___x_389_; uint8_t v___x_390_; 
v_perms_388_ = lean_ctor_get(v_fixedParamPerms_367_, 1);
v___x_389_ = lean_array_get_size(v_perms_388_);
v___x_390_ = lean_nat_dec_lt(v_val_384_, v___x_389_);
if (v___x_390_ == 0)
{
lean_object* v___x_391_; 
lean_del_object(v___x_386_);
lean_dec(v_val_384_);
lean_dec_ref(v_e_372_);
lean_dec_ref(v_newF_371_);
lean_dec_ref(v___x_370_);
lean_dec_ref(v_argsPacker_369_);
v___x_391_ = lean_obj_once(&l_Lean_Elab_WF_packCalls___lam__2___closed__3, &l_Lean_Elab_WF_packCalls___lam__2___closed__3_once, _init_l_Lean_Elab_WF_packCalls___lam__2___closed__3);
return l_panic___at___00Lean_Elab_WF_packCalls_spec__1(v___x_391_, v___y_373_, v___y_374_, v___y_375_, v___y_376_);
}
else
{
lean_object* v___x_394_; lean_object* v___f_395_; size_t v_sz_396_; size_t v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___y_400_; uint8_t v___y_401_; 
v___x_394_ = lean_array_get_borrowed(v___x_368_, v_perms_388_, v_val_384_);
lean_inc(v_val_384_);
lean_inc_n(v___x_394_, 2);
v___f_395_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_packCalls___lam__1___boxed), 11, 5);
lean_closure_set(v___f_395_, 0, v___x_394_);
lean_closure_set(v___f_395_, 1, v_argsPacker_369_);
lean_closure_set(v___f_395_, 2, v___x_370_);
lean_closure_set(v___f_395_, 3, v_val_384_);
lean_closure_set(v___f_395_, 4, v_newF_371_);
v_sz_396_ = lean_array_size(v___x_394_);
v___x_397_ = ((size_t)0ULL);
v___x_398_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_packCalls_spec__2(v_val_384_, v___x_389_, v_sz_396_, v___x_397_, v___x_394_);
lean_dec(v_val_384_);
v___x_399_ = lean_array_get_size(v___x_398_);
lean_dec_ref(v___x_398_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_withAppN(v___x_399_, v_e_372_, v___f_395_, v___y_373_, v___y_374_, v___y_375_, v___y_376_);
v___y_400_ = _res.v0;
v___y_401_ = _res.v1;
}
if (v___y_401_ == 0)
{
lean_object* v___x_403_; 
if (v_isShared_387_ == 0)
{
lean_ctor_set_tag(v___x_386_, 0);
lean_ctor_set(v___x_386_, 0, v___y_400_);
v___x_403_ = v___x_386_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v___y_400_);
v___x_403_ = v_reuseFailAlloc_405_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
uint8_t v_tag_404_; 
v_tag_404_ = 0;
struct lean_results_1 _res = {v___x_403_, v_tag_404_};
return _res;
}
}
else
{
uint8_t v_tag_406_; 
lean_del_object(v___x_386_);
v_tag_406_ = 1;
struct lean_results_1 _res = {v___y_400_, v_tag_406_};
return _res;
}
}
}
}
else
{
lean_object* v___x_408_; uint8_t v_tag_409_; 
lean_dec(v___x_383_);
lean_dec_ref(v_newF_371_);
lean_dec_ref(v___x_370_);
lean_dec_ref(v_argsPacker_369_);
v___x_408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_408_, 0, v_e_372_);
v_tag_409_ = 0;
struct lean_results_1 _res = {v___x_408_, v_tag_409_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_packCalls___lam__2___boxed(lean_object* v_funNames_410_, lean_object* v_fixedParamPerms_411_, lean_object* v___x_412_, lean_object* v_argsPacker_413_, lean_object* v___x_414_, lean_object* v_newF_415_, lean_object* v_e_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_){
_start:
{
lean_object* v_res_422_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_packCalls___lam__2(v_funNames_410_, v_fixedParamPerms_411_, v___x_412_, v_argsPacker_413_, v___x_414_, v_newF_415_, v_e_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_);
v_res_422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_422_, 0, _res.v0);
}
lean_dec(v___y_420_);
lean_dec_ref(v___y_419_);
lean_dec(v___y_418_);
lean_dec_ref(v___y_417_);
lean_dec_ref(v___x_412_);
lean_dec_ref(v_fixedParamPerms_411_);
lean_dec_ref(v_funNames_410_);
return v_res_422_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___lam__0(lean_object* v_00_u03b1_423_, lean_object* v_x_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_){
_start:
{
lean_object* v___x_430_; uint8_t v_tag_431_; 
v___x_430_ = lean_apply_1(v_x_424_, lean_box(0));
v_tag_431_ = 0;
struct lean_results_1 _res = {v___x_430_, v_tag_431_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___lam__0___boxed(lean_object* v_00_u03b1_432_, lean_object* v_x_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_){
_start:
{
lean_object* v_res_439_; 
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___lam__0(v_00_u03b1_432_, v_x_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_);
v_res_439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_439_, 0, _res.v0);
}
lean_dec(v___y_437_);
lean_dec_ref(v___y_436_);
lean_dec(v___y_435_);
lean_dec_ref(v___y_434_);
return v_res_439_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___redArg___lam__0(lean_object* v_k_440_, lean_object* v___y_441_, lean_object* v_b_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_){
_start:
{
lean_object* v___x_448_; 
lean_inc(v___y_446_);
lean_inc_ref(v___y_445_);
lean_inc(v___y_444_);
lean_inc_ref(v___y_443_);
lean_inc(v___y_441_);
v___x_448_ = lean_apply_7(v_k_440_, v_b_442_, v___y_441_, v___y_443_, v___y_444_, v___y_445_, v___y_446_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_448_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_448_);
lean_dec_ref(v___x_448_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___redArg___lam__0___boxed(lean_object* v_k_449_, lean_object* v___y_450_, lean_object* v_b_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_){
_start:
{
lean_object* v_res_457_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___redArg___lam__0(v_k_449_, v___y_450_, v_b_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
v_res_457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_457_, 0, _res.v0);
}
lean_dec(v___y_455_);
lean_dec_ref(v___y_454_);
lean_dec(v___y_453_);
lean_dec_ref(v___y_452_);
lean_dec(v___y_450_);
return v_res_457_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12_spec__15___redArg(lean_object* v_name_458_, lean_object* v_type_459_, lean_object* v_val_460_, lean_object* v_k_461_, uint8_t v_nondep_462_, uint8_t v_kind_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_){
_start:
{
lean_object* v___f_470_; lean_object* v___y_471_; uint8_t v___y_472_; 
lean_inc(v___y_464_);
v___f_470_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_470_, 0, v_k_461_);
lean_closure_set(v___f_470_, 1, v___y_464_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_458_, v_type_459_, v_val_460_, v___f_470_, v_nondep_462_, v_kind_463_, v___y_465_, v___y_466_, v___y_467_, v___y_468_);
v___y_471_ = _res.v0;
v___y_472_ = _res.v1;
}
if (v___y_472_ == 0)
{
struct lean_results_1 _res = {v___y_471_, v___y_472_};
return _res;
}
else
{
uint8_t v_tag_473_; 
v_tag_473_ = 1;
struct lean_results_1 _res = {v___y_471_, v_tag_473_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12_spec__15___redArg___boxed(lean_object* v_name_474_, lean_object* v_type_475_, lean_object* v_val_476_, lean_object* v_k_477_, lean_object* v_nondep_478_, lean_object* v_kind_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_){
_start:
{
uint8_t v_nondep_boxed_486_; uint8_t v_kind_boxed_487_; lean_object* v_res_488_; 
v_nondep_boxed_486_ = lean_unbox(v_nondep_478_);
v_kind_boxed_487_ = lean_unbox(v_kind_479_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12_spec__15___redArg(v_name_474_, v_type_475_, v_val_476_, v_k_477_, v_nondep_boxed_486_, v_kind_boxed_487_, v___y_480_, v___y_481_, v___y_482_, v___y_483_, v___y_484_);
v_res_488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_488_, 0, _res.v0);
}
lean_dec(v___y_484_);
lean_dec_ref(v___y_483_);
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
lean_dec(v___y_480_);
return v_res_488_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___redArg(lean_object* v_name_489_, uint8_t v_bi_490_, lean_object* v_type_491_, lean_object* v_k_492_, uint8_t v_kind_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_){
_start:
{
lean_object* v___f_500_; lean_object* v___y_501_; uint8_t v___y_502_; 
lean_inc(v___y_494_);
v___f_500_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_500_, 0, v_k_492_);
lean_closure_set(v___f_500_, 1, v___y_494_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_489_, v_bi_490_, v_type_491_, v___f_500_, v_kind_493_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
v___y_501_ = _res.v0;
v___y_502_ = _res.v1;
}
if (v___y_502_ == 0)
{
struct lean_results_1 _res = {v___y_501_, v___y_502_};
return _res;
}
else
{
uint8_t v_tag_503_; 
v_tag_503_ = 1;
struct lean_results_1 _res = {v___y_501_, v_tag_503_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___redArg___boxed(lean_object* v_name_504_, lean_object* v_bi_505_, lean_object* v_type_506_, lean_object* v_k_507_, lean_object* v_kind_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_){
_start:
{
uint8_t v_bi_boxed_515_; uint8_t v_kind_boxed_516_; lean_object* v_res_517_; 
v_bi_boxed_515_ = lean_unbox(v_bi_505_);
v_kind_boxed_516_ = lean_unbox(v_kind_508_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___redArg(v_name_504_, v_bi_boxed_515_, v_type_506_, v_k_507_, v_kind_boxed_516_, v___y_509_, v___y_510_, v___y_511_, v___y_512_, v___y_513_);
v_res_517_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_517_, 0, _res.v0);
}
lean_dec(v___y_513_);
lean_dec_ref(v___y_512_);
lean_dec(v___y_511_);
lean_dec_ref(v___y_510_);
lean_dec(v___y_509_);
return v_res_517_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg___lam__2(lean_object* v___x_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_){
_start:
{
uint8_t v_tag_524_; 
v_tag_524_ = 0;
struct lean_results_1 _res = {v___x_518_, v_tag_524_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg___lam__2___boxed(lean_object* v___x_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_){
_start:
{
lean_object* v_res_531_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg___lam__2(v___x_525_, v___y_526_, v___y_527_, v___y_528_, v___y_529_);
v_res_531_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_531_, 0, _res.v0);
}
lean_dec(v___y_529_);
lean_dec_ref(v___y_528_);
lean_dec(v___y_527_);
lean_dec_ref(v___y_526_);
return v_res_531_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__0(lean_object* v_00_u03b1_532_, lean_object* v_x_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_){
_start:
{
lean_object* v___x_539_; uint8_t v_tag_540_; 
v___x_539_ = lean_apply_1(v_x_533_, lean_box(0));
v_tag_540_ = 0;
struct lean_results_1 _res = {v___x_539_, v_tag_540_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__0___boxed(lean_object* v_00_u03b1_541_, lean_object* v_x_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_){
_start:
{
lean_object* v_res_548_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__0(v_00_u03b1_541_, v_x_542_, v___y_543_, v___y_544_, v___y_545_, v___y_546_);
v_res_548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_548_, 0, _res.v0);
}
lean_dec(v___y_546_);
lean_dec_ref(v___y_545_);
lean_dec(v___y_544_);
lean_dec_ref(v___y_543_);
return v_res_548_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__3(void){
_start:
{
lean_object* v___x_554_; lean_object* v___x_555_; 
v___x_554_ = l_Lean_maxRecDepthErrorMessage;
v___x_555_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_555_, 0, v___x_554_);
return v___x_555_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__4(void){
_start:
{
lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_556_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__3);
v___x_557_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_557_, 0, v___x_556_);
return v___x_557_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__5(void){
_start:
{
lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; 
v___x_558_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__4);
v___x_559_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__2));
v___x_560_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
lean_ctor_set(v___x_560_, 1, v___x_558_);
return v___x_560_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg(lean_object* v_ref_561_){
_start:
{
lean_object* v___x_563_; lean_object* v___x_564_; uint8_t v_tag_565_; 
v___x_563_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___closed__5);
v___x_564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_564_, 0, v_ref_561_);
lean_ctor_set(v___x_564_, 1, v___x_563_);
v_tag_565_ = 1;
struct lean_results_1 _res = {v___x_564_, v_tag_565_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg___boxed(lean_object* v_ref_566_, lean_object* v___y_567_){
_start:
{
lean_object* v_res_568_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg(v_ref_566_);
v_res_568_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_568_, 0, _res.v0);
}
return v_res_568_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13___redArg(lean_object* v_x_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_){
_start:
{
lean_object* v___y_577_; lean_object* v_toCold_580_; lean_object* v_currRecDepth_581_; lean_object* v_ref_582_; uint16_t v_optionFlags_583_; uint8_t v_suppressElabErrors_584_; uint8_t v_checkDeprecated_585_; uint8_t v_isRecordingDeps_586_; lean_object* v_maxRecDepth_592_; lean_object* v___x_593_; uint8_t v___x_594_; 
v_toCold_580_ = lean_ctor_get(v___y_573_, 0);
v_currRecDepth_581_ = lean_ctor_get(v___y_573_, 1);
v_ref_582_ = lean_ctor_get(v___y_573_, 2);
v_optionFlags_583_ = lean_ctor_get_uint16(v___y_573_, sizeof(void*)*3);
v_suppressElabErrors_584_ = lean_ctor_get_uint8(v___y_573_, sizeof(void*)*3 + 2);
v_checkDeprecated_585_ = lean_ctor_get_uint8(v___y_573_, sizeof(void*)*3 + 3);
v_isRecordingDeps_586_ = lean_ctor_get_uint8(v___y_573_, sizeof(void*)*3 + 4);
v_maxRecDepth_592_ = lean_ctor_get(v_toCold_580_, 3);
v___x_593_ = lean_unsigned_to_nat(0u);
v___x_594_ = lean_nat_dec_eq(v_maxRecDepth_592_, v___x_593_);
if (v___x_594_ == 0)
{
uint8_t v___x_595_; 
v___x_595_ = lean_nat_dec_eq(v_currRecDepth_581_, v_maxRecDepth_592_);
if (v___x_595_ == 0)
{
goto v___jp_587_;
}
else
{
lean_object* v___x_596_; 
lean_dec_ref(v_x_569_);
lean_inc(v_ref_582_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg(v_ref_582_);
v___x_596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_596_, 0, _res.v0);
}
v___y_577_ = v___x_596_;
goto v___jp_576_;
}
}
else
{
goto v___jp_587_;
}
v___jp_576_:
{
if (lean_ptr_tag(v___y_577_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_577_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_577_);
lean_dec_ref(v___y_577_);
return _res;
}
else
{
lean_object* v_a_578_; uint8_t v_tag_579_; 
v_a_578_ = lean_ctor_get(v___y_577_, 0);
lean_inc(v_a_578_);
lean_dec_ref_known(v___y_577_, 1);
v_tag_579_ = 1;
struct lean_results_1 _res = {v_a_578_, v_tag_579_};
return _res;
}
}
v___jp_587_:
{
lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_588_ = lean_unsigned_to_nat(1u);
v___x_589_ = lean_nat_add(v_currRecDepth_581_, v___x_588_);
lean_inc(v_ref_582_);
lean_inc_ref(v_toCold_580_);
v___x_590_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_590_, 0, v_toCold_580_);
lean_ctor_set(v___x_590_, 1, v___x_589_);
lean_ctor_set(v___x_590_, 2, v_ref_582_);
lean_ctor_set_uint16(v___x_590_, sizeof(void*)*3, v_optionFlags_583_);
lean_ctor_set_uint8(v___x_590_, sizeof(void*)*3 + 2, v_suppressElabErrors_584_);
lean_ctor_set_uint8(v___x_590_, sizeof(void*)*3 + 3, v_checkDeprecated_585_);
lean_ctor_set_uint8(v___x_590_, sizeof(void*)*3 + 4, v_isRecordingDeps_586_);
lean_inc(v___y_574_);
lean_inc(v___y_572_);
lean_inc_ref(v___y_571_);
lean_inc(v___y_570_);
v___x_591_ = lean_apply_6(v_x_569_, v___y_570_, v___y_571_, v___y_572_, v___x_590_, v___y_574_, lean_box(0));
v___y_577_ = v___x_591_;
goto v___jp_576_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13___redArg___boxed(lean_object* v_x_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_){
_start:
{
lean_object* v_res_604_; 
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13___redArg(v_x_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
v_res_604_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_604_, 0, _res.v0);
}
lean_dec(v___y_602_);
lean_dec_ref(v___y_601_);
lean_dec(v___y_600_);
lean_dec_ref(v___y_599_);
lean_dec(v___y_598_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6_spec__7___redArg(lean_object* v_a_605_, lean_object* v_x_606_){
_start:
{
if (!lean_is_scalar(v_x_606_))
{
lean_object* v_key_608_; lean_object* v_value_609_; lean_object* v_tail_610_; uint8_t v___x_611_; 
v_key_608_ = lean_ctor_get(v_x_606_, 0);
v_value_609_ = lean_ctor_get(v_x_606_, 1);
v_tail_610_ = lean_ctor_get(v_x_606_, 2);
v___x_611_ = l_Lean_ExprStructEq_beq(v_key_608_, v_a_605_);
if (v___x_611_ == 0)
{
v_x_606_ = v_tail_610_;
goto _start;
}
else
{
lean_object* v___x_613_; 
lean_inc(v_value_609_);
v___x_613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_613_, 0, v_value_609_);
return v___x_613_;
}
}
else
{
lean_object* v___x_607_; 
v___x_607_ = lean_box(0);
return v___x_607_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6_spec__7___redArg___boxed(lean_object* v_a_614_, lean_object* v_x_615_){
_start:
{
lean_object* v_res_616_; 
v_res_616_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6_spec__7___redArg(v_a_614_, v_x_615_);
lean_dec(v_x_615_);
lean_dec_ref(v_a_614_);
return v_res_616_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6___redArg(lean_object* v_m_617_, lean_object* v_a_618_){
_start:
{
lean_object* v_buckets_619_; lean_object* v___x_620_; uint64_t v___x_621_; uint64_t v___x_622_; uint64_t v___x_623_; uint64_t v_fold_624_; uint64_t v___x_625_; uint64_t v___x_626_; uint64_t v___x_627_; size_t v___x_628_; size_t v___x_629_; size_t v___x_630_; size_t v___x_631_; size_t v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; 
v_buckets_619_ = lean_ctor_get(v_m_617_, 1);
v___x_620_ = lean_array_get_size(v_buckets_619_);
v___x_621_ = l_Lean_ExprStructEq_hash(v_a_618_);
v___x_622_ = 32ULL;
v___x_623_ = lean_uint64_shift_right(v___x_621_, v___x_622_);
v_fold_624_ = lean_uint64_xor(v___x_621_, v___x_623_);
v___x_625_ = 16ULL;
v___x_626_ = lean_uint64_shift_right(v_fold_624_, v___x_625_);
v___x_627_ = lean_uint64_xor(v_fold_624_, v___x_626_);
v___x_628_ = lean_uint64_to_usize(v___x_627_);
v___x_629_ = lean_usize_of_nat(v___x_620_);
v___x_630_ = ((size_t)1ULL);
v___x_631_ = lean_usize_sub(v___x_629_, v___x_630_);
v___x_632_ = lean_usize_land(v___x_628_, v___x_631_);
v___x_633_ = lean_array_uget_borrowed(v_buckets_619_, v___x_632_);
v___x_634_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6_spec__7___redArg(v_a_618_, v___x_633_);
return v___x_634_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6___redArg___boxed(lean_object* v_m_635_, lean_object* v_a_636_){
_start:
{
lean_object* v_res_637_; 
v_res_637_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6___redArg(v_m_635_, v_a_636_);
lean_dec_ref(v_a_636_);
lean_dec_ref(v_m_635_);
return v_res_637_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__19___redArg(lean_object* v_a_638_, lean_object* v_x_639_){
_start:
{
if (!lean_is_scalar(v_x_639_))
{
lean_object* v_key_641_; lean_object* v_tail_642_; uint8_t v___x_643_; 
v_key_641_ = lean_ctor_get(v_x_639_, 0);
v_tail_642_ = lean_ctor_get(v_x_639_, 2);
v___x_643_ = l_Lean_ExprStructEq_beq(v_key_641_, v_a_638_);
if (v___x_643_ == 0)
{
v_x_639_ = v_tail_642_;
goto _start;
}
else
{
return v___x_643_;
}
}
else
{
uint8_t v___x_640_; 
v___x_640_ = 0;
return v___x_640_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__19___redArg___boxed(lean_object* v_a_645_, lean_object* v_x_646_){
_start:
{
uint8_t v_res_647_; lean_object* v_r_648_; 
v_res_647_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__19___redArg(v_a_645_, v_x_646_);
lean_dec(v_x_646_);
lean_dec_ref(v_a_645_);
v_r_648_ = lean_box(v_res_647_);
return v_r_648_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__21___redArg(lean_object* v_a_649_, lean_object* v_b_650_, lean_object* v_x_651_){
_start:
{
if (!lean_is_scalar(v_x_651_))
{
lean_object* v_key_652_; lean_object* v_value_653_; lean_object* v_tail_654_; lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_666_; 
v_key_652_ = lean_ctor_get(v_x_651_, 0);
v_value_653_ = lean_ctor_get(v_x_651_, 1);
v_tail_654_ = lean_ctor_get(v_x_651_, 2);
v_isSharedCheck_666_ = !lean_is_exclusive(v_x_651_);
if (v_isSharedCheck_666_ == 0)
{
v___x_656_ = v_x_651_;
v_isShared_657_ = v_isSharedCheck_666_;
goto v_resetjp_655_;
}
else
{
lean_inc(v_tail_654_);
lean_inc(v_value_653_);
lean_inc(v_key_652_);
lean_dec(v_x_651_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_666_;
goto v_resetjp_655_;
}
v_resetjp_655_:
{
uint8_t v___x_658_; 
v___x_658_ = l_Lean_ExprStructEq_beq(v_key_652_, v_a_649_);
if (v___x_658_ == 0)
{
lean_object* v___x_659_; lean_object* v___x_661_; 
v___x_659_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__21___redArg(v_a_649_, v_b_650_, v_tail_654_);
if (v_isShared_657_ == 0)
{
lean_ctor_set(v___x_656_, 2, v___x_659_);
v___x_661_ = v___x_656_;
goto v_reusejp_660_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v_key_652_);
lean_ctor_set(v_reuseFailAlloc_662_, 1, v_value_653_);
lean_ctor_set(v_reuseFailAlloc_662_, 2, v___x_659_);
v___x_661_ = v_reuseFailAlloc_662_;
goto v_reusejp_660_;
}
v_reusejp_660_:
{
return v___x_661_;
}
}
else
{
lean_object* v___x_664_; 
lean_dec(v_value_653_);
lean_dec(v_key_652_);
if (v_isShared_657_ == 0)
{
lean_ctor_set(v___x_656_, 1, v_b_650_);
lean_ctor_set(v___x_656_, 0, v_a_649_);
v___x_664_ = v___x_656_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v_a_649_);
lean_ctor_set(v_reuseFailAlloc_665_, 1, v_b_650_);
lean_ctor_set(v_reuseFailAlloc_665_, 2, v_tail_654_);
v___x_664_ = v_reuseFailAlloc_665_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
return v___x_664_;
}
}
}
}
else
{
lean_dec(v_b_650_);
lean_dec_ref(v_a_649_);
return v_x_651_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20_spec__21_spec__22___redArg(lean_object* v_x_667_, lean_object* v_x_668_){
_start:
{
if (!lean_is_scalar(v_x_668_))
{
lean_object* v_key_669_; lean_object* v_value_670_; lean_object* v_tail_671_; lean_object* v___x_673_; uint8_t v_isShared_674_; uint8_t v_isSharedCheck_694_; 
v_key_669_ = lean_ctor_get(v_x_668_, 0);
v_value_670_ = lean_ctor_get(v_x_668_, 1);
v_tail_671_ = lean_ctor_get(v_x_668_, 2);
v_isSharedCheck_694_ = !lean_is_exclusive(v_x_668_);
if (v_isSharedCheck_694_ == 0)
{
v___x_673_ = v_x_668_;
v_isShared_674_ = v_isSharedCheck_694_;
goto v_resetjp_672_;
}
else
{
lean_inc(v_tail_671_);
lean_inc(v_value_670_);
lean_inc(v_key_669_);
lean_dec(v_x_668_);
v___x_673_ = lean_box(0);
v_isShared_674_ = v_isSharedCheck_694_;
goto v_resetjp_672_;
}
v_resetjp_672_:
{
lean_object* v___x_675_; uint64_t v___x_676_; uint64_t v___x_677_; uint64_t v___x_678_; uint64_t v_fold_679_; uint64_t v___x_680_; uint64_t v___x_681_; uint64_t v___x_682_; size_t v___x_683_; size_t v___x_684_; size_t v___x_685_; size_t v___x_686_; size_t v___x_687_; lean_object* v___x_688_; lean_object* v___x_690_; 
v___x_675_ = lean_array_get_size(v_x_667_);
v___x_676_ = l_Lean_ExprStructEq_hash(v_key_669_);
v___x_677_ = 32ULL;
v___x_678_ = lean_uint64_shift_right(v___x_676_, v___x_677_);
v_fold_679_ = lean_uint64_xor(v___x_676_, v___x_678_);
v___x_680_ = 16ULL;
v___x_681_ = lean_uint64_shift_right(v_fold_679_, v___x_680_);
v___x_682_ = lean_uint64_xor(v_fold_679_, v___x_681_);
v___x_683_ = lean_uint64_to_usize(v___x_682_);
v___x_684_ = lean_usize_of_nat(v___x_675_);
v___x_685_ = ((size_t)1ULL);
v___x_686_ = lean_usize_sub(v___x_684_, v___x_685_);
v___x_687_ = lean_usize_land(v___x_683_, v___x_686_);
v___x_688_ = lean_array_uget_borrowed(v_x_667_, v___x_687_);
lean_inc(v___x_688_);
if (v_isShared_674_ == 0)
{
lean_ctor_set(v___x_673_, 2, v___x_688_);
v___x_690_ = v___x_673_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_693_; 
v_reuseFailAlloc_693_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_693_, 0, v_key_669_);
lean_ctor_set(v_reuseFailAlloc_693_, 1, v_value_670_);
lean_ctor_set(v_reuseFailAlloc_693_, 2, v___x_688_);
v___x_690_ = v_reuseFailAlloc_693_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
lean_object* v___x_691_; 
v___x_691_ = lean_array_uset(v_x_667_, v___x_687_, v___x_690_);
v_x_667_ = v___x_691_;
v_x_668_ = v_tail_671_;
goto _start;
}
}
}
else
{
return v_x_667_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20_spec__21___redArg(lean_object* v_i_695_, lean_object* v_source_696_, lean_object* v_target_697_){
_start:
{
lean_object* v___x_698_; uint8_t v___x_699_; 
v___x_698_ = lean_array_get_size(v_source_696_);
v___x_699_ = lean_nat_dec_lt(v_i_695_, v___x_698_);
if (v___x_699_ == 0)
{
lean_dec_ref(v_source_696_);
lean_dec(v_i_695_);
return v_target_697_;
}
else
{
lean_object* v_xs_700_; lean_object* v_es_701_; lean_object* v___x_702_; lean_object* v_source_703_; lean_object* v_target_704_; lean_object* v___x_705_; lean_object* v___x_706_; 
v_xs_700_ = lean_ensure_exclusive_array(v_source_696_);
v_es_701_ = lean_array_fget_borrowed(v_xs_700_, v_i_695_);
v___x_702_ = lean_box(0);
v_source_703_ = lean_array_fset_exclusive_no_dec(v_xs_700_, v_i_695_, v___x_702_);
v_target_704_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20_spec__21_spec__22___redArg(v_target_697_, v_es_701_);
v___x_705_ = lean_unsigned_to_nat(1u);
v___x_706_ = lean_nat_add(v_i_695_, v___x_705_);
lean_dec(v_i_695_);
v_i_695_ = v___x_706_;
v_source_696_ = v_source_703_;
v_target_697_ = v_target_704_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20___redArg(lean_object* v_data_708_){
_start:
{
lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v_nbuckets_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; 
v___x_709_ = lean_array_get_size(v_data_708_);
v___x_710_ = lean_unsigned_to_nat(2u);
v_nbuckets_711_ = lean_nat_mul(v___x_709_, v___x_710_);
v___x_712_ = lean_unsigned_to_nat(0u);
v___x_713_ = lean_box(0);
v___x_714_ = lean_mk_array(v_nbuckets_711_, v___x_713_);
v___x_715_ = lean_array_propagate_mark(v_data_708_, v___x_714_);
v___x_716_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20_spec__21___redArg(v___x_712_, v_data_708_, v___x_715_);
return v___x_716_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14___redArg(lean_object* v_m_717_, lean_object* v_a_718_, lean_object* v_b_719_){
_start:
{
lean_object* v_size_720_; lean_object* v_buckets_721_; lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_764_; 
v_size_720_ = lean_ctor_get(v_m_717_, 0);
v_buckets_721_ = lean_ctor_get(v_m_717_, 1);
v_isSharedCheck_764_ = !lean_is_exclusive(v_m_717_);
if (v_isSharedCheck_764_ == 0)
{
v___x_723_ = v_m_717_;
v_isShared_724_ = v_isSharedCheck_764_;
goto v_resetjp_722_;
}
else
{
lean_inc(v_buckets_721_);
lean_inc(v_size_720_);
lean_dec(v_m_717_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_764_;
goto v_resetjp_722_;
}
v_resetjp_722_:
{
lean_object* v___x_725_; uint64_t v___x_726_; uint64_t v___x_727_; uint64_t v___x_728_; uint64_t v_fold_729_; uint64_t v___x_730_; uint64_t v___x_731_; uint64_t v___x_732_; size_t v___x_733_; size_t v___x_734_; size_t v___x_735_; size_t v___x_736_; size_t v___x_737_; lean_object* v_bkt_738_; uint8_t v___x_739_; 
v___x_725_ = lean_array_get_size(v_buckets_721_);
v___x_726_ = l_Lean_ExprStructEq_hash(v_a_718_);
v___x_727_ = 32ULL;
v___x_728_ = lean_uint64_shift_right(v___x_726_, v___x_727_);
v_fold_729_ = lean_uint64_xor(v___x_726_, v___x_728_);
v___x_730_ = 16ULL;
v___x_731_ = lean_uint64_shift_right(v_fold_729_, v___x_730_);
v___x_732_ = lean_uint64_xor(v_fold_729_, v___x_731_);
v___x_733_ = lean_uint64_to_usize(v___x_732_);
v___x_734_ = lean_usize_of_nat(v___x_725_);
v___x_735_ = ((size_t)1ULL);
v___x_736_ = lean_usize_sub(v___x_734_, v___x_735_);
v___x_737_ = lean_usize_land(v___x_733_, v___x_736_);
v_bkt_738_ = lean_array_uget_borrowed(v_buckets_721_, v___x_737_);
v___x_739_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__19___redArg(v_a_718_, v_bkt_738_);
if (v___x_739_ == 0)
{
lean_object* v___x_740_; lean_object* v_size_x27_741_; lean_object* v___x_742_; lean_object* v_buckets_x27_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; uint8_t v___x_749_; 
v___x_740_ = lean_unsigned_to_nat(1u);
v_size_x27_741_ = lean_nat_add(v_size_720_, v___x_740_);
lean_dec(v_size_720_);
lean_inc(v_bkt_738_);
v___x_742_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_742_, 0, v_a_718_);
lean_ctor_set(v___x_742_, 1, v_b_719_);
lean_ctor_set(v___x_742_, 2, v_bkt_738_);
v_buckets_x27_743_ = lean_array_uset(v_buckets_721_, v___x_737_, v___x_742_);
v___x_744_ = lean_unsigned_to_nat(4u);
v___x_745_ = lean_nat_mul(v_size_x27_741_, v___x_744_);
v___x_746_ = lean_unsigned_to_nat(3u);
v___x_747_ = lean_nat_div(v___x_745_, v___x_746_);
lean_dec(v___x_745_);
v___x_748_ = lean_array_get_size(v_buckets_x27_743_);
v___x_749_ = lean_nat_dec_le(v___x_747_, v___x_748_);
lean_dec(v___x_747_);
if (v___x_749_ == 0)
{
lean_object* v_val_750_; lean_object* v___x_752_; 
v_val_750_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20___redArg(v_buckets_x27_743_);
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 1, v_val_750_);
lean_ctor_set(v___x_723_, 0, v_size_x27_741_);
v___x_752_ = v___x_723_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_753_; 
v_reuseFailAlloc_753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_753_, 0, v_size_x27_741_);
lean_ctor_set(v_reuseFailAlloc_753_, 1, v_val_750_);
v___x_752_ = v_reuseFailAlloc_753_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
return v___x_752_;
}
}
else
{
lean_object* v___x_755_; 
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 1, v_buckets_x27_743_);
lean_ctor_set(v___x_723_, 0, v_size_x27_741_);
v___x_755_ = v___x_723_;
goto v_reusejp_754_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v_size_x27_741_);
lean_ctor_set(v_reuseFailAlloc_756_, 1, v_buckets_x27_743_);
v___x_755_ = v_reuseFailAlloc_756_;
goto v_reusejp_754_;
}
v_reusejp_754_:
{
return v___x_755_;
}
}
}
else
{
lean_object* v___x_757_; lean_object* v_buckets_x27_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_762_; 
lean_inc(v_bkt_738_);
v___x_757_ = lean_box(0);
v_buckets_x27_758_ = lean_array_uset(v_buckets_721_, v___x_737_, v___x_757_);
v___x_759_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__21___redArg(v_a_718_, v_b_719_, v_bkt_738_);
v___x_760_ = lean_array_uset(v_buckets_x27_758_, v___x_737_, v___x_759_);
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 1, v___x_760_);
v___x_762_ = v___x_723_;
goto v_reusejp_761_;
}
else
{
lean_object* v_reuseFailAlloc_763_; 
v_reuseFailAlloc_763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_763_, 0, v_size_720_);
lean_ctor_set(v_reuseFailAlloc_763_, 1, v___x_760_);
v___x_762_ = v_reuseFailAlloc_763_;
goto v_reusejp_761_;
}
v_reusejp_761_:
{
return v___x_762_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__2(lean_object* v_a_765_, lean_object* v_e_766_, lean_object* v_a_767_){
_start:
{
lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; 
v___x_769_ = lean_st_ref_take(v_a_765_);
v___x_770_ = lean_box(0);
v___x_771_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14___redArg(v___x_769_, v_e_766_, v_a_767_);
v___x_772_ = lean_st_ref_put(v_a_765_, v___x_771_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__2___boxed(lean_object* v_a_773_, lean_object* v_e_774_, lean_object* v_a_775_, lean_object* v___y_776_){
_start:
{
lean_object* v_res_777_; 
v_res_777_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__2(v_a_773_, v_e_774_, v_a_775_);
lean_dec(v_a_773_);
return v_res_777_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10___lam__0___boxed(lean_object* v_fvars_778_, lean_object* v_pre_779_, lean_object* v_post_780_, lean_object* v_usedLetOnly_781_, lean_object* v_skipConstInApp_782_, lean_object* v_skipInstances_783_, lean_object* v_body_784_, lean_object* v_x_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_){
_start:
{
uint8_t v_usedLetOnly_boxed_792_; uint8_t v_skipConstInApp_boxed_793_; uint8_t v_skipInstances_boxed_794_; lean_object* v_res_795_; 
v_usedLetOnly_boxed_792_ = lean_unbox(v_usedLetOnly_781_);
v_skipConstInApp_boxed_793_ = lean_unbox(v_skipConstInApp_782_);
v_skipInstances_boxed_794_ = lean_unbox(v_skipInstances_783_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10___lam__0(v_fvars_778_, v_pre_779_, v_post_780_, v_usedLetOnly_boxed_792_, v_skipConstInApp_boxed_793_, v_skipInstances_boxed_794_, v_body_784_, v_x_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_);
v_res_795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_795_, 0, _res.v0);
}
lean_dec(v___y_790_);
lean_dec_ref(v___y_789_);
lean_dec(v___y_788_);
lean_dec_ref(v___y_787_);
lean_dec(v___y_786_);
return v_res_795_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__7(lean_object* v_pre_797_, lean_object* v_post_798_, uint8_t v_usedLetOnly_799_, uint8_t v_skipConstInApp_800_, uint8_t v_skipInstances_801_, size_t v_sz_802_, size_t v_i_803_, lean_object* v_bs_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_){
_start:
{
uint8_t v___x_811_; 
v___x_811_ = lean_usize_dec_lt(v_i_803_, v_sz_802_);
if (v___x_811_ == 0)
{
uint8_t v_tag_812_; 
lean_dec_ref(v_post_798_);
lean_dec_ref(v_pre_797_);
v_tag_812_ = 0;
struct lean_results_1 _res = {v_bs_804_, v_tag_812_};
return _res;
}
else
{
lean_object* v_v_813_; lean_object* v___x_814_; lean_object* v_bs_x27_815_; lean_object* v___y_816_; uint8_t v___y_817_; 
v_v_813_ = lean_array_uget(v_bs_804_, v_i_803_);
v___x_814_ = lean_unsigned_to_nat(0u);
v_bs_x27_815_ = lean_array_uset(v_bs_804_, v_i_803_, v___x_814_);
lean_inc_ref(v_post_798_);
lean_inc_ref(v_pre_797_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(v_pre_797_, v_post_798_, v_usedLetOnly_799_, v_skipConstInApp_800_, v_skipInstances_801_, v_v_813_, v___y_805_, v___y_806_, v___y_807_, v___y_808_, v___y_809_);
v___y_816_ = _res.v0;
v___y_817_ = _res.v1;
}
if (v___y_817_ == 0)
{
size_t v___x_818_; size_t v___x_819_; lean_object* v___x_820_; 
v___x_818_ = ((size_t)1ULL);
v___x_819_ = lean_usize_add(v_i_803_, v___x_818_);
v___x_820_ = lean_array_uset(v_bs_x27_815_, v_i_803_, v___y_816_);
v_i_803_ = v___x_819_;
v_bs_804_ = v___x_820_;
goto _start;
}
else
{
uint8_t v_tag_823_; 
lean_dec_ref(v_bs_x27_815_);
lean_dec_ref(v_post_798_);
lean_dec_ref(v_pre_797_);
v_tag_823_ = 1;
struct lean_results_1 _res = {v___y_816_, v_tag_823_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__8(lean_object* v_pre_824_, lean_object* v_post_825_, uint8_t v_usedLetOnly_826_, uint8_t v_skipConstInApp_827_, uint8_t v_skipInstances_828_, lean_object* v_e_829_, lean_object* v_a_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_){
_start:
{
lean_object* v___x_836_; 
lean_inc_ref(v_post_825_);
lean_inc(v___y_834_);
lean_inc_ref(v___y_833_);
lean_inc(v___y_832_);
lean_inc_ref(v___y_831_);
lean_inc_ref(v_e_829_);
v___x_836_ = lean_apply_6(v_post_825_, v_e_829_, v___y_831_, v___y_832_, v___y_833_, v___y_834_, lean_box(0));
if (lean_ptr_tag(v___x_836_) == 0)
{
lean_object* v_a_837_; 
v_a_837_ = lean_ctor_get(v___x_836_, 0);
lean_inc(v_a_837_);
lean_dec_ref_known(v___x_836_, 1);
switch(lean_obj_tag(v_a_837_))
{
case 0:
{
lean_object* v_e_838_; uint8_t v_tag_839_; 
lean_dec_ref(v_e_829_);
lean_dec_ref(v_post_825_);
lean_dec_ref(v_pre_824_);
v_e_838_ = lean_ctor_get(v_a_837_, 0);
lean_inc_ref(v_e_838_);
lean_dec_ref_known(v_a_837_, 1);
v_tag_839_ = 0;
struct lean_results_1 _res = {v_e_838_, v_tag_839_};
return _res;
}
case 1:
{
lean_object* v_e_840_; 
lean_dec_ref(v_e_829_);
v_e_840_ = lean_ctor_get(v_a_837_, 0);
lean_inc_ref(v_e_840_);
lean_dec_ref_known(v_a_837_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(v_pre_824_, v_post_825_, v_usedLetOnly_826_, v_skipConstInApp_827_, v_skipInstances_828_, v_e_840_, v_a_830_, v___y_831_, v___y_832_, v___y_833_, v___y_834_);
}
case 2:
{
lean_object* v_e_x3f_843_; 
lean_dec_ref(v_post_825_);
lean_dec_ref(v_pre_824_);
v_e_x3f_843_ = lean_ctor_get(v_a_837_, 0);
lean_inc(v_e_x3f_843_);
lean_dec_ref_known(v_a_837_, 1);
if (!lean_is_scalar(v_e_x3f_843_))
{
lean_object* v_val_845_; uint8_t v_tag_846_; 
lean_dec_ref(v_e_829_);
v_val_845_ = lean_ctor_get(v_e_x3f_843_, 0);
lean_inc(v_val_845_);
lean_dec_ref_known(v_e_x3f_843_, 1);
v_tag_846_ = 0;
struct lean_results_1 _res = {v_val_845_, v_tag_846_};
return _res;
}
else
{
uint8_t v_tag_844_; 
v_tag_844_ = 0;
struct lean_results_1 _res = {v_e_829_, v_tag_844_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_847_; uint8_t v_tag_848_; 
lean_dec_ref(v_e_829_);
lean_dec_ref(v_post_825_);
lean_dec_ref(v_pre_824_);
v_a_847_ = lean_ctor_get(v___x_836_, 0);
lean_inc(v_a_847_);
lean_dec_ref_known(v___x_836_, 1);
v_tag_848_ = 1;
struct lean_results_1 _res = {v_a_847_, v_tag_848_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg___lam__0(lean_object* v_pre_849_, lean_object* v_post_850_, uint8_t v_usedLetOnly_851_, uint8_t v_skipConstInApp_852_, uint8_t v_skipInstances_853_, lean_object* v___x_854_, lean_object* v___y_855_, lean_object* v_b_856_, lean_object* v_a_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_){
_start:
{
lean_object* v___y_863_; uint8_t v___y_864_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(v_pre_849_, v_post_850_, v_usedLetOnly_851_, v_skipConstInApp_852_, v_skipInstances_853_, v___x_854_, v___y_855_, v___y_858_, v___y_859_, v___y_860_, v___y_861_);
v___y_863_ = _res.v0;
v___y_864_ = _res.v1;
}
if (v___y_864_ == 0)
{
lean_object* v___x_865_; lean_object* v___x_866_; uint8_t v_tag_867_; 
v___x_865_ = lean_array_fset(v_b_856_, v_a_857_, v___y_863_);
v___x_866_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_866_, 0, v___x_865_);
v_tag_867_ = 0;
struct lean_results_1 _res = {v___x_866_, v_tag_867_};
return _res;
}
else
{
uint8_t v_tag_868_; 
lean_dec_ref(v_b_856_);
v_tag_868_ = 1;
struct lean_results_1 _res = {v___y_863_, v_tag_868_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg___lam__0___boxed(lean_object* v_pre_869_, lean_object* v_post_870_, lean_object* v_usedLetOnly_871_, lean_object* v_skipConstInApp_872_, lean_object* v_skipInstances_873_, lean_object* v___x_874_, lean_object* v___y_875_, lean_object* v_b_876_, lean_object* v_a_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_){
_start:
{
uint8_t v_usedLetOnly_boxed_883_; uint8_t v_skipConstInApp_boxed_884_; uint8_t v_skipInstances_boxed_885_; lean_object* v_res_886_; 
v_usedLetOnly_boxed_883_ = lean_unbox(v_usedLetOnly_871_);
v_skipConstInApp_boxed_884_ = lean_unbox(v_skipConstInApp_872_);
v_skipInstances_boxed_885_ = lean_unbox(v_skipInstances_873_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg___lam__0(v_pre_869_, v_post_870_, v_usedLetOnly_boxed_883_, v_skipConstInApp_boxed_884_, v_skipInstances_boxed_885_, v___x_874_, v___y_875_, v_b_876_, v_a_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_);
v_res_886_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_886_, 0, _res.v0);
}
lean_dec(v___y_881_);
lean_dec_ref(v___y_880_);
lean_dec(v___y_879_);
lean_dec_ref(v___y_878_);
lean_dec(v_a_877_);
lean_dec(v___y_875_);
return v_res_886_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg(lean_object* v_upperBound_887_, lean_object* v___x_888_, lean_object* v_pre_889_, lean_object* v_post_890_, uint8_t v_usedLetOnly_891_, uint8_t v_skipConstInApp_892_, uint8_t v_skipInstances_893_, lean_object* v_a_894_, lean_object* v_b_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_){
_start:
{
lean_object* v___y_903_; uint8_t v___x_915_; 
v___x_915_ = lean_nat_dec_lt(v_a_894_, v_upperBound_887_);
if (v___x_915_ == 0)
{
uint8_t v_tag_916_; 
lean_dec(v_a_894_);
lean_dec_ref(v_post_890_);
lean_dec_ref(v_pre_889_);
v_tag_916_ = 0;
struct lean_results_1 _res = {v_b_895_, v_tag_916_};
return _res;
}
else
{
lean_object* v___x_917_; lean_object* v___x_918_; uint8_t v___x_919_; 
v___x_917_ = lean_array_fget_borrowed(v_b_895_, v_a_894_);
v___x_918_ = lean_array_get_size(v___x_888_);
v___x_919_ = lean_nat_dec_lt(v_a_894_, v___x_918_);
if (v___x_919_ == 0)
{
lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___f_923_; 
lean_inc(v___x_917_);
v___x_920_ = lean_box(v_usedLetOnly_891_);
v___x_921_ = lean_box(v_skipConstInApp_892_);
v___x_922_ = lean_box(v_skipInstances_893_);
lean_inc(v_a_894_);
lean_inc(v___y_896_);
lean_inc_ref(v_post_890_);
lean_inc_ref(v_pre_889_);
v___f_923_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_923_, 0, v_pre_889_);
lean_closure_set(v___f_923_, 1, v_post_890_);
lean_closure_set(v___f_923_, 2, v___x_920_);
lean_closure_set(v___f_923_, 3, v___x_921_);
lean_closure_set(v___f_923_, 4, v___x_922_);
lean_closure_set(v___f_923_, 5, v___x_917_);
lean_closure_set(v___f_923_, 6, v___y_896_);
lean_closure_set(v___f_923_, 7, v_b_895_);
lean_closure_set(v___f_923_, 8, v_a_894_);
v___y_903_ = v___f_923_;
goto v___jp_902_;
}
else
{
lean_object* v___x_924_; uint8_t v_isInstance_925_; 
v___x_924_ = lean_array_fget_borrowed(v___x_888_, v_a_894_);
v_isInstance_925_ = lean_ctor_get_uint8(v___x_924_, sizeof(void*)*1 + 4);
if (v_isInstance_925_ == 0)
{
lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___f_929_; 
lean_inc(v___x_917_);
v___x_926_ = lean_box(v_usedLetOnly_891_);
v___x_927_ = lean_box(v_skipConstInApp_892_);
v___x_928_ = lean_box(v_skipInstances_893_);
lean_inc(v_a_894_);
lean_inc(v___y_896_);
lean_inc_ref(v_post_890_);
lean_inc_ref(v_pre_889_);
v___f_929_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_929_, 0, v_pre_889_);
lean_closure_set(v___f_929_, 1, v_post_890_);
lean_closure_set(v___f_929_, 2, v___x_926_);
lean_closure_set(v___f_929_, 3, v___x_927_);
lean_closure_set(v___f_929_, 4, v___x_928_);
lean_closure_set(v___f_929_, 5, v___x_917_);
lean_closure_set(v___f_929_, 6, v___y_896_);
lean_closure_set(v___f_929_, 7, v_b_895_);
lean_closure_set(v___f_929_, 8, v_a_894_);
v___y_903_ = v___f_929_;
goto v___jp_902_;
}
else
{
lean_object* v___x_930_; lean_object* v___f_931_; 
v___x_930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_930_, 0, v_b_895_);
v___f_931_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg___lam__2___boxed), 6, 1);
lean_closure_set(v___f_931_, 0, v___x_930_);
v___y_903_ = v___f_931_;
goto v___jp_902_;
}
}
}
v___jp_902_:
{
lean_object* v___x_904_; 
lean_inc(v___y_900_);
lean_inc_ref(v___y_899_);
lean_inc(v___y_898_);
lean_inc_ref(v___y_897_);
v___x_904_ = lean_apply_5(v___y_903_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, lean_box(0));
if (lean_ptr_tag(v___x_904_) == 0)
{
lean_object* v_a_905_; 
v_a_905_ = lean_ctor_get(v___x_904_, 0);
lean_inc(v_a_905_);
lean_dec_ref_known(v___x_904_, 1);
if (lean_obj_tag(v_a_905_) == 0)
{
lean_object* v_a_906_; uint8_t v_tag_907_; 
lean_dec(v_a_894_);
lean_dec_ref(v_post_890_);
lean_dec_ref(v_pre_889_);
v_a_906_ = lean_ctor_get(v_a_905_, 0);
lean_inc(v_a_906_);
lean_dec_ref_known(v_a_905_, 1);
v_tag_907_ = 0;
struct lean_results_1 _res = {v_a_906_, v_tag_907_};
return _res;
}
else
{
lean_object* v_a_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
v_a_908_ = lean_ctor_get(v_a_905_, 0);
lean_inc(v_a_908_);
lean_dec_ref_known(v_a_905_, 1);
v___x_909_ = lean_unsigned_to_nat(1u);
v___x_910_ = lean_nat_add(v_a_894_, v___x_909_);
lean_dec(v_a_894_);
v_a_894_ = v___x_910_;
v_b_895_ = v_a_908_;
goto _start;
}
}
else
{
lean_object* v_a_913_; uint8_t v_tag_914_; 
lean_dec(v_a_894_);
lean_dec_ref(v_post_890_);
lean_dec_ref(v_pre_889_);
v_a_913_ = lean_ctor_get(v___x_904_, 0);
lean_inc(v_a_913_);
lean_dec_ref_known(v___x_904_, 1);
v_tag_914_ = 1;
struct lean_results_1 _res = {v_a_913_, v_tag_914_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__11___lam__0(lean_object* v_fvars_932_, lean_object* v_pre_933_, lean_object* v_post_934_, uint8_t v_usedLetOnly_935_, uint8_t v_skipConstInApp_936_, uint8_t v_skipInstances_937_, lean_object* v_body_938_, lean_object* v_x_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_){
_start:
{
lean_object* v___x_946_; 
v___x_946_ = lean_array_push(v_fvars_932_, v_x_939_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__11(v_pre_933_, v_post_934_, v_usedLetOnly_935_, v_skipConstInApp_936_, v_skipInstances_937_, v___x_946_, v_body_938_, v___y_940_, v___y_941_, v___y_942_, v___y_943_, v___y_944_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__11___lam__0___boxed(lean_object* v_fvars_949_, lean_object* v_pre_950_, lean_object* v_post_951_, lean_object* v_usedLetOnly_952_, lean_object* v_skipConstInApp_953_, lean_object* v_skipInstances_954_, lean_object* v_body_955_, lean_object* v_x_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_){
_start:
{
uint8_t v_usedLetOnly_boxed_963_; uint8_t v_skipConstInApp_boxed_964_; uint8_t v_skipInstances_boxed_965_; lean_object* v_res_966_; 
v_usedLetOnly_boxed_963_ = lean_unbox(v_usedLetOnly_952_);
v_skipConstInApp_boxed_964_ = lean_unbox(v_skipConstInApp_953_);
v_skipInstances_boxed_965_ = lean_unbox(v_skipInstances_954_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__11___lam__0(v_fvars_949_, v_pre_950_, v_post_951_, v_usedLetOnly_boxed_963_, v_skipConstInApp_boxed_964_, v_skipInstances_boxed_965_, v_body_955_, v_x_956_, v___y_957_, v___y_958_, v___y_959_, v___y_960_, v___y_961_);
v_res_966_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_966_, 0, _res.v0);
}
lean_dec(v___y_961_);
lean_dec_ref(v___y_960_);
lean_dec(v___y_959_);
lean_dec_ref(v___y_958_);
lean_dec(v___y_957_);
return v_res_966_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__11(lean_object* v_pre_967_, lean_object* v_post_968_, uint8_t v_usedLetOnly_969_, uint8_t v_skipConstInApp_970_, uint8_t v_skipInstances_971_, lean_object* v_fvars_972_, lean_object* v_e_973_, lean_object* v_a_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_){
_start:
{
if (lean_ptr_tag(v_e_973_) == 6)
{
lean_object* v_binderName_980_; lean_object* v_binderType_981_; lean_object* v_body_982_; uint8_t v_binderInfo_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___f_987_; lean_object* v___x_988_; lean_object* v___y_989_; uint8_t v___y_990_; 
v_binderName_980_ = lean_ctor_get(v_e_973_, 0);
lean_inc(v_binderName_980_);
v_binderType_981_ = lean_ctor_get(v_e_973_, 1);
lean_inc_ref(v_binderType_981_);
v_body_982_ = lean_ctor_get(v_e_973_, 2);
lean_inc_ref(v_body_982_);
v_binderInfo_983_ = lean_ctor_get_uint8(v_e_973_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_973_, 3);
v___x_984_ = lean_box(v_usedLetOnly_969_);
v___x_985_ = lean_box(v_skipConstInApp_970_);
v___x_986_ = lean_box(v_skipInstances_971_);
lean_inc_ref(v_post_968_);
lean_inc_ref(v_pre_967_);
lean_inc_ref(v_fvars_972_);
v___f_987_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__11___lam__0___boxed), 14, 7);
lean_closure_set(v___f_987_, 0, v_fvars_972_);
lean_closure_set(v___f_987_, 1, v_pre_967_);
lean_closure_set(v___f_987_, 2, v_post_968_);
lean_closure_set(v___f_987_, 3, v___x_984_);
lean_closure_set(v___f_987_, 4, v___x_985_);
lean_closure_set(v___f_987_, 5, v___x_986_);
lean_closure_set(v___f_987_, 6, v_body_982_);
v___x_988_ = lean_expr_instantiate_rev(v_binderType_981_, v_fvars_972_);
lean_dec_ref(v_fvars_972_);
lean_dec_ref(v_binderType_981_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(v_pre_967_, v_post_968_, v_usedLetOnly_969_, v_skipConstInApp_970_, v_skipInstances_971_, v___x_988_, v_a_974_, v___y_975_, v___y_976_, v___y_977_, v___y_978_);
v___y_989_ = _res.v0;
v___y_990_ = _res.v1;
}
if (v___y_990_ == 0)
{
uint8_t v___x_991_; 
v___x_991_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___redArg(v_binderName_980_, v_binderInfo_983_, v___y_989_, v___f_987_, v___x_991_, v_a_974_, v___y_975_, v___y_976_, v___y_977_, v___y_978_);
}
else
{
lean_dec_ref(v___f_987_);
lean_dec(v_binderName_980_);
struct lean_results_1 _res = {v___y_989_, v___y_990_};
return _res;
}
}
else
{
lean_object* v___x_994_; lean_object* v___y_995_; uint8_t v___y_996_; 
v___x_994_ = lean_expr_instantiate_rev(v_e_973_, v_fvars_972_);
lean_dec_ref(v_e_973_);
lean_inc_ref(v_post_968_);
lean_inc_ref(v_pre_967_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(v_pre_967_, v_post_968_, v_usedLetOnly_969_, v_skipConstInApp_970_, v_skipInstances_971_, v___x_994_, v_a_974_, v___y_975_, v___y_976_, v___y_977_, v___y_978_);
v___y_995_ = _res.v0;
v___y_996_ = _res.v1;
}
if (v___y_996_ == 0)
{
uint8_t v___x_997_; uint8_t v___x_998_; uint8_t v___x_999_; lean_object* v___y_1000_; uint8_t v___y_1001_; 
v___x_997_ = 0;
v___x_998_ = 1;
v___x_999_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_fvars_972_, v___y_995_, v___x_997_, v_usedLetOnly_969_, v___x_997_, v___x_998_, v___x_999_, v___y_975_, v___y_976_, v___y_977_, v___y_978_);
v___y_1000_ = _res.v0;
v___y_1001_ = _res.v1;
}
lean_dec_ref(v_fvars_972_);
if (v___y_1001_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__8(v_pre_967_, v_post_968_, v_usedLetOnly_969_, v_skipConstInApp_970_, v_skipInstances_971_, v___y_1000_, v_a_974_, v___y_975_, v___y_976_, v___y_977_, v___y_978_);
}
else
{
lean_dec_ref(v_post_968_);
lean_dec_ref(v_pre_967_);
struct lean_results_1 _res = {v___y_1000_, v___y_1001_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_972_);
lean_dec_ref(v_post_968_);
lean_dec_ref(v_pre_967_);
struct lean_results_1 _res = {v___y_995_, v___y_996_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12___lam__0(lean_object* v_fvars_1004_, lean_object* v_pre_1005_, lean_object* v_post_1006_, uint8_t v_usedLetOnly_1007_, uint8_t v_skipConstInApp_1008_, uint8_t v_skipInstances_1009_, lean_object* v_body_1010_, lean_object* v_x_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_){
_start:
{
lean_object* v___x_1018_; 
v___x_1018_ = lean_array_push(v_fvars_1004_, v_x_1011_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12(v_pre_1005_, v_post_1006_, v_usedLetOnly_1007_, v_skipConstInApp_1008_, v_skipInstances_1009_, v___x_1018_, v_body_1010_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12___lam__0___boxed(lean_object* v_fvars_1021_, lean_object* v_pre_1022_, lean_object* v_post_1023_, lean_object* v_usedLetOnly_1024_, lean_object* v_skipConstInApp_1025_, lean_object* v_skipInstances_1026_, lean_object* v_body_1027_, lean_object* v_x_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_){
_start:
{
uint8_t v_usedLetOnly_boxed_1035_; uint8_t v_skipConstInApp_boxed_1036_; uint8_t v_skipInstances_boxed_1037_; lean_object* v_res_1038_; 
v_usedLetOnly_boxed_1035_ = lean_unbox(v_usedLetOnly_1024_);
v_skipConstInApp_boxed_1036_ = lean_unbox(v_skipConstInApp_1025_);
v_skipInstances_boxed_1037_ = lean_unbox(v_skipInstances_1026_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12___lam__0(v_fvars_1021_, v_pre_1022_, v_post_1023_, v_usedLetOnly_boxed_1035_, v_skipConstInApp_boxed_1036_, v_skipInstances_boxed_1037_, v_body_1027_, v_x_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_);
v_res_1038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1038_, 0, _res.v0);
}
lean_dec(v___y_1033_);
lean_dec_ref(v___y_1032_);
lean_dec(v___y_1031_);
lean_dec_ref(v___y_1030_);
lean_dec(v___y_1029_);
return v_res_1038_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12(lean_object* v_pre_1039_, lean_object* v_post_1040_, uint8_t v_usedLetOnly_1041_, uint8_t v_skipConstInApp_1042_, uint8_t v_skipInstances_1043_, lean_object* v_fvars_1044_, lean_object* v_e_1045_, lean_object* v_a_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_){
_start:
{
if (lean_ptr_tag(v_e_1045_) == 8)
{
lean_object* v_declName_1052_; lean_object* v_type_1053_; lean_object* v_value_1054_; lean_object* v_body_1055_; uint8_t v_nondep_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___f_1060_; lean_object* v___x_1061_; lean_object* v___y_1062_; uint8_t v___y_1063_; 
v_declName_1052_ = lean_ctor_get(v_e_1045_, 0);
lean_inc(v_declName_1052_);
v_type_1053_ = lean_ctor_get(v_e_1045_, 1);
lean_inc_ref(v_type_1053_);
v_value_1054_ = lean_ctor_get(v_e_1045_, 2);
lean_inc_ref(v_value_1054_);
v_body_1055_ = lean_ctor_get(v_e_1045_, 3);
lean_inc_ref(v_body_1055_);
v_nondep_1056_ = lean_ctor_get_uint8(v_e_1045_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_1045_, 4);
v___x_1057_ = lean_box(v_usedLetOnly_1041_);
v___x_1058_ = lean_box(v_skipConstInApp_1042_);
v___x_1059_ = lean_box(v_skipInstances_1043_);
lean_inc_ref_n(v_post_1040_, 2);
lean_inc_ref_n(v_pre_1039_, 2);
lean_inc_ref(v_fvars_1044_);
v___f_1060_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12___lam__0___boxed), 14, 7);
lean_closure_set(v___f_1060_, 0, v_fvars_1044_);
lean_closure_set(v___f_1060_, 1, v_pre_1039_);
lean_closure_set(v___f_1060_, 2, v_post_1040_);
lean_closure_set(v___f_1060_, 3, v___x_1057_);
lean_closure_set(v___f_1060_, 4, v___x_1058_);
lean_closure_set(v___f_1060_, 5, v___x_1059_);
lean_closure_set(v___f_1060_, 6, v_body_1055_);
v___x_1061_ = lean_expr_instantiate_rev(v_type_1053_, v_fvars_1044_);
lean_dec_ref(v_type_1053_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(v_pre_1039_, v_post_1040_, v_usedLetOnly_1041_, v_skipConstInApp_1042_, v_skipInstances_1043_, v___x_1061_, v_a_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_);
v___y_1062_ = _res.v0;
v___y_1063_ = _res.v1;
}
if (v___y_1063_ == 0)
{
lean_object* v___x_1064_; lean_object* v___y_1065_; uint8_t v___y_1066_; 
v___x_1064_ = lean_expr_instantiate_rev(v_value_1054_, v_fvars_1044_);
lean_dec_ref(v_fvars_1044_);
lean_dec_ref(v_value_1054_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(v_pre_1039_, v_post_1040_, v_usedLetOnly_1041_, v_skipConstInApp_1042_, v_skipInstances_1043_, v___x_1064_, v_a_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_);
v___y_1065_ = _res.v0;
v___y_1066_ = _res.v1;
}
if (v___y_1066_ == 0)
{
uint8_t v___x_1067_; 
v___x_1067_ = 0;
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12_spec__15___redArg(v_declName_1052_, v___y_1062_, v___y_1065_, v___f_1060_, v_nondep_1056_, v___x_1067_, v_a_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_);
}
else
{
lean_dec(v___y_1062_);
lean_dec_ref(v___f_1060_);
lean_dec(v_declName_1052_);
struct lean_results_1 _res = {v___y_1065_, v___y_1066_};
return _res;
}
}
else
{
lean_dec_ref(v___f_1060_);
lean_dec_ref(v_value_1054_);
lean_dec(v_declName_1052_);
lean_dec_ref(v_fvars_1044_);
lean_dec_ref(v_post_1040_);
lean_dec_ref(v_pre_1039_);
struct lean_results_1 _res = {v___y_1062_, v___y_1063_};
return _res;
}
}
else
{
lean_object* v___x_1070_; lean_object* v___y_1071_; uint8_t v___y_1072_; 
v___x_1070_ = lean_expr_instantiate_rev(v_e_1045_, v_fvars_1044_);
lean_dec_ref(v_e_1045_);
lean_inc_ref(v_post_1040_);
lean_inc_ref(v_pre_1039_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(v_pre_1039_, v_post_1040_, v_usedLetOnly_1041_, v_skipConstInApp_1042_, v_skipInstances_1043_, v___x_1070_, v_a_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_);
v___y_1071_ = _res.v0;
v___y_1072_ = _res.v1;
}
if (v___y_1072_ == 0)
{
uint8_t v___x_1073_; uint8_t v___x_1074_; lean_object* v___y_1075_; uint8_t v___y_1076_; 
v___x_1073_ = 0;
v___x_1074_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v_fvars_1044_, v___y_1071_, v_usedLetOnly_1041_, v___x_1073_, v___x_1074_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_);
v___y_1075_ = _res.v0;
v___y_1076_ = _res.v1;
}
lean_dec_ref(v_fvars_1044_);
if (v___y_1076_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__8(v_pre_1039_, v_post_1040_, v_usedLetOnly_1041_, v_skipConstInApp_1042_, v_skipInstances_1043_, v___y_1075_, v_a_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_);
}
else
{
lean_dec_ref(v_post_1040_);
lean_dec_ref(v_pre_1039_);
struct lean_results_1 _res = {v___y_1075_, v___y_1076_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_1044_);
lean_dec_ref(v_post_1040_);
lean_dec_ref(v_pre_1039_);
struct lean_results_1 _res = {v___y_1071_, v___y_1072_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__1(uint8_t v_skipInstances_1079_, lean_object* v_pre_1080_, lean_object* v_post_1081_, uint8_t v_usedLetOnly_1082_, uint8_t v_skipConstInApp_1083_, lean_object* v___x_1084_, lean_object* v_e_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_){
_start:
{
lean_object* v___y_1093_; lean_object* v_f_1094_; lean_object* v___y_1095_; lean_object* v___y_1116_; uint8_t v___y_1117_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_1084_, v___y_1089_, v___y_1090_);
v___y_1116_ = _res.v0;
v___y_1117_ = _res.v1;
}
if (v___y_1117_ == 0)
{
lean_object* v___x_1118_; 
lean_dec(v___y_1116_);
lean_inc_ref(v_pre_1080_);
lean_inc(v___y_1090_);
lean_inc_ref(v___y_1089_);
lean_inc(v___y_1088_);
lean_inc_ref(v___y_1087_);
lean_inc_ref(v_e_1085_);
v___x_1118_ = lean_apply_6(v_pre_1080_, v_e_1085_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, lean_box(0));
if (lean_ptr_tag(v___x_1118_) == 0)
{
lean_object* v_a_1119_; lean_object* v___y_1121_; lean_object* v___y_1122_; lean_object* v___y_1123_; lean_object* v_f_1127_; lean_object* v_args_1128_; lean_object* v___y_1129_; lean_object* v___y_1132_; 
v_a_1119_ = lean_ctor_get(v___x_1118_, 0);
lean_inc(v_a_1119_);
lean_dec_ref_known(v___x_1118_, 1);
switch(lean_obj_tag(v_a_1119_))
{
case 0:
{
lean_object* v_e_1174_; uint8_t v_tag_1175_; 
lean_dec_ref(v_e_1085_);
lean_dec_ref(v_post_1081_);
lean_dec_ref(v_pre_1080_);
v_e_1174_ = lean_ctor_get(v_a_1119_, 0);
lean_inc_ref(v_e_1174_);
lean_dec_ref_known(v_a_1119_, 1);
v_tag_1175_ = 0;
struct lean_results_1 _res = {v_e_1174_, v_tag_1175_};
return _res;
}
case 1:
{
lean_object* v_e_1176_; 
lean_dec_ref(v_e_1085_);
v_e_1176_ = lean_ctor_get(v_a_1119_, 0);
lean_inc_ref(v_e_1176_);
lean_dec_ref_known(v_a_1119_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(v_pre_1080_, v_post_1081_, v_usedLetOnly_1082_, v_skipConstInApp_1083_, v_skipInstances_1079_, v_e_1176_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
}
case 2:
{
lean_object* v_e_x3f_1179_; 
v_e_x3f_1179_ = lean_ctor_get(v_a_1119_, 0);
lean_inc(v_e_x3f_1179_);
lean_dec_ref_known(v_a_1119_, 1);
if (!lean_is_scalar(v_e_x3f_1179_))
{
lean_object* v_val_1180_; 
lean_dec_ref(v_e_1085_);
v_val_1180_ = lean_ctor_get(v_e_x3f_1179_, 0);
lean_inc(v_val_1180_);
lean_dec_ref_known(v_e_x3f_1179_, 1);
v___y_1132_ = v_val_1180_;
goto v___jp_1131_;
}
else
{
v___y_1132_ = v_e_1085_;
goto v___jp_1131_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1120_:
{
lean_object* v___y_1124_; uint8_t v___y_1125_; 
lean_inc_ref(v_post_1081_);
lean_inc_ref(v_pre_1080_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(v_pre_1080_, v_post_1081_, v_usedLetOnly_1082_, v_skipConstInApp_1083_, v_skipInstances_1079_, v___y_1122_, v___y_1121_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
v___y_1124_ = _res.v0;
v___y_1125_ = _res.v1;
}
if (v___y_1125_ == 0)
{
v___y_1093_ = v___y_1123_;
v_f_1094_ = v___y_1124_;
v___y_1095_ = v___y_1121_;
goto v___jp_1092_;
}
else
{
lean_dec_ref(v___y_1123_);
lean_dec_ref(v_post_1081_);
lean_dec_ref(v_pre_1080_);
struct lean_results_1 _res = {v___y_1124_, v___y_1125_};
return _res;
}
}
v___jp_1126_:
{
if (v_skipConstInApp_1083_ == 0)
{
v___y_1121_ = v___y_1129_;
v___y_1122_ = v_f_1127_;
v___y_1123_ = v_args_1128_;
goto v___jp_1120_;
}
else
{
uint8_t v___x_1130_; 
v___x_1130_ = l_Lean_Expr_isConst(v_f_1127_);
if (v___x_1130_ == 0)
{
v___y_1121_ = v___y_1129_;
v___y_1122_ = v_f_1127_;
v___y_1123_ = v_args_1128_;
goto v___jp_1120_;
}
else
{
v___y_1093_ = v_args_1128_;
v_f_1094_ = v_f_1127_;
v___y_1095_ = v___y_1129_;
goto v___jp_1092_;
}
}
}
v___jp_1131_:
{
switch(lean_ptr_tag(v___y_1132_))
{
case 7:
{
lean_object* v___x_1133_; 
v___x_1133_ = ((lean_object*)(l_Lean_Elab_WF_withAppN___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10(v_pre_1080_, v_post_1081_, v_usedLetOnly_1082_, v_skipConstInApp_1083_, v_skipInstances_1079_, v___x_1133_, v___y_1132_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
}
case 6:
{
lean_object* v___x_1136_; 
v___x_1136_ = ((lean_object*)(l_Lean_Elab_WF_withAppN___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__11(v_pre_1080_, v_post_1081_, v_usedLetOnly_1082_, v_skipConstInApp_1083_, v_skipInstances_1079_, v___x_1136_, v___y_1132_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
}
case 8:
{
lean_object* v___x_1139_; 
v___x_1139_ = ((lean_object*)(l_Lean_Elab_WF_withAppN___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12(v_pre_1080_, v_post_1081_, v_usedLetOnly_1082_, v_skipConstInApp_1083_, v_skipInstances_1079_, v___x_1139_, v___y_1132_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
}
case 5:
{
lean_object* v___x_1142_; uint8_t v___x_1143_; 
v___x_1142_ = l_Lean_Expr_getAppFn(v___y_1132_);
v___x_1143_ = l_Lean_Expr_isApp(v___y_1132_);
if (v___x_1143_ == 0)
{
lean_object* v___x_1144_; 
lean_dec_ref_known(v___y_1132_, 2);
v___x_1144_ = ((lean_object*)(l_Lean_Elab_WF_withAppN___closed__0));
v_f_1127_ = v___x_1142_;
v_args_1128_ = v___x_1144_;
v___y_1129_ = v___y_1086_;
goto v___jp_1126_;
}
else
{
lean_object* v___x_1145_; lean_object* v___x_1146_; 
v___x_1145_ = l_Lean_Expr_getAppNumArgs(v___y_1132_);
v___x_1146_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1145_, v___y_1132_);
lean_dec_ref_known(v___y_1132_, 2);
lean_dec(v___x_1145_);
v_f_1127_ = v___x_1142_;
v_args_1128_ = v___x_1146_;
v___y_1129_ = v___y_1086_;
goto v___jp_1126_;
}
}
case 10:
{
lean_object* v_data_1147_; lean_object* v_expr_1148_; lean_object* v___y_1149_; uint8_t v___y_1150_; 
v_data_1147_ = lean_ctor_get(v___y_1132_, 0);
v_expr_1148_ = lean_ctor_get(v___y_1132_, 1);
lean_inc_ref(v_expr_1148_);
lean_inc_ref(v_post_1081_);
lean_inc_ref(v_pre_1080_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(v_pre_1080_, v_post_1081_, v_usedLetOnly_1082_, v_skipConstInApp_1083_, v_skipInstances_1079_, v_expr_1148_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
v___y_1149_ = _res.v0;
v___y_1150_ = _res.v1;
}
if (v___y_1150_ == 0)
{
size_t v___x_1151_; size_t v___x_1152_; uint8_t v___x_1153_; 
v___x_1151_ = lean_ptr_addr(v_expr_1148_);
v___x_1152_ = lean_ptr_addr(v___y_1149_);
v___x_1153_ = lean_usize_dec_eq(v___x_1151_, v___x_1152_);
if (v___x_1153_ == 0)
{
lean_object* v___x_1154_; 
lean_inc(v_data_1147_);
lean_dec_ref_known(v___y_1132_, 2);
v___x_1154_ = l_Lean_Expr_mdata___override(v_data_1147_, v___y_1149_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__8(v_pre_1080_, v_post_1081_, v_usedLetOnly_1082_, v_skipConstInApp_1083_, v_skipInstances_1079_, v___x_1154_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
}
else
{
lean_dec(v___y_1149_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__8(v_pre_1080_, v_post_1081_, v_usedLetOnly_1082_, v_skipConstInApp_1083_, v_skipInstances_1079_, v___y_1132_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
}
}
else
{
lean_dec_ref_known(v___y_1132_, 2);
lean_dec_ref(v_post_1081_);
lean_dec_ref(v_pre_1080_);
struct lean_results_1 _res = {v___y_1149_, v___y_1150_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_1159_; lean_object* v_idx_1160_; lean_object* v_struct_1161_; lean_object* v___y_1162_; uint8_t v___y_1163_; 
v_typeName_1159_ = lean_ctor_get(v___y_1132_, 0);
v_idx_1160_ = lean_ctor_get(v___y_1132_, 1);
v_struct_1161_ = lean_ctor_get(v___y_1132_, 2);
lean_inc_ref(v_struct_1161_);
lean_inc_ref(v_post_1081_);
lean_inc_ref(v_pre_1080_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(v_pre_1080_, v_post_1081_, v_usedLetOnly_1082_, v_skipConstInApp_1083_, v_skipInstances_1079_, v_struct_1161_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
v___y_1162_ = _res.v0;
v___y_1163_ = _res.v1;
}
if (v___y_1163_ == 0)
{
size_t v___x_1164_; size_t v___x_1165_; uint8_t v___x_1166_; 
v___x_1164_ = lean_ptr_addr(v_struct_1161_);
v___x_1165_ = lean_ptr_addr(v___y_1162_);
v___x_1166_ = lean_usize_dec_eq(v___x_1164_, v___x_1165_);
if (v___x_1166_ == 0)
{
lean_object* v___x_1167_; 
lean_inc(v_idx_1160_);
lean_inc(v_typeName_1159_);
lean_dec_ref_known(v___y_1132_, 3);
v___x_1167_ = l_Lean_Expr_proj___override(v_typeName_1159_, v_idx_1160_, v___y_1162_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__8(v_pre_1080_, v_post_1081_, v_usedLetOnly_1082_, v_skipConstInApp_1083_, v_skipInstances_1079_, v___x_1167_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
}
else
{
lean_dec(v___y_1162_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__8(v_pre_1080_, v_post_1081_, v_usedLetOnly_1082_, v_skipConstInApp_1083_, v_skipInstances_1079_, v___y_1132_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
}
}
else
{
lean_dec_ref_known(v___y_1132_, 3);
lean_dec_ref(v_post_1081_);
lean_dec_ref(v_pre_1080_);
struct lean_results_1 _res = {v___y_1162_, v___y_1163_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__8(v_pre_1080_, v_post_1081_, v_usedLetOnly_1082_, v_skipConstInApp_1083_, v_skipInstances_1079_, v___y_1132_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
}
}
}
}
else
{
lean_object* v_a_1181_; uint8_t v_tag_1182_; 
lean_dec_ref(v_e_1085_);
lean_dec_ref(v_post_1081_);
lean_dec_ref(v_pre_1080_);
v_a_1181_ = lean_ctor_get(v___x_1118_, 0);
lean_inc(v_a_1181_);
lean_dec_ref_known(v___x_1118_, 1);
v_tag_1182_ = 1;
struct lean_results_1 _res = {v_a_1181_, v_tag_1182_};
return _res;
}
}
else
{
uint8_t v_tag_1183_; 
lean_dec_ref(v_e_1085_);
lean_dec_ref(v_post_1081_);
lean_dec_ref(v_pre_1080_);
v_tag_1183_ = 1;
struct lean_results_1 _res = {v___y_1116_, v_tag_1183_};
return _res;
}
v___jp_1092_:
{
if (v_skipInstances_1079_ == 0)
{
size_t v_sz_1096_; size_t v___x_1097_; lean_object* v___y_1098_; uint8_t v___y_1099_; 
v_sz_1096_ = lean_array_size(v___y_1093_);
v___x_1097_ = ((size_t)0ULL);
lean_inc_ref(v_post_1081_);
lean_inc_ref(v_pre_1080_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__7(v_pre_1080_, v_post_1081_, v_usedLetOnly_1082_, v_skipConstInApp_1083_, v_skipInstances_1079_, v_sz_1096_, v___x_1097_, v___y_1093_, v___y_1095_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
v___y_1098_ = _res.v0;
v___y_1099_ = _res.v1;
}
if (v___y_1099_ == 0)
{
lean_object* v___x_1100_; 
v___x_1100_ = l_Lean_mkAppN(v_f_1094_, v___y_1098_);
lean_dec(v___y_1098_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__8(v_pre_1080_, v_post_1081_, v_usedLetOnly_1082_, v_skipConstInApp_1083_, v_skipInstances_1079_, v___x_1100_, v___y_1095_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
}
else
{
uint8_t v_tag_1103_; 
lean_dec_ref(v_f_1094_);
lean_dec_ref(v_post_1081_);
lean_dec_ref(v_pre_1080_);
v_tag_1103_ = 1;
struct lean_results_1 _res = {v___y_1098_, v_tag_1103_};
return _res;
}
}
else
{
lean_object* v___x_1104_; lean_object* v___y_1105_; uint8_t v___y_1106_; 
v___x_1104_ = lean_array_get_size(v___y_1093_);
lean_inc_ref(v_f_1094_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v_f_1094_, v___x_1104_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
v___y_1105_ = _res.v0;
v___y_1106_ = _res.v1;
}
if (v___y_1106_ == 0)
{
lean_object* v_paramInfo_1107_; lean_object* v___x_1108_; lean_object* v___y_1109_; uint8_t v___y_1110_; 
v_paramInfo_1107_ = lean_ctor_get(v___y_1105_, 0);
lean_inc_ref(v_paramInfo_1107_);
lean_dec(v___y_1105_);
v___x_1108_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_post_1081_);
lean_inc_ref(v_pre_1080_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg(v___x_1104_, v_paramInfo_1107_, v_pre_1080_, v_post_1081_, v_usedLetOnly_1082_, v_skipConstInApp_1083_, v_skipInstances_1079_, v___x_1108_, v___y_1093_, v___y_1095_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
v___y_1109_ = _res.v0;
v___y_1110_ = _res.v1;
}
lean_dec_ref(v_paramInfo_1107_);
if (v___y_1110_ == 0)
{
lean_object* v___x_1111_; 
v___x_1111_ = l_Lean_mkAppN(v_f_1094_, v___y_1109_);
lean_dec(v___y_1109_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__8(v_pre_1080_, v_post_1081_, v_usedLetOnly_1082_, v_skipConstInApp_1083_, v_skipInstances_1079_, v___x_1111_, v___y_1095_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
}
else
{
uint8_t v_tag_1114_; 
lean_dec_ref(v_f_1094_);
lean_dec_ref(v_post_1081_);
lean_dec_ref(v_pre_1080_);
v_tag_1114_ = 1;
struct lean_results_1 _res = {v___y_1109_, v_tag_1114_};
return _res;
}
}
else
{
uint8_t v_tag_1115_; 
lean_dec_ref(v_f_1094_);
lean_dec_ref(v___y_1093_);
lean_dec_ref(v_post_1081_);
lean_dec_ref(v_pre_1080_);
v_tag_1115_ = 1;
struct lean_results_1 _res = {v___y_1105_, v_tag_1115_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__1___boxed(lean_object* v_skipInstances_1184_, lean_object* v_pre_1185_, lean_object* v_post_1186_, lean_object* v_usedLetOnly_1187_, lean_object* v_skipConstInApp_1188_, lean_object* v___x_1189_, lean_object* v_e_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_){
_start:
{
uint8_t v_skipInstances_boxed_1197_; uint8_t v_usedLetOnly_boxed_1198_; uint8_t v_skipConstInApp_boxed_1199_; lean_object* v_res_1200_; 
v_skipInstances_boxed_1197_ = lean_unbox(v_skipInstances_1184_);
v_usedLetOnly_boxed_1198_ = lean_unbox(v_usedLetOnly_1187_);
v_skipConstInApp_boxed_1199_ = lean_unbox(v_skipConstInApp_1188_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__1(v_skipInstances_boxed_1197_, v_pre_1185_, v_post_1186_, v_usedLetOnly_boxed_1198_, v_skipConstInApp_boxed_1199_, v___x_1189_, v_e_1190_, v___y_1191_, v___y_1192_, v___y_1193_, v___y_1194_, v___y_1195_);
v_res_1200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1200_, 0, _res.v0);
}
lean_dec(v___y_1195_);
lean_dec_ref(v___y_1194_);
lean_dec(v___y_1193_);
lean_dec_ref(v___y_1192_);
lean_dec(v___y_1191_);
return v_res_1200_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(lean_object* v_pre_1201_, lean_object* v_post_1202_, uint8_t v_usedLetOnly_1203_, uint8_t v_skipConstInApp_1204_, uint8_t v_skipInstances_1205_, lean_object* v_e_1206_, lean_object* v_a_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_){
_start:
{
lean_object* v___x_1213_; lean_object* v___y_1214_; uint8_t v___y_1215_; 
lean_inc(v_a_1207_);
v___x_1213_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1213_, 0, lean_box(0));
lean_closure_set(v___x_1213_, 1, lean_box(0));
lean_closure_set(v___x_1213_, 2, v_a_1207_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__0(lean_box(0), v___x_1213_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_);
v___y_1214_ = _res.v0;
v___y_1215_ = _res.v1;
}
if (v___y_1215_ == 0)
{
lean_object* v___x_1216_; 
v___x_1216_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6___redArg(v___y_1214_, v_e_1206_);
lean_dec(v___y_1214_);
if (!lean_is_scalar(v___x_1216_))
{
lean_object* v_val_1229_; uint8_t v_tag_1230_; 
lean_dec_ref(v_e_1206_);
lean_dec_ref(v_post_1202_);
lean_dec_ref(v_pre_1201_);
v_val_1229_ = lean_ctor_get(v___x_1216_, 0);
lean_inc(v_val_1229_);
lean_dec_ref_known(v___x_1216_, 1);
v_tag_1230_ = 0;
struct lean_results_1 _res = {v_val_1229_, v_tag_1230_};
return _res;
}
else
{
lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___f_1221_; lean_object* v___y_1222_; uint8_t v___y_1223_; 
v___x_1217_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___closed__0));
v___x_1218_ = lean_box(v_skipInstances_1205_);
v___x_1219_ = lean_box(v_usedLetOnly_1203_);
v___x_1220_ = lean_box(v_skipConstInApp_1204_);
lean_inc_ref(v_e_1206_);
v___f_1221_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__1___boxed), 13, 7);
lean_closure_set(v___f_1221_, 0, v___x_1218_);
lean_closure_set(v___f_1221_, 1, v_pre_1201_);
lean_closure_set(v___f_1221_, 2, v_post_1202_);
lean_closure_set(v___f_1221_, 3, v___x_1219_);
lean_closure_set(v___f_1221_, 4, v___x_1220_);
lean_closure_set(v___f_1221_, 5, v___x_1217_);
lean_closure_set(v___f_1221_, 6, v_e_1206_);
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13___redArg(v___f_1221_, v_a_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_);
v___y_1222_ = _res.v0;
v___y_1223_ = _res.v1;
}
if (v___y_1223_ == 0)
{
lean_object* v___f_1224_; lean_object* v___y_1225_; uint8_t v___y_1226_; 
lean_inc(v___y_1222_);
lean_inc(v_a_1207_);
v___f_1224_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__2___boxed), 4, 3);
lean_closure_set(v___f_1224_, 0, v_a_1207_);
lean_closure_set(v___f_1224_, 1, v_e_1206_);
lean_closure_set(v___f_1224_, 2, v___y_1222_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___lam__0(lean_box(0), v___f_1224_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_);
v___y_1225_ = _res.v0;
v___y_1226_ = _res.v1;
}
if (v___y_1226_ == 0)
{
uint8_t v_tag_1227_; 
lean_dec(v___y_1225_);
v_tag_1227_ = 0;
struct lean_results_1 _res = {v___y_1222_, v_tag_1227_};
return _res;
}
else
{
uint8_t v_tag_1228_; 
lean_dec(v___y_1222_);
v_tag_1228_ = 1;
struct lean_results_1 _res = {v___y_1225_, v_tag_1228_};
return _res;
}
}
else
{
lean_dec_ref(v_e_1206_);
struct lean_results_1 _res = {v___y_1222_, v___y_1223_};
return _res;
}
}
}
else
{
uint8_t v_tag_1231_; 
lean_dec_ref(v_e_1206_);
lean_dec_ref(v_post_1202_);
lean_dec_ref(v_pre_1201_);
v_tag_1231_ = 1;
struct lean_results_1 _res = {v___y_1214_, v_tag_1231_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10(lean_object* v_pre_1232_, lean_object* v_post_1233_, uint8_t v_usedLetOnly_1234_, uint8_t v_skipConstInApp_1235_, uint8_t v_skipInstances_1236_, lean_object* v_fvars_1237_, lean_object* v_e_1238_, lean_object* v_a_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_){
_start:
{
if (lean_ptr_tag(v_e_1238_) == 7)
{
lean_object* v_binderName_1245_; lean_object* v_binderType_1246_; lean_object* v_body_1247_; uint8_t v_binderInfo_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___f_1252_; lean_object* v___x_1253_; lean_object* v___y_1254_; uint8_t v___y_1255_; 
v_binderName_1245_ = lean_ctor_get(v_e_1238_, 0);
lean_inc(v_binderName_1245_);
v_binderType_1246_ = lean_ctor_get(v_e_1238_, 1);
lean_inc_ref(v_binderType_1246_);
v_body_1247_ = lean_ctor_get(v_e_1238_, 2);
lean_inc_ref(v_body_1247_);
v_binderInfo_1248_ = lean_ctor_get_uint8(v_e_1238_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1238_, 3);
v___x_1249_ = lean_box(v_usedLetOnly_1234_);
v___x_1250_ = lean_box(v_skipConstInApp_1235_);
v___x_1251_ = lean_box(v_skipInstances_1236_);
lean_inc_ref(v_post_1233_);
lean_inc_ref(v_pre_1232_);
lean_inc_ref(v_fvars_1237_);
v___f_1252_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10___lam__0___boxed), 14, 7);
lean_closure_set(v___f_1252_, 0, v_fvars_1237_);
lean_closure_set(v___f_1252_, 1, v_pre_1232_);
lean_closure_set(v___f_1252_, 2, v_post_1233_);
lean_closure_set(v___f_1252_, 3, v___x_1249_);
lean_closure_set(v___f_1252_, 4, v___x_1250_);
lean_closure_set(v___f_1252_, 5, v___x_1251_);
lean_closure_set(v___f_1252_, 6, v_body_1247_);
v___x_1253_ = lean_expr_instantiate_rev(v_binderType_1246_, v_fvars_1237_);
lean_dec_ref(v_fvars_1237_);
lean_dec_ref(v_binderType_1246_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(v_pre_1232_, v_post_1233_, v_usedLetOnly_1234_, v_skipConstInApp_1235_, v_skipInstances_1236_, v___x_1253_, v_a_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_);
v___y_1254_ = _res.v0;
v___y_1255_ = _res.v1;
}
if (v___y_1255_ == 0)
{
uint8_t v___x_1256_; 
v___x_1256_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___redArg(v_binderName_1245_, v_binderInfo_1248_, v___y_1254_, v___f_1252_, v___x_1256_, v_a_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_);
}
else
{
lean_dec_ref(v___f_1252_);
lean_dec(v_binderName_1245_);
struct lean_results_1 _res = {v___y_1254_, v___y_1255_};
return _res;
}
}
else
{
lean_object* v___x_1259_; lean_object* v___y_1260_; uint8_t v___y_1261_; 
v___x_1259_ = lean_expr_instantiate_rev(v_e_1238_, v_fvars_1237_);
lean_dec_ref(v_e_1238_);
lean_inc_ref(v_post_1233_);
lean_inc_ref(v_pre_1232_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(v_pre_1232_, v_post_1233_, v_usedLetOnly_1234_, v_skipConstInApp_1235_, v_skipInstances_1236_, v___x_1259_, v_a_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_);
v___y_1260_ = _res.v0;
v___y_1261_ = _res.v1;
}
if (v___y_1261_ == 0)
{
uint8_t v___x_1262_; uint8_t v___x_1263_; uint8_t v___x_1264_; lean_object* v___y_1265_; uint8_t v___y_1266_; 
v___x_1262_ = 0;
v___x_1263_ = 1;
v___x_1264_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_fvars_1237_, v___y_1260_, v___x_1262_, v_usedLetOnly_1234_, v___x_1263_, v___x_1264_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_);
v___y_1265_ = _res.v0;
v___y_1266_ = _res.v1;
}
lean_dec_ref(v_fvars_1237_);
if (v___y_1266_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__8(v_pre_1232_, v_post_1233_, v_usedLetOnly_1234_, v_skipConstInApp_1235_, v_skipInstances_1236_, v___y_1265_, v_a_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_);
}
else
{
lean_dec_ref(v_post_1233_);
lean_dec_ref(v_pre_1232_);
struct lean_results_1 _res = {v___y_1265_, v___y_1266_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_1237_);
lean_dec_ref(v_post_1233_);
lean_dec_ref(v_pre_1232_);
struct lean_results_1 _res = {v___y_1260_, v___y_1261_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10___lam__0(lean_object* v_fvars_1269_, lean_object* v_pre_1270_, lean_object* v_post_1271_, uint8_t v_usedLetOnly_1272_, uint8_t v_skipConstInApp_1273_, uint8_t v_skipInstances_1274_, lean_object* v_body_1275_, lean_object* v_x_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_){
_start:
{
lean_object* v___x_1283_; 
v___x_1283_ = lean_array_push(v_fvars_1269_, v_x_1276_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10(v_pre_1270_, v_post_1271_, v_usedLetOnly_1272_, v_skipConstInApp_1273_, v_skipInstances_1274_, v___x_1283_, v_body_1275_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__8___boxed(lean_object* v_pre_1286_, lean_object* v_post_1287_, lean_object* v_usedLetOnly_1288_, lean_object* v_skipConstInApp_1289_, lean_object* v_skipInstances_1290_, lean_object* v_e_1291_, lean_object* v_a_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_){
_start:
{
uint8_t v_usedLetOnly_boxed_1298_; uint8_t v_skipConstInApp_boxed_1299_; uint8_t v_skipInstances_boxed_1300_; lean_object* v_res_1301_; 
v_usedLetOnly_boxed_1298_ = lean_unbox(v_usedLetOnly_1288_);
v_skipConstInApp_boxed_1299_ = lean_unbox(v_skipConstInApp_1289_);
v_skipInstances_boxed_1300_ = lean_unbox(v_skipInstances_1290_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__8(v_pre_1286_, v_post_1287_, v_usedLetOnly_boxed_1298_, v_skipConstInApp_boxed_1299_, v_skipInstances_boxed_1300_, v_e_1291_, v_a_1292_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_);
v_res_1301_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1301_, 0, _res.v0);
}
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1295_);
lean_dec(v___y_1294_);
lean_dec_ref(v___y_1293_);
lean_dec(v_a_1292_);
return v_res_1301_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__7___boxed(lean_object* v_pre_1302_, lean_object* v_post_1303_, lean_object* v_usedLetOnly_1304_, lean_object* v_skipConstInApp_1305_, lean_object* v_skipInstances_1306_, lean_object* v_sz_1307_, lean_object* v_i_1308_, lean_object* v_bs_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_){
_start:
{
uint8_t v_usedLetOnly_boxed_1316_; uint8_t v_skipConstInApp_boxed_1317_; uint8_t v_skipInstances_boxed_1318_; size_t v_sz_boxed_1319_; size_t v_i_boxed_1320_; lean_object* v_res_1321_; 
v_usedLetOnly_boxed_1316_ = lean_unbox(v_usedLetOnly_1304_);
v_skipConstInApp_boxed_1317_ = lean_unbox(v_skipConstInApp_1305_);
v_skipInstances_boxed_1318_ = lean_unbox(v_skipInstances_1306_);
v_sz_boxed_1319_ = lean_unbox_usize(v_sz_1307_);
lean_dec(v_sz_1307_);
v_i_boxed_1320_ = lean_unbox_usize(v_i_1308_);
lean_dec(v_i_1308_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__7(v_pre_1302_, v_post_1303_, v_usedLetOnly_boxed_1316_, v_skipConstInApp_boxed_1317_, v_skipInstances_boxed_1318_, v_sz_boxed_1319_, v_i_boxed_1320_, v_bs_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_);
v_res_1321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1321_, 0, _res.v0);
}
lean_dec(v___y_1314_);
lean_dec_ref(v___y_1313_);
lean_dec(v___y_1312_);
lean_dec_ref(v___y_1311_);
lean_dec(v___y_1310_);
return v_res_1321_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4___boxed(lean_object* v_pre_1322_, lean_object* v_post_1323_, lean_object* v_usedLetOnly_1324_, lean_object* v_skipConstInApp_1325_, lean_object* v_skipInstances_1326_, lean_object* v_e_1327_, lean_object* v_a_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_){
_start:
{
uint8_t v_usedLetOnly_boxed_1334_; uint8_t v_skipConstInApp_boxed_1335_; uint8_t v_skipInstances_boxed_1336_; lean_object* v_res_1337_; 
v_usedLetOnly_boxed_1334_ = lean_unbox(v_usedLetOnly_1324_);
v_skipConstInApp_boxed_1335_ = lean_unbox(v_skipConstInApp_1325_);
v_skipInstances_boxed_1336_ = lean_unbox(v_skipInstances_1326_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(v_pre_1322_, v_post_1323_, v_usedLetOnly_boxed_1334_, v_skipConstInApp_boxed_1335_, v_skipInstances_boxed_1336_, v_e_1327_, v_a_1328_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_);
v_res_1337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1337_, 0, _res.v0);
}
lean_dec(v___y_1332_);
lean_dec_ref(v___y_1331_);
lean_dec(v___y_1330_);
lean_dec_ref(v___y_1329_);
lean_dec(v_a_1328_);
return v_res_1337_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10___boxed(lean_object* v_pre_1338_, lean_object* v_post_1339_, lean_object* v_usedLetOnly_1340_, lean_object* v_skipConstInApp_1341_, lean_object* v_skipInstances_1342_, lean_object* v_fvars_1343_, lean_object* v_e_1344_, lean_object* v_a_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_){
_start:
{
uint8_t v_usedLetOnly_boxed_1351_; uint8_t v_skipConstInApp_boxed_1352_; uint8_t v_skipInstances_boxed_1353_; lean_object* v_res_1354_; 
v_usedLetOnly_boxed_1351_ = lean_unbox(v_usedLetOnly_1340_);
v_skipConstInApp_boxed_1352_ = lean_unbox(v_skipConstInApp_1341_);
v_skipInstances_boxed_1353_ = lean_unbox(v_skipInstances_1342_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10(v_pre_1338_, v_post_1339_, v_usedLetOnly_boxed_1351_, v_skipConstInApp_boxed_1352_, v_skipInstances_boxed_1353_, v_fvars_1343_, v_e_1344_, v_a_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_);
v_res_1354_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1354_, 0, _res.v0);
}
lean_dec(v___y_1349_);
lean_dec_ref(v___y_1348_);
lean_dec(v___y_1347_);
lean_dec_ref(v___y_1346_);
lean_dec(v_a_1345_);
return v_res_1354_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__11___boxed(lean_object* v_pre_1355_, lean_object* v_post_1356_, lean_object* v_usedLetOnly_1357_, lean_object* v_skipConstInApp_1358_, lean_object* v_skipInstances_1359_, lean_object* v_fvars_1360_, lean_object* v_e_1361_, lean_object* v_a_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_){
_start:
{
uint8_t v_usedLetOnly_boxed_1368_; uint8_t v_skipConstInApp_boxed_1369_; uint8_t v_skipInstances_boxed_1370_; lean_object* v_res_1371_; 
v_usedLetOnly_boxed_1368_ = lean_unbox(v_usedLetOnly_1357_);
v_skipConstInApp_boxed_1369_ = lean_unbox(v_skipConstInApp_1358_);
v_skipInstances_boxed_1370_ = lean_unbox(v_skipInstances_1359_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__11(v_pre_1355_, v_post_1356_, v_usedLetOnly_boxed_1368_, v_skipConstInApp_boxed_1369_, v_skipInstances_boxed_1370_, v_fvars_1360_, v_e_1361_, v_a_1362_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_);
v_res_1371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1371_, 0, _res.v0);
}
lean_dec(v___y_1366_);
lean_dec_ref(v___y_1365_);
lean_dec(v___y_1364_);
lean_dec_ref(v___y_1363_);
lean_dec(v_a_1362_);
return v_res_1371_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12___boxed(lean_object* v_pre_1372_, lean_object* v_post_1373_, lean_object* v_usedLetOnly_1374_, lean_object* v_skipConstInApp_1375_, lean_object* v_skipInstances_1376_, lean_object* v_fvars_1377_, lean_object* v_e_1378_, lean_object* v_a_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_){
_start:
{
uint8_t v_usedLetOnly_boxed_1385_; uint8_t v_skipConstInApp_boxed_1386_; uint8_t v_skipInstances_boxed_1387_; lean_object* v_res_1388_; 
v_usedLetOnly_boxed_1385_ = lean_unbox(v_usedLetOnly_1374_);
v_skipConstInApp_boxed_1386_ = lean_unbox(v_skipConstInApp_1375_);
v_skipInstances_boxed_1387_ = lean_unbox(v_skipInstances_1376_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12(v_pre_1372_, v_post_1373_, v_usedLetOnly_boxed_1385_, v_skipConstInApp_boxed_1386_, v_skipInstances_boxed_1387_, v_fvars_1377_, v_e_1378_, v_a_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_);
v_res_1388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1388_, 0, _res.v0);
}
lean_dec(v___y_1383_);
lean_dec_ref(v___y_1382_);
lean_dec(v___y_1381_);
lean_dec_ref(v___y_1380_);
lean_dec(v_a_1379_);
return v_res_1388_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg___boxed(lean_object* v_upperBound_1389_, lean_object* v___x_1390_, lean_object* v_pre_1391_, lean_object* v_post_1392_, lean_object* v_usedLetOnly_1393_, lean_object* v_skipConstInApp_1394_, lean_object* v_skipInstances_1395_, lean_object* v_a_1396_, lean_object* v_b_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_){
_start:
{
uint8_t v_usedLetOnly_boxed_1404_; uint8_t v_skipConstInApp_boxed_1405_; uint8_t v_skipInstances_boxed_1406_; lean_object* v_res_1407_; 
v_usedLetOnly_boxed_1404_ = lean_unbox(v_usedLetOnly_1393_);
v_skipConstInApp_boxed_1405_ = lean_unbox(v_skipConstInApp_1394_);
v_skipInstances_boxed_1406_ = lean_unbox(v_skipInstances_1395_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg(v_upperBound_1389_, v___x_1390_, v_pre_1391_, v_post_1392_, v_usedLetOnly_boxed_1404_, v_skipConstInApp_boxed_1405_, v_skipInstances_boxed_1406_, v_a_1396_, v_b_1397_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_);
v_res_1407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1407_, 0, _res.v0);
}
lean_dec(v___y_1402_);
lean_dec_ref(v___y_1401_);
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
lean_dec(v___y_1398_);
lean_dec_ref(v___x_1390_);
lean_dec(v_upperBound_1389_);
return v_res_1407_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__0(void){
_start:
{
lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1408_ = lean_box(0);
v___x_1409_ = lean_unsigned_to_nat(16u);
v___x_1410_ = lean_mk_array(v___x_1409_, v___x_1408_);
return v___x_1410_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__1(void){
_start:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; 
v___x_1411_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__0, &l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__0_once, _init_l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__0);
v___x_1412_ = lean_unsigned_to_nat(0u);
v___x_1413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1413_, 0, v___x_1412_);
lean_ctor_set(v___x_1413_, 1, v___x_1411_);
return v___x_1413_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__2(void){
_start:
{
lean_object* v___x_1414_; lean_object* v___x_1415_; 
v___x_1414_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__1, &l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__1_once, _init_l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__1);
v___x_1415_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1415_, 0, lean_box(0));
lean_closure_set(v___x_1415_, 1, lean_box(0));
lean_closure_set(v___x_1415_, 2, v___x_1414_);
return v___x_1415_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3(lean_object* v_input_1416_, lean_object* v_pre_1417_, lean_object* v_post_1418_, uint8_t v_usedLetOnly_1419_, uint8_t v_skipConstInApp_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_){
_start:
{
uint8_t v___x_1426_; lean_object* v___x_1427_; lean_object* v___y_1428_; uint8_t v___y_1429_; lean_object* v___y_1430_; uint8_t v___y_1431_; 
v___x_1426_ = 0;
v___x_1427_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__2, &l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__2_once, _init_l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___closed__2);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___lam__0(lean_box(0), v___x_1427_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_);
v___y_1428_ = _res.v0;
v___y_1429_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4(v_pre_1417_, v_post_1418_, v_usedLetOnly_1419_, v_skipConstInApp_1420_, v___x_1426_, v_input_1416_, v___y_1428_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_);
v___y_1430_ = _res.v0;
v___y_1431_ = _res.v1;
}
if (v___y_1431_ == 0)
{
lean_object* v___x_1432_; lean_object* v___y_1433_; uint8_t v___y_1434_; uint8_t v_tag_1435_; 
v___x_1432_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1432_, 0, lean_box(0));
lean_closure_set(v___x_1432_, 1, lean_box(0));
lean_closure_set(v___x_1432_, 2, v___y_1428_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___lam__0(lean_box(0), v___x_1432_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_);
v___y_1433_ = _res.v0;
v___y_1434_ = _res.v1;
}
lean_dec(v___y_1433_);
v_tag_1435_ = 0;
struct lean_results_1 _res = {v___y_1430_, v_tag_1435_};
return _res;
}
else
{
lean_dec(v___y_1428_);
struct lean_results_1 _res = {v___y_1430_, v___y_1431_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3___boxed(lean_object* v_input_1436_, lean_object* v_pre_1437_, lean_object* v_post_1438_, lean_object* v_usedLetOnly_1439_, lean_object* v_skipConstInApp_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_){
_start:
{
uint8_t v_usedLetOnly_boxed_1446_; uint8_t v_skipConstInApp_boxed_1447_; lean_object* v_res_1448_; 
v_usedLetOnly_boxed_1446_ = lean_unbox(v_usedLetOnly_1439_);
v_skipConstInApp_boxed_1447_ = lean_unbox(v_skipConstInApp_1440_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3(v_input_1436_, v_pre_1437_, v_post_1438_, v_usedLetOnly_boxed_1446_, v_skipConstInApp_boxed_1447_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_);
v_res_1448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1448_, 0, _res.v0);
}
lean_dec(v___y_1444_);
lean_dec_ref(v___y_1443_);
lean_dec(v___y_1442_);
lean_dec_ref(v___y_1441_);
return v_res_1448_;
}
}
static lean_object* _init_l_Lean_Elab_WF_packCalls___closed__1(void){
_start:
{
lean_object* v___x_1450_; 
v___x_1450_ = l_Array_instInhabited___redArg();
return v___x_1450_;
}
}
static lean_object* _init_l_Lean_Elab_WF_packCalls___closed__3(void){
_start:
{
lean_object* v___x_1452_; lean_object* v___x_1453_; 
v___x_1452_ = ((lean_object*)(l_Lean_Elab_WF_packCalls___closed__2));
v___x_1453_ = l_Lean_stringToMessageData(v___x_1452_);
return v___x_1453_;
}
}
static lean_object* _init_l_Lean_Elab_WF_packCalls___closed__5(void){
_start:
{
lean_object* v___x_1455_; lean_object* v___x_1456_; 
v___x_1455_ = ((lean_object*)(l_Lean_Elab_WF_packCalls___closed__4));
v___x_1456_ = l_Lean_stringToMessageData(v___x_1455_);
return v___x_1456_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_packCalls(lean_object* v_fixedParamPerms_1457_, lean_object* v_argsPacker_1458_, lean_object* v_funNames_1459_, lean_object* v_newF_1460_, lean_object* v_e_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_){
_start:
{
lean_object* v___f_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; 
v___f_1467_ = ((lean_object*)(l_Lean_Elab_WF_packCalls___closed__0));
v___x_1468_ = lean_obj_once(&l_Lean_Elab_WF_packCalls___closed__1, &l_Lean_Elab_WF_packCalls___closed__1_once, _init_l_Lean_Elab_WF_packCalls___closed__1);
lean_inc_ref(v_newF_1460_);
v___x_1469_ = lean_infer_type(v_newF_1460_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_);
if (lean_ptr_tag(v___x_1469_) == 0)
{
lean_object* v_a_1470_; lean_object* v___y_1472_; lean_object* v___y_1473_; lean_object* v___y_1474_; lean_object* v___y_1475_; uint8_t v___x_1482_; 
v_a_1470_ = lean_ctor_get(v___x_1469_, 0);
lean_inc(v_a_1470_);
lean_dec_ref_known(v___x_1469_, 1);
v___x_1482_ = l_Lean_Expr_isForall(v_a_1470_);
if (v___x_1482_ == 0)
{
lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___y_1490_; uint8_t v___y_1491_; uint8_t v_tag_1492_; 
lean_dec_ref(v_e_1461_);
lean_dec_ref(v_funNames_1459_);
lean_dec_ref(v_argsPacker_1458_);
lean_dec_ref(v_fixedParamPerms_1457_);
v___x_1483_ = lean_obj_once(&l_Lean_Elab_WF_packCalls___closed__3, &l_Lean_Elab_WF_packCalls___closed__3_once, _init_l_Lean_Elab_WF_packCalls___closed__3);
v___x_1484_ = l_Lean_MessageData_ofExpr(v_newF_1460_);
v___x_1485_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1483_);
lean_ctor_set(v___x_1485_, 1, v___x_1484_);
v___x_1486_ = lean_obj_once(&l_Lean_Elab_WF_packCalls___closed__5, &l_Lean_Elab_WF_packCalls___closed__5_once, _init_l_Lean_Elab_WF_packCalls___closed__5);
v___x_1487_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1487_, 0, v___x_1485_);
lean_ctor_set(v___x_1487_, 1, v___x_1486_);
v___x_1488_ = l_Lean_MessageData_ofExpr(v_a_1470_);
v___x_1489_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1489_, 0, v___x_1487_);
lean_ctor_set(v___x_1489_, 1, v___x_1488_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0___redArg(v___x_1489_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_);
v___y_1490_ = _res.v0;
v___y_1491_ = _res.v1;
}
v_tag_1492_ = 1;
struct lean_results_1 _res = {v___y_1490_, v_tag_1492_};
return _res;
}
else
{
v___y_1472_ = v_a_1462_;
v___y_1473_ = v_a_1463_;
v___y_1474_ = v_a_1464_;
v___y_1475_ = v_a_1465_;
goto v___jp_1471_;
}
v___jp_1471_:
{
lean_object* v___x_1476_; lean_object* v___f_1477_; uint8_t v___x_1478_; uint8_t v___x_1479_; 
v___x_1476_ = l_Lean_Expr_bindingDomain_x21(v_a_1470_);
lean_dec(v_a_1470_);
v___f_1477_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_packCalls___lam__2___boxed), 12, 6);
lean_closure_set(v___f_1477_, 0, v_funNames_1459_);
lean_closure_set(v___f_1477_, 1, v_fixedParamPerms_1457_);
lean_closure_set(v___f_1477_, 2, v___x_1468_);
lean_closure_set(v___f_1477_, 3, v_argsPacker_1458_);
lean_closure_set(v___f_1477_, 4, v___x_1476_);
lean_closure_set(v___f_1477_, 5, v_newF_1460_);
v___x_1478_ = 0;
v___x_1479_ = 1;
return l_Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3(v_e_1461_, v___f_1467_, v___f_1477_, v___x_1478_, v___x_1479_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
}
}
else
{
lean_dec_ref(v_e_1461_);
lean_dec_ref(v_newF_1460_);
lean_dec_ref(v_funNames_1459_);
lean_dec_ref(v_argsPacker_1458_);
lean_dec_ref(v_fixedParamPerms_1457_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1469_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1469_);
lean_dec_ref(v___x_1469_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_packCalls___boxed(lean_object* v_fixedParamPerms_1493_, lean_object* v_argsPacker_1494_, lean_object* v_funNames_1495_, lean_object* v_newF_1496_, lean_object* v_e_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_){
_start:
{
lean_object* v_res_1503_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_packCalls(v_fixedParamPerms_1493_, v_argsPacker_1494_, v_funNames_1495_, v_newF_1496_, v_e_1497_, v_a_1498_, v_a_1499_, v_a_1500_, v_a_1501_);
v_res_1503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1503_, 0, _res.v0);
}
lean_dec(v_a_1501_);
lean_dec_ref(v_a_1500_);
lean_dec(v_a_1499_);
lean_dec_ref(v_a_1498_);
return v_res_1503_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_1504_, lean_object* v_m_1505_, lean_object* v_a_1506_){
_start:
{
lean_object* v___x_1507_; 
v___x_1507_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6___redArg(v_m_1505_, v_a_1506_);
return v___x_1507_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6___boxed(lean_object* v_00_u03b2_1508_, lean_object* v_m_1509_, lean_object* v_a_1510_){
_start:
{
lean_object* v_res_1511_; 
v_res_1511_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6(v_00_u03b2_1508_, v_m_1509_, v_a_1510_);
lean_dec_ref(v_a_1510_);
lean_dec_ref(v_m_1509_);
return v_res_1511_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9(lean_object* v_upperBound_1512_, lean_object* v___x_1513_, lean_object* v_pre_1514_, lean_object* v_post_1515_, uint8_t v_usedLetOnly_1516_, uint8_t v_skipConstInApp_1517_, uint8_t v_skipInstances_1518_, lean_object* v___x_1519_, lean_object* v_inst_1520_, lean_object* v_R_1521_, lean_object* v_a_1522_, lean_object* v_b_1523_, lean_object* v_c_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___redArg(v_upperBound_1512_, v___x_1513_, v_pre_1514_, v_post_1515_, v_usedLetOnly_1516_, v_skipConstInApp_1517_, v_skipInstances_1518_, v_a_1522_, v_b_1523_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_, v___y_1529_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9___boxed(lean_object** _args){
lean_object* v_upperBound_1533_ = _args[0];
lean_object* v___x_1534_ = _args[1];
lean_object* v_pre_1535_ = _args[2];
lean_object* v_post_1536_ = _args[3];
lean_object* v_usedLetOnly_1537_ = _args[4];
lean_object* v_skipConstInApp_1538_ = _args[5];
lean_object* v_skipInstances_1539_ = _args[6];
lean_object* v___x_1540_ = _args[7];
lean_object* v_inst_1541_ = _args[8];
lean_object* v_R_1542_ = _args[9];
lean_object* v_a_1543_ = _args[10];
lean_object* v_b_1544_ = _args[11];
lean_object* v_c_1545_ = _args[12];
lean_object* v___y_1546_ = _args[13];
lean_object* v___y_1547_ = _args[14];
lean_object* v___y_1548_ = _args[15];
lean_object* v___y_1549_ = _args[16];
lean_object* v___y_1550_ = _args[17];
lean_object* v___y_1551_ = _args[18];
_start:
{
uint8_t v_usedLetOnly_boxed_1552_; uint8_t v_skipConstInApp_boxed_1553_; uint8_t v_skipInstances_boxed_1554_; lean_object* v_res_1555_; 
v_usedLetOnly_boxed_1552_ = lean_unbox(v_usedLetOnly_1537_);
v_skipConstInApp_boxed_1553_ = lean_unbox(v_skipConstInApp_1538_);
v_skipInstances_boxed_1554_ = lean_unbox(v_skipInstances_1539_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__9(v_upperBound_1533_, v___x_1534_, v_pre_1535_, v_post_1536_, v_usedLetOnly_boxed_1552_, v_skipConstInApp_boxed_1553_, v_skipInstances_boxed_1554_, v___x_1540_, v_inst_1541_, v_R_1542_, v_a_1543_, v_b_1544_, v_c_1545_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_);
v_res_1555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1555_, 0, _res.v0);
}
lean_dec(v___y_1550_);
lean_dec_ref(v___y_1549_);
lean_dec(v___y_1548_);
lean_dec_ref(v___y_1547_);
lean_dec(v___y_1546_);
lean_dec(v___x_1540_);
lean_dec_ref(v___x_1534_);
lean_dec(v_upperBound_1533_);
return v_res_1555_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12(lean_object* v_00_u03b1_1556_, lean_object* v_name_1557_, uint8_t v_bi_1558_, lean_object* v_type_1559_, lean_object* v_k_1560_, uint8_t v_kind_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___redArg(v_name_1557_, v_bi_1558_, v_type_1559_, v_k_1560_, v_kind_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_, v___y_1566_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12___boxed(lean_object* v_00_u03b1_1570_, lean_object* v_name_1571_, lean_object* v_bi_1572_, lean_object* v_type_1573_, lean_object* v_k_1574_, lean_object* v_kind_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_){
_start:
{
uint8_t v_bi_boxed_1582_; uint8_t v_kind_boxed_1583_; lean_object* v_res_1584_; 
v_bi_boxed_1582_ = lean_unbox(v_bi_1572_);
v_kind_boxed_1583_ = lean_unbox(v_kind_1575_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__10_spec__12(v_00_u03b1_1570_, v_name_1571_, v_bi_boxed_1582_, v_type_1573_, v_k_1574_, v_kind_boxed_1583_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_);
v_res_1584_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1584_, 0, _res.v0);
}
lean_dec(v___y_1580_);
lean_dec_ref(v___y_1579_);
lean_dec(v___y_1578_);
lean_dec_ref(v___y_1577_);
lean_dec(v___y_1576_);
return v_res_1584_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12_spec__15(lean_object* v_00_u03b1_1585_, lean_object* v_name_1586_, lean_object* v_type_1587_, lean_object* v_val_1588_, lean_object* v_k_1589_, uint8_t v_nondep_1590_, uint8_t v_kind_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12_spec__15___redArg(v_name_1586_, v_type_1587_, v_val_1588_, v_k_1589_, v_nondep_1590_, v_kind_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12_spec__15___boxed(lean_object* v_00_u03b1_1600_, lean_object* v_name_1601_, lean_object* v_type_1602_, lean_object* v_val_1603_, lean_object* v_k_1604_, lean_object* v_nondep_1605_, lean_object* v_kind_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_){
_start:
{
uint8_t v_nondep_boxed_1613_; uint8_t v_kind_boxed_1614_; lean_object* v_res_1615_; 
v_nondep_boxed_1613_ = lean_unbox(v_nondep_1605_);
v_kind_boxed_1614_ = lean_unbox(v_kind_1606_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__12_spec__15(v_00_u03b1_1600_, v_name_1601_, v_type_1602_, v_val_1603_, v_k_1604_, v_nondep_boxed_1613_, v_kind_boxed_1614_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_);
v_res_1615_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1615_, 0, _res.v0);
}
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
lean_dec(v___y_1607_);
return v_res_1615_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17(lean_object* v_00_u03b1_1616_, lean_object* v_ref_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___redArg(v_ref_1617_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17___boxed(lean_object* v_00_u03b1_1625_, lean_object* v_ref_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_){
_start:
{
lean_object* v_res_1632_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13_spec__17(v_00_u03b1_1625_, v_ref_1626_, v___y_1627_, v___y_1628_, v___y_1629_, v___y_1630_);
v_res_1632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1632_, 0, _res.v0);
}
lean_dec(v___y_1630_);
lean_dec_ref(v___y_1629_);
lean_dec(v___y_1628_);
lean_dec_ref(v___y_1627_);
return v_res_1632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13(lean_object* v_00_u03b1_1633_, lean_object* v_x_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_){
_start:
{
return l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13___redArg(v_x_1634_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13___boxed(lean_object* v_00_u03b1_1643_, lean_object* v_x_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_){
_start:
{
lean_object* v_res_1651_; 
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__13(v_00_u03b1_1643_, v_x_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_);
v_res_1651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1651_, 0, _res.v0);
}
lean_dec(v___y_1649_);
lean_dec_ref(v___y_1648_);
lean_dec(v___y_1647_);
lean_dec_ref(v___y_1646_);
lean_dec(v___y_1645_);
return v_res_1651_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14(lean_object* v_00_u03b2_1652_, lean_object* v_m_1653_, lean_object* v_a_1654_, lean_object* v_b_1655_){
_start:
{
lean_object* v___x_1656_; 
v___x_1656_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14___redArg(v_m_1653_, v_a_1654_, v_b_1655_);
return v___x_1656_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6_spec__7(lean_object* v_00_u03b2_1657_, lean_object* v_a_1658_, lean_object* v_x_1659_){
_start:
{
lean_object* v___x_1660_; 
v___x_1660_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6_spec__7___redArg(v_a_1658_, v_x_1659_);
return v___x_1660_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6_spec__7___boxed(lean_object* v_00_u03b2_1661_, lean_object* v_a_1662_, lean_object* v_x_1663_){
_start:
{
lean_object* v_res_1664_; 
v_res_1664_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__6_spec__7(v_00_u03b2_1661_, v_a_1662_, v_x_1663_);
lean_dec(v_x_1663_);
lean_dec_ref(v_a_1662_);
return v_res_1664_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__19(lean_object* v_00_u03b2_1665_, lean_object* v_a_1666_, lean_object* v_x_1667_){
_start:
{
uint8_t v___x_1668_; 
v___x_1668_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__19___redArg(v_a_1666_, v_x_1667_);
return v___x_1668_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__19___boxed(lean_object* v_00_u03b2_1669_, lean_object* v_a_1670_, lean_object* v_x_1671_){
_start:
{
uint8_t v_res_1672_; lean_object* v_r_1673_; 
v_res_1672_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__19(v_00_u03b2_1669_, v_a_1670_, v_x_1671_);
lean_dec(v_x_1671_);
lean_dec_ref(v_a_1670_);
v_r_1673_ = lean_box(v_res_1672_);
return v_r_1673_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20(lean_object* v_00_u03b2_1674_, lean_object* v_data_1675_){
_start:
{
lean_object* v___x_1676_; 
v___x_1676_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20___redArg(v_data_1675_);
return v___x_1676_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__21(lean_object* v_00_u03b2_1677_, lean_object* v_a_1678_, lean_object* v_b_1679_, lean_object* v_x_1680_){
_start:
{
lean_object* v___x_1681_; 
v___x_1681_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__21___redArg(v_a_1678_, v_b_1679_, v_x_1680_);
return v___x_1681_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20_spec__21(lean_object* v_00_u03b2_1682_, lean_object* v_i_1683_, lean_object* v_source_1684_, lean_object* v_target_1685_){
_start:
{
lean_object* v___x_1686_; 
v___x_1686_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20_spec__21___redArg(v_i_1683_, v_source_1684_, v_target_1685_);
return v___x_1686_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20_spec__21_spec__22(lean_object* v_00_u03b2_1687_, lean_object* v_x_1688_, lean_object* v_x_1689_){
_start:
{
lean_object* v___x_1690_; 
v___x_1690_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_WF_packCalls_spec__3_spec__4_spec__14_spec__20_spec__21_spec__22___redArg(v_x_1688_, v_x_1689_);
return v___x_1690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mutualName(lean_object* v_fixedParamPerms_1697_, lean_object* v_argsPacker_1698_, lean_object* v_preDefs_1699_){
_start:
{
lean_object* v___x_1700_; uint8_t v___x_1715_; 
v___x_1700_ = l_Lean_Elab_instInhabitedPreDefinition_default;
v___x_1715_ = l_Lean_Elab_FixedParamPerms_fixedArePrefix(v_fixedParamPerms_1697_);
if (v___x_1715_ == 0)
{
goto v___jp_1701_;
}
else
{
uint8_t v___x_1716_; 
v___x_1716_ = l_Lean_Meta_ArgsPacker_onlyOneUnary(v_argsPacker_1698_);
if (v___x_1716_ == 0)
{
goto v___jp_1701_;
}
else
{
lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v_declName_1719_; 
v___x_1717_ = lean_unsigned_to_nat(0u);
v___x_1718_ = lean_array_get_borrowed(v___x_1700_, v_preDefs_1699_, v___x_1717_);
v_declName_1719_ = lean_ctor_get(v___x_1718_, 3);
lean_inc(v_declName_1719_);
return v_declName_1719_;
}
}
v___jp_1701_:
{
lean_object* v___x_1702_; lean_object* v___x_1703_; uint8_t v___x_1704_; 
v___x_1702_ = lean_unsigned_to_nat(1u);
v___x_1703_ = l_Lean_Meta_ArgsPacker_numFuncs(v_argsPacker_1698_);
v___x_1704_ = lean_nat_dec_lt(v___x_1702_, v___x_1703_);
lean_dec(v___x_1703_);
if (v___x_1704_ == 0)
{
lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v_declName_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; 
v___x_1705_ = lean_unsigned_to_nat(0u);
v___x_1706_ = lean_array_get_borrowed(v___x_1700_, v_preDefs_1699_, v___x_1705_);
v_declName_1707_ = lean_ctor_get(v___x_1706_, 3);
v___x_1708_ = ((lean_object*)(l_Lean_Elab_WF_mutualName___closed__1));
lean_inc(v_declName_1707_);
v___x_1709_ = l_Lean_Name_append(v_declName_1707_, v___x_1708_);
return v___x_1709_;
}
else
{
lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v_declName_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; 
v___x_1710_ = lean_unsigned_to_nat(0u);
v___x_1711_ = lean_array_get_borrowed(v___x_1700_, v_preDefs_1699_, v___x_1710_);
v_declName_1712_ = lean_ctor_get(v___x_1711_, 3);
v___x_1713_ = ((lean_object*)(l_Lean_Elab_WF_mutualName___closed__3));
lean_inc(v_declName_1712_);
v___x_1714_ = l_Lean_Name_append(v_declName_1712_, v___x_1713_);
return v___x_1714_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_mutualName___boxed(lean_object* v_fixedParamPerms_1720_, lean_object* v_argsPacker_1721_, lean_object* v_preDefs_1722_){
_start:
{
lean_object* v_res_1723_; 
v_res_1723_ = l_Lean_Elab_WF_mutualName(v_fixedParamPerms_1720_, v_argsPacker_1721_, v_preDefs_1722_);
lean_dec_ref(v_preDefs_1722_);
lean_dec_ref(v_argsPacker_1721_);
return v_res_1723_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4___redArg___lam__0(lean_object* v_k_1724_, lean_object* v_b_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_){
_start:
{
lean_object* v___x_1731_; 
lean_inc(v___y_1729_);
lean_inc_ref(v___y_1728_);
lean_inc(v___y_1727_);
lean_inc_ref(v___y_1726_);
v___x_1731_ = lean_apply_6(v_k_1724_, v_b_1725_, v___y_1726_, v___y_1727_, v___y_1728_, v___y_1729_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1731_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1731_);
lean_dec_ref(v___x_1731_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4___redArg___lam__0___boxed(lean_object* v_k_1732_, lean_object* v_b_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_){
_start:
{
lean_object* v_res_1739_; 
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4___redArg___lam__0(v_k_1732_, v_b_1733_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_);
v_res_1739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1739_, 0, _res.v0);
}
lean_dec(v___y_1737_);
lean_dec_ref(v___y_1736_);
lean_dec(v___y_1735_);
lean_dec_ref(v___y_1734_);
return v_res_1739_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4___redArg(lean_object* v_perm_1740_, lean_object* v_type_1741_, lean_object* v_k_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_){
_start:
{
lean_object* v___f_1748_; lean_object* v___y_1749_; uint8_t v___y_1750_; 
v___f_1748_ = lean_alloc_closure((void*)(l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1748_, 0, v_k_1742_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl(lean_box(0), v_perm_1740_, v_type_1741_, v___f_1748_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_);
v___y_1749_ = _res.v0;
v___y_1750_ = _res.v1;
}
if (v___y_1750_ == 0)
{
uint8_t v_tag_1751_; 
v_tag_1751_ = 0;
struct lean_results_1 _res = {v___y_1749_, v_tag_1751_};
return _res;
}
else
{
uint8_t v_tag_1752_; 
v_tag_1752_ = 1;
struct lean_results_1 _res = {v___y_1749_, v_tag_1752_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4___redArg___boxed(lean_object* v_perm_1753_, lean_object* v_type_1754_, lean_object* v_k_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_){
_start:
{
lean_object* v_res_1761_; 
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4___redArg(v_perm_1753_, v_type_1754_, v_k_1755_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_);
v_res_1761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1761_, 0, _res.v0);
}
lean_dec(v___y_1759_);
lean_dec_ref(v___y_1758_);
lean_dec(v___y_1757_);
lean_dec_ref(v___y_1756_);
return v_res_1761_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4(lean_object* v_00_u03b1_1762_, lean_object* v_perm_1763_, lean_object* v_type_1764_, lean_object* v_k_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_){
_start:
{
return l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4___redArg(v_perm_1763_, v_type_1764_, v_k_1765_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4___boxed(lean_object* v_00_u03b1_1773_, lean_object* v_perm_1774_, lean_object* v_type_1775_, lean_object* v_k_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_){
_start:
{
lean_object* v_res_1782_; 
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4(v_00_u03b1_1773_, v_perm_1774_, v_type_1775_, v_k_1776_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_);
v_res_1782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1782_, 0, _res.v0);
}
lean_dec(v___y_1780_);
lean_dec_ref(v___y_1779_);
lean_dec(v___y_1778_);
lean_dec_ref(v___y_1777_);
return v_res_1782_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__1___redArg(lean_object* v___x_1783_, lean_object* v_ys_1784_, size_t v_sz_1785_, size_t v_i_1786_, lean_object* v_bs_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_){
_start:
{
uint8_t v___x_1793_; 
v___x_1793_ = lean_usize_dec_lt(v_i_1786_, v_sz_1785_);
if (v___x_1793_ == 0)
{
uint8_t v_tag_1794_; 
lean_dec_ref(v_ys_1784_);
v_tag_1794_ = 0;
struct lean_results_1 _res = {v_bs_1787_, v_tag_1794_};
return _res;
}
else
{
lean_object* v_v_1795_; lean_object* v_value_1796_; lean_object* v___x_1797_; lean_object* v_bs_x27_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___y_1802_; uint8_t v___y_1803_; 
v_v_1795_ = lean_array_uget_borrowed(v_bs_1787_, v_i_1786_);
v_value_1796_ = lean_ctor_get(v_v_1795_, 7);
lean_inc_ref(v_value_1796_);
v___x_1797_ = lean_unsigned_to_nat(0u);
v_bs_x27_1798_ = lean_array_uset(v_bs_1787_, v_i_1786_, v___x_1797_);
v___x_1799_ = lean_obj_once(&l_Lean_Elab_WF_packCalls___closed__1, &l_Lean_Elab_WF_packCalls___closed__1_once, _init_l_Lean_Elab_WF_packCalls___closed__1);
v___x_1800_ = lean_usize_to_nat(v_i_1786_);
v___x_1801_ = lean_array_get_borrowed(v___x_1799_, v___x_1783_, v___x_1800_);
lean_dec(v___x_1800_);
lean_inc_ref(v_ys_1784_);
lean_inc(v___x_1801_);
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_instantiateLambda(v___x_1801_, v_value_1796_, v_ys_1784_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___y_1802_ = _res.v0;
v___y_1803_ = _res.v1;
}
if (v___y_1803_ == 0)
{
size_t v___x_1804_; size_t v___x_1805_; lean_object* v___x_1806_; 
v___x_1804_ = ((size_t)1ULL);
v___x_1805_ = lean_usize_add(v_i_1786_, v___x_1804_);
v___x_1806_ = lean_array_uset(v_bs_x27_1798_, v_i_1786_, v___y_1802_);
v_i_1786_ = v___x_1805_;
v_bs_1787_ = v___x_1806_;
goto _start;
}
else
{
uint8_t v_tag_1809_; 
lean_dec_ref(v_bs_x27_1798_);
lean_dec_ref(v_ys_1784_);
v_tag_1809_ = 1;
struct lean_results_1 _res = {v___y_1802_, v_tag_1809_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__1___redArg___boxed(lean_object* v___x_1810_, lean_object* v_ys_1811_, lean_object* v_sz_1812_, lean_object* v_i_1813_, lean_object* v_bs_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_){
_start:
{
size_t v_sz_boxed_1820_; size_t v_i_boxed_1821_; lean_object* v_res_1822_; 
v_sz_boxed_1820_ = lean_unbox_usize(v_sz_1812_);
lean_dec(v_sz_1812_);
v_i_boxed_1821_ = lean_unbox_usize(v_i_1813_);
lean_dec(v_i_1813_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__1___redArg(v___x_1810_, v_ys_1811_, v_sz_boxed_1820_, v_i_boxed_1821_, v_bs_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_);
v_res_1822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1822_, 0, _res.v0);
}
lean_dec(v___y_1818_);
lean_dec_ref(v___y_1817_);
lean_dec(v___y_1816_);
lean_dec_ref(v___y_1815_);
lean_dec_ref(v___x_1810_);
return v_res_1822_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__0___redArg(lean_object* v___x_1823_, lean_object* v_ys_1824_, size_t v_sz_1825_, size_t v_i_1826_, lean_object* v_bs_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_){
_start:
{
uint8_t v___x_1833_; 
v___x_1833_ = lean_usize_dec_lt(v_i_1826_, v_sz_1825_);
if (v___x_1833_ == 0)
{
uint8_t v_tag_1834_; 
lean_dec_ref(v_ys_1824_);
v_tag_1834_ = 0;
struct lean_results_1 _res = {v_bs_1827_, v_tag_1834_};
return _res;
}
else
{
lean_object* v_v_1835_; lean_object* v_type_1836_; lean_object* v___x_1837_; lean_object* v_bs_x27_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___y_1842_; uint8_t v___y_1843_; 
v_v_1835_ = lean_array_uget_borrowed(v_bs_1827_, v_i_1826_);
v_type_1836_ = lean_ctor_get(v_v_1835_, 6);
lean_inc_ref(v_type_1836_);
v___x_1837_ = lean_unsigned_to_nat(0u);
v_bs_x27_1838_ = lean_array_uset(v_bs_1827_, v_i_1826_, v___x_1837_);
v___x_1839_ = lean_obj_once(&l_Lean_Elab_WF_packCalls___closed__1, &l_Lean_Elab_WF_packCalls___closed__1_once, _init_l_Lean_Elab_WF_packCalls___closed__1);
v___x_1840_ = lean_usize_to_nat(v_i_1826_);
v___x_1841_ = lean_array_get_borrowed(v___x_1839_, v___x_1823_, v___x_1840_);
lean_dec(v___x_1840_);
lean_inc_ref(v_ys_1824_);
lean_inc(v___x_1841_);
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_instantiateForall(v___x_1841_, v_type_1836_, v_ys_1824_, v___y_1828_, v___y_1829_, v___y_1830_, v___y_1831_);
v___y_1842_ = _res.v0;
v___y_1843_ = _res.v1;
}
if (v___y_1843_ == 0)
{
size_t v___x_1844_; size_t v___x_1845_; lean_object* v___x_1846_; 
v___x_1844_ = ((size_t)1ULL);
v___x_1845_ = lean_usize_add(v_i_1826_, v___x_1844_);
v___x_1846_ = lean_array_uset(v_bs_x27_1838_, v_i_1826_, v___y_1842_);
v_i_1826_ = v___x_1845_;
v_bs_1827_ = v___x_1846_;
goto _start;
}
else
{
uint8_t v_tag_1849_; 
lean_dec_ref(v_bs_x27_1838_);
lean_dec_ref(v_ys_1824_);
v_tag_1849_ = 1;
struct lean_results_1 _res = {v___y_1842_, v_tag_1849_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__0___redArg___boxed(lean_object* v___x_1850_, lean_object* v_ys_1851_, lean_object* v_sz_1852_, lean_object* v_i_1853_, lean_object* v_bs_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_){
_start:
{
size_t v_sz_boxed_1860_; size_t v_i_boxed_1861_; lean_object* v_res_1862_; 
v_sz_boxed_1860_ = lean_unbox_usize(v_sz_1852_);
lean_dec(v_sz_1852_);
v_i_boxed_1861_ = lean_unbox_usize(v_i_1853_);
lean_dec(v_i_1853_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__0___redArg(v___x_1850_, v_ys_1851_, v_sz_boxed_1860_, v_i_boxed_1861_, v_bs_1854_, v___y_1855_, v___y_1856_, v___y_1857_, v___y_1858_);
v_res_1862_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1862_, 0, _res.v0);
}
lean_dec(v___y_1858_);
lean_dec_ref(v___y_1857_);
lean_dec(v___y_1856_);
lean_dec_ref(v___y_1855_);
lean_dec_ref(v___x_1850_);
return v_res_1862_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_WF_packMutual_spec__2(lean_object* v_a_1863_, lean_object* v_a_1864_){
_start:
{
if (!lean_is_scalar(v_a_1863_))
{
lean_object* v_head_1866_; lean_object* v_tail_1867_; lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1876_; 
v_head_1866_ = lean_ctor_get(v_a_1863_, 0);
v_tail_1867_ = lean_ctor_get(v_a_1863_, 1);
v_isSharedCheck_1876_ = !lean_is_exclusive(v_a_1863_);
if (v_isSharedCheck_1876_ == 0)
{
v___x_1869_ = v_a_1863_;
v_isShared_1870_ = v_isSharedCheck_1876_;
goto v_resetjp_1868_;
}
else
{
lean_inc(v_tail_1867_);
lean_inc(v_head_1866_);
lean_dec(v_a_1863_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1876_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
lean_object* v___x_1871_; lean_object* v___x_1873_; 
v___x_1871_ = l_Lean_mkLevelParam(v_head_1866_);
if (v_isShared_1870_ == 0)
{
lean_ctor_set(v___x_1869_, 1, v_a_1864_);
lean_ctor_set(v___x_1869_, 0, v___x_1871_);
v___x_1873_ = v___x_1869_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1875_; 
v_reuseFailAlloc_1875_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1875_, 0, v___x_1871_);
lean_ctor_set(v_reuseFailAlloc_1875_, 1, v_a_1864_);
v___x_1873_ = v_reuseFailAlloc_1875_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
v_a_1863_ = v_tail_1867_;
v_a_1864_ = v___x_1873_;
goto _start;
}
}
}
else
{
lean_object* v___x_1865_; 
v___x_1865_ = l_List_reverse___redArg(v_a_1864_);
return v___x_1865_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__3(size_t v_sz_1877_, size_t v_i_1878_, lean_object* v_bs_1879_){
_start:
{
uint8_t v___x_1880_; 
v___x_1880_ = lean_usize_dec_lt(v_i_1878_, v_sz_1877_);
if (v___x_1880_ == 0)
{
return v_bs_1879_;
}
else
{
lean_object* v_v_1881_; lean_object* v_declName_1882_; lean_object* v___x_1883_; lean_object* v_bs_x27_1884_; size_t v___x_1885_; size_t v___x_1886_; lean_object* v___x_1887_; 
v_v_1881_ = lean_array_uget_borrowed(v_bs_1879_, v_i_1878_);
v_declName_1882_ = lean_ctor_get(v_v_1881_, 3);
lean_inc(v_declName_1882_);
v___x_1883_ = lean_unsigned_to_nat(0u);
v_bs_x27_1884_ = lean_array_uset(v_bs_1879_, v_i_1878_, v___x_1883_);
v___x_1885_ = ((size_t)1ULL);
v___x_1886_ = lean_usize_add(v_i_1878_, v___x_1885_);
v___x_1887_ = lean_array_uset(v_bs_x27_1884_, v_i_1878_, v_declName_1882_);
v_i_1878_ = v___x_1886_;
v_bs_1879_ = v___x_1887_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__3___boxed(lean_object* v_sz_1889_, lean_object* v_i_1890_, lean_object* v_bs_1891_){
_start:
{
size_t v_sz_boxed_1892_; size_t v_i_boxed_1893_; lean_object* v_res_1894_; 
v_sz_boxed_1892_ = lean_unbox_usize(v_sz_1889_);
lean_dec(v_sz_1889_);
v_i_boxed_1893_ = lean_unbox_usize(v_i_1890_);
lean_dec(v_i_1890_);
v_res_1894_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__3(v_sz_boxed_1892_, v_i_boxed_1893_, v_bs_1891_);
return v_res_1894_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_packMutual___lam__0(lean_object* v_preDefs_1895_, lean_object* v_perms_1896_, lean_object* v_argsPacker_1897_, uint8_t v___x_1898_, lean_object* v_ref_1899_, uint8_t v_kind_1900_, lean_object* v_levelParams_1901_, lean_object* v_modifiers_1902_, lean_object* v_newFn_1903_, lean_object* v_binders_1904_, lean_object* v_numSectionVars_1905_, lean_object* v_value_1906_, lean_object* v_termination_1907_, lean_object* v_fixedParamPerms_1908_, lean_object* v_ys_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_){
_start:
{
size_t v_sz_1915_; size_t v___x_1916_; lean_object* v___y_1917_; uint8_t v___y_1918_; 
v_sz_1915_ = lean_array_size(v_preDefs_1895_);
v___x_1916_ = ((size_t)0ULL);
lean_inc_ref(v_preDefs_1895_);
lean_inc_ref(v_ys_1909_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__0___redArg(v_perms_1896_, v_ys_1909_, v_sz_1915_, v___x_1916_, v_preDefs_1895_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_);
v___y_1917_ = _res.v0;
v___y_1918_ = _res.v1;
}
if (v___y_1918_ == 0)
{
lean_object* v___y_1919_; uint8_t v___y_1920_; 
lean_inc_ref(v_preDefs_1895_);
lean_inc_ref(v_ys_1909_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__1___redArg(v_perms_1896_, v_ys_1909_, v_sz_1915_, v___x_1916_, v_preDefs_1895_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_);
v___y_1919_ = _res.v0;
v___y_1920_ = _res.v1;
}
if (v___y_1920_ == 0)
{
lean_object* v___y_1921_; uint8_t v___y_1922_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_uncurryType(v_argsPacker_1897_, v___y_1917_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_);
v___y_1921_ = _res.v0;
v___y_1922_ = _res.v1;
}
lean_dec(v___y_1917_);
if (v___y_1922_ == 0)
{
uint8_t v___x_1923_; uint8_t v___x_1924_; lean_object* v___y_1925_; uint8_t v___y_1926_; 
v___x_1923_ = 1;
v___x_1924_ = 1;
lean_inc(v___y_1921_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_ys_1909_, v___y_1921_, v___x_1898_, v___x_1923_, v___x_1923_, v___x_1924_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_);
v___y_1925_ = _res.v0;
v___y_1926_ = _res.v1;
}
if (v___y_1926_ == 0)
{
lean_object* v___x_1927_; lean_object* v___y_1928_; uint8_t v___y_1929_; 
lean_inc_ref(v_termination_1907_);
lean_inc(v___y_1925_);
lean_inc(v_numSectionVars_1905_);
lean_inc(v_binders_1904_);
lean_inc(v_newFn_1903_);
lean_inc_ref(v_modifiers_1902_);
lean_inc(v_levelParams_1901_);
lean_inc(v_ref_1899_);
v___x_1927_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v___x_1927_, 0, v_ref_1899_);
lean_ctor_set(v___x_1927_, 1, v_levelParams_1901_);
lean_ctor_set(v___x_1927_, 2, v_modifiers_1902_);
lean_ctor_set(v___x_1927_, 3, v_newFn_1903_);
lean_ctor_set(v___x_1927_, 4, v_binders_1904_);
lean_ctor_set(v___x_1927_, 5, v_numSectionVars_1905_);
lean_ctor_set(v___x_1927_, 6, v___y_1925_);
lean_ctor_set(v___x_1927_, 7, v_value_1906_);
lean_ctor_set(v___x_1927_, 8, v_termination_1907_);
lean_ctor_set_uint8(v___x_1927_, sizeof(void*)*9, v_kind_1900_);
{
struct lean_results_1 _res = l_Lean_Elab_addAsAxiom___redArg(v___x_1927_, v___y_1912_, v___y_1913_);
v___y_1928_ = _res.v0;
v___y_1929_ = _res.v1;
}
if (v___y_1929_ == 0)
{
lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___y_1934_; uint8_t v___y_1935_; 
lean_dec(v___y_1928_);
v___x_1930_ = lean_box(0);
lean_inc(v_levelParams_1901_);
v___x_1931_ = l_List_mapTR_loop___at___00Lean_Elab_WF_packMutual_spec__2(v_levelParams_1901_, v___x_1930_);
lean_inc(v_newFn_1903_);
v___x_1932_ = l_Lean_mkConst(v_newFn_1903_, v___x_1931_);
v___x_1933_ = l_Lean_mkAppN(v___x_1932_, v_ys_1909_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_uncurryWithType(v_argsPacker_1897_, v___y_1921_, v___y_1919_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_);
v___y_1934_ = _res.v0;
v___y_1935_ = _res.v1;
}
lean_dec(v___y_1919_);
if (v___y_1935_ == 0)
{
lean_object* v___x_1936_; lean_object* v___y_1937_; uint8_t v___y_1938_; 
v___x_1936_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__3(v_sz_1915_, v___x_1916_, v_preDefs_1895_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_packCalls(v_fixedParamPerms_1908_, v_argsPacker_1897_, v___x_1936_, v___x_1933_, v___y_1934_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_);
v___y_1937_ = _res.v0;
v___y_1938_ = _res.v1;
}
if (v___y_1938_ == 0)
{
lean_object* v___y_1939_; uint8_t v___y_1940_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_ys_1909_, v___y_1937_, v___x_1898_, v___x_1923_, v___x_1898_, v___x_1923_, v___x_1924_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_);
v___y_1939_ = _res.v0;
v___y_1940_ = _res.v1;
}
lean_dec_ref(v_ys_1909_);
if (v___y_1940_ == 0)
{
lean_object* v___x_1941_; uint8_t v_tag_1942_; 
v___x_1941_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v___x_1941_, 0, v_ref_1899_);
lean_ctor_set(v___x_1941_, 1, v_levelParams_1901_);
lean_ctor_set(v___x_1941_, 2, v_modifiers_1902_);
lean_ctor_set(v___x_1941_, 3, v_newFn_1903_);
lean_ctor_set(v___x_1941_, 4, v_binders_1904_);
lean_ctor_set(v___x_1941_, 5, v_numSectionVars_1905_);
lean_ctor_set(v___x_1941_, 6, v___y_1925_);
lean_ctor_set(v___x_1941_, 7, v___y_1939_);
lean_ctor_set(v___x_1941_, 8, v_termination_1907_);
lean_ctor_set_uint8(v___x_1941_, sizeof(void*)*9, v_kind_1900_);
v_tag_1942_ = 0;
struct lean_results_1 _res = {v___x_1941_, v_tag_1942_};
return _res;
}
else
{
uint8_t v_tag_1943_; 
lean_dec(v___y_1925_);
lean_dec_ref(v_termination_1907_);
lean_dec(v_numSectionVars_1905_);
lean_dec(v_binders_1904_);
lean_dec(v_newFn_1903_);
lean_dec_ref(v_modifiers_1902_);
lean_dec(v_levelParams_1901_);
lean_dec(v_ref_1899_);
v_tag_1943_ = 1;
struct lean_results_1 _res = {v___y_1939_, v_tag_1943_};
return _res;
}
}
else
{
uint8_t v_tag_1944_; 
lean_dec(v___y_1925_);
lean_dec_ref(v_ys_1909_);
lean_dec_ref(v_termination_1907_);
lean_dec(v_numSectionVars_1905_);
lean_dec(v_binders_1904_);
lean_dec(v_newFn_1903_);
lean_dec_ref(v_modifiers_1902_);
lean_dec(v_levelParams_1901_);
lean_dec(v_ref_1899_);
v_tag_1944_ = 1;
struct lean_results_1 _res = {v___y_1937_, v_tag_1944_};
return _res;
}
}
else
{
uint8_t v_tag_1945_; 
lean_dec_ref(v___x_1933_);
lean_dec(v___y_1925_);
lean_dec_ref(v_ys_1909_);
lean_dec_ref(v_fixedParamPerms_1908_);
lean_dec_ref(v_termination_1907_);
lean_dec(v_numSectionVars_1905_);
lean_dec(v_binders_1904_);
lean_dec(v_newFn_1903_);
lean_dec_ref(v_modifiers_1902_);
lean_dec(v_levelParams_1901_);
lean_dec(v_ref_1899_);
lean_dec_ref(v_argsPacker_1897_);
lean_dec_ref(v_preDefs_1895_);
v_tag_1945_ = 1;
struct lean_results_1 _res = {v___y_1934_, v_tag_1945_};
return _res;
}
}
else
{
uint8_t v_tag_1946_; 
lean_dec(v___y_1925_);
lean_dec(v___y_1921_);
lean_dec(v___y_1919_);
lean_dec_ref(v_ys_1909_);
lean_dec_ref(v_fixedParamPerms_1908_);
lean_dec_ref(v_termination_1907_);
lean_dec(v_numSectionVars_1905_);
lean_dec(v_binders_1904_);
lean_dec(v_newFn_1903_);
lean_dec_ref(v_modifiers_1902_);
lean_dec(v_levelParams_1901_);
lean_dec(v_ref_1899_);
lean_dec_ref(v_argsPacker_1897_);
lean_dec_ref(v_preDefs_1895_);
v_tag_1946_ = 1;
struct lean_results_1 _res = {v___y_1928_, v_tag_1946_};
return _res;
}
}
else
{
uint8_t v_tag_1947_; 
lean_dec(v___y_1921_);
lean_dec(v___y_1919_);
lean_dec_ref(v_ys_1909_);
lean_dec_ref(v_fixedParamPerms_1908_);
lean_dec_ref(v_termination_1907_);
lean_dec_ref(v_value_1906_);
lean_dec(v_numSectionVars_1905_);
lean_dec(v_binders_1904_);
lean_dec(v_newFn_1903_);
lean_dec_ref(v_modifiers_1902_);
lean_dec(v_levelParams_1901_);
lean_dec(v_ref_1899_);
lean_dec_ref(v_argsPacker_1897_);
lean_dec_ref(v_preDefs_1895_);
v_tag_1947_ = 1;
struct lean_results_1 _res = {v___y_1925_, v_tag_1947_};
return _res;
}
}
else
{
uint8_t v_tag_1948_; 
lean_dec(v___y_1919_);
lean_dec_ref(v_ys_1909_);
lean_dec_ref(v_fixedParamPerms_1908_);
lean_dec_ref(v_termination_1907_);
lean_dec_ref(v_value_1906_);
lean_dec(v_numSectionVars_1905_);
lean_dec(v_binders_1904_);
lean_dec(v_newFn_1903_);
lean_dec_ref(v_modifiers_1902_);
lean_dec(v_levelParams_1901_);
lean_dec(v_ref_1899_);
lean_dec_ref(v_argsPacker_1897_);
lean_dec_ref(v_preDefs_1895_);
v_tag_1948_ = 1;
struct lean_results_1 _res = {v___y_1921_, v_tag_1948_};
return _res;
}
}
else
{
uint8_t v_tag_1949_; 
lean_dec(v___y_1917_);
lean_dec_ref(v_ys_1909_);
lean_dec_ref(v_fixedParamPerms_1908_);
lean_dec_ref(v_termination_1907_);
lean_dec_ref(v_value_1906_);
lean_dec(v_numSectionVars_1905_);
lean_dec(v_binders_1904_);
lean_dec(v_newFn_1903_);
lean_dec_ref(v_modifiers_1902_);
lean_dec(v_levelParams_1901_);
lean_dec(v_ref_1899_);
lean_dec_ref(v_argsPacker_1897_);
lean_dec_ref(v_preDefs_1895_);
v_tag_1949_ = 1;
struct lean_results_1 _res = {v___y_1919_, v_tag_1949_};
return _res;
}
}
else
{
uint8_t v_tag_1950_; 
lean_dec_ref(v_ys_1909_);
lean_dec_ref(v_fixedParamPerms_1908_);
lean_dec_ref(v_termination_1907_);
lean_dec_ref(v_value_1906_);
lean_dec(v_numSectionVars_1905_);
lean_dec(v_binders_1904_);
lean_dec(v_newFn_1903_);
lean_dec_ref(v_modifiers_1902_);
lean_dec(v_levelParams_1901_);
lean_dec(v_ref_1899_);
lean_dec_ref(v_argsPacker_1897_);
lean_dec_ref(v_preDefs_1895_);
v_tag_1950_ = 1;
struct lean_results_1 _res = {v___y_1917_, v_tag_1950_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_packMutual___lam__0___boxed(lean_object** _args){
lean_object* v_preDefs_1951_ = _args[0];
lean_object* v_perms_1952_ = _args[1];
lean_object* v_argsPacker_1953_ = _args[2];
lean_object* v___x_1954_ = _args[3];
lean_object* v_ref_1955_ = _args[4];
lean_object* v_kind_1956_ = _args[5];
lean_object* v_levelParams_1957_ = _args[6];
lean_object* v_modifiers_1958_ = _args[7];
lean_object* v_newFn_1959_ = _args[8];
lean_object* v_binders_1960_ = _args[9];
lean_object* v_numSectionVars_1961_ = _args[10];
lean_object* v_value_1962_ = _args[11];
lean_object* v_termination_1963_ = _args[12];
lean_object* v_fixedParamPerms_1964_ = _args[13];
lean_object* v_ys_1965_ = _args[14];
lean_object* v___y_1966_ = _args[15];
lean_object* v___y_1967_ = _args[16];
lean_object* v___y_1968_ = _args[17];
lean_object* v___y_1969_ = _args[18];
lean_object* v___y_1970_ = _args[19];
_start:
{
uint8_t v___x_2078__boxed_1971_; uint8_t v_kind_boxed_1972_; lean_object* v_res_1973_; 
v___x_2078__boxed_1971_ = lean_unbox(v___x_1954_);
v_kind_boxed_1972_ = lean_unbox(v_kind_1956_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_packMutual___lam__0(v_preDefs_1951_, v_perms_1952_, v_argsPacker_1953_, v___x_2078__boxed_1971_, v_ref_1955_, v_kind_boxed_1972_, v_levelParams_1957_, v_modifiers_1958_, v_newFn_1959_, v_binders_1960_, v_numSectionVars_1961_, v_value_1962_, v_termination_1963_, v_fixedParamPerms_1964_, v_ys_1965_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_);
v_res_1973_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1973_, 0, _res.v0);
}
lean_dec(v___y_1969_);
lean_dec_ref(v___y_1968_);
lean_dec(v___y_1967_);
lean_dec_ref(v___y_1966_);
lean_dec_ref(v_perms_1952_);
return v_res_1973_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_packMutual(lean_object* v_fixedParamPerms_1974_, lean_object* v_argsPacker_1975_, lean_object* v_preDefs_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_){
_start:
{
lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v_ref_1985_; uint8_t v_kind_1986_; lean_object* v_levelParams_1987_; lean_object* v_modifiers_1988_; lean_object* v_declName_1989_; lean_object* v_binders_1990_; lean_object* v_numSectionVars_1991_; lean_object* v_type_1992_; lean_object* v_value_1993_; lean_object* v_termination_1994_; lean_object* v_newFn_1995_; uint8_t v___x_1996_; 
v___x_1982_ = l_Lean_Elab_instInhabitedPreDefinition_default;
v___x_1983_ = lean_unsigned_to_nat(0u);
v___x_1984_ = lean_array_get_borrowed(v___x_1982_, v_preDefs_1976_, v___x_1983_);
v_ref_1985_ = lean_ctor_get(v___x_1984_, 0);
v_kind_1986_ = lean_ctor_get_uint8(v___x_1984_, sizeof(void*)*9);
v_levelParams_1987_ = lean_ctor_get(v___x_1984_, 1);
v_modifiers_1988_ = lean_ctor_get(v___x_1984_, 2);
v_declName_1989_ = lean_ctor_get(v___x_1984_, 3);
v_binders_1990_ = lean_ctor_get(v___x_1984_, 4);
v_numSectionVars_1991_ = lean_ctor_get(v___x_1984_, 5);
v_type_1992_ = lean_ctor_get(v___x_1984_, 6);
v_value_1993_ = lean_ctor_get(v___x_1984_, 7);
v_termination_1994_ = lean_ctor_get(v___x_1984_, 8);
lean_inc_ref(v_fixedParamPerms_1974_);
v_newFn_1995_ = l_Lean_Elab_WF_mutualName(v_fixedParamPerms_1974_, v_argsPacker_1975_, v_preDefs_1976_);
v___x_1996_ = lean_name_eq(v_newFn_1995_, v_declName_1989_);
if (v___x_1996_ == 0)
{
lean_object* v_perms_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___f_2001_; lean_object* v___x_2002_; 
lean_inc_ref(v_termination_1994_);
lean_inc_ref(v_value_1993_);
lean_inc_ref(v_type_1992_);
lean_inc(v_numSectionVars_1991_);
lean_inc(v_binders_1990_);
lean_inc_ref(v_modifiers_1988_);
lean_inc(v_levelParams_1987_);
lean_inc(v_ref_1985_);
v_perms_1997_ = lean_ctor_get(v_fixedParamPerms_1974_, 1);
lean_inc_ref_n(v_perms_1997_, 2);
v___x_1998_ = lean_obj_once(&l_Lean_Elab_WF_packCalls___closed__1, &l_Lean_Elab_WF_packCalls___closed__1_once, _init_l_Lean_Elab_WF_packCalls___closed__1);
v___x_1999_ = lean_box(v___x_1996_);
v___x_2000_ = lean_box(v_kind_1986_);
v___f_2001_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_packMutual___lam__0___boxed), 20, 14);
lean_closure_set(v___f_2001_, 0, v_preDefs_1976_);
lean_closure_set(v___f_2001_, 1, v_perms_1997_);
lean_closure_set(v___f_2001_, 2, v_argsPacker_1975_);
lean_closure_set(v___f_2001_, 3, v___x_1999_);
lean_closure_set(v___f_2001_, 4, v_ref_1985_);
lean_closure_set(v___f_2001_, 5, v___x_2000_);
lean_closure_set(v___f_2001_, 6, v_levelParams_1987_);
lean_closure_set(v___f_2001_, 7, v_modifiers_1988_);
lean_closure_set(v___f_2001_, 8, v_newFn_1995_);
lean_closure_set(v___f_2001_, 9, v_binders_1990_);
lean_closure_set(v___f_2001_, 10, v_numSectionVars_1991_);
lean_closure_set(v___f_2001_, 11, v_value_1993_);
lean_closure_set(v___f_2001_, 12, v_termination_1994_);
lean_closure_set(v___f_2001_, 13, v_fixedParamPerms_1974_);
v___x_2002_ = lean_array_get(v___x_1998_, v_perms_1997_, v___x_1983_);
lean_dec_ref(v_perms_1997_);
return l_Lean_Elab_FixedParamPerm_forallTelescope___at___00Lean_Elab_WF_packMutual_spec__4___redArg(v___x_2002_, v_type_1992_, v___f_2001_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_);
}
else
{
uint8_t v_tag_2005_; 
lean_inc(v___x_1984_);
lean_dec(v_newFn_1995_);
lean_dec_ref(v_preDefs_1976_);
lean_dec_ref(v_argsPacker_1975_);
lean_dec_ref(v_fixedParamPerms_1974_);
v_tag_2005_ = 0;
struct lean_results_1 _res = {v___x_1984_, v_tag_2005_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_packMutual___boxed(lean_object* v_fixedParamPerms_2006_, lean_object* v_argsPacker_2007_, lean_object* v_preDefs_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_){
_start:
{
lean_object* v_res_2014_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_packMutual(v_fixedParamPerms_2006_, v_argsPacker_2007_, v_preDefs_2008_, v_a_2009_, v_a_2010_, v_a_2011_, v_a_2012_);
v_res_2014_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2014_, 0, _res.v0);
}
lean_dec(v_a_2012_);
lean_dec_ref(v_a_2011_);
lean_dec(v_a_2010_);
lean_dec_ref(v_a_2009_);
return v_res_2014_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__0(lean_object* v___x_2015_, lean_object* v_ys_2016_, lean_object* v_as_2017_, size_t v_sz_2018_, size_t v_i_2019_, lean_object* v_bs_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__0___redArg(v___x_2015_, v_ys_2016_, v_sz_2018_, v_i_2019_, v_bs_2020_, v___y_2021_, v___y_2022_, v___y_2023_, v___y_2024_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__0___boxed(lean_object* v___x_2028_, lean_object* v_ys_2029_, lean_object* v_as_2030_, lean_object* v_sz_2031_, lean_object* v_i_2032_, lean_object* v_bs_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_){
_start:
{
size_t v_sz_boxed_2039_; size_t v_i_boxed_2040_; lean_object* v_res_2041_; 
v_sz_boxed_2039_ = lean_unbox_usize(v_sz_2031_);
lean_dec(v_sz_2031_);
v_i_boxed_2040_ = lean_unbox_usize(v_i_2032_);
lean_dec(v_i_2032_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__0(v___x_2028_, v_ys_2029_, v_as_2030_, v_sz_boxed_2039_, v_i_boxed_2040_, v_bs_2033_, v___y_2034_, v___y_2035_, v___y_2036_, v___y_2037_);
v_res_2041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2041_, 0, _res.v0);
}
lean_dec(v___y_2037_);
lean_dec_ref(v___y_2036_);
lean_dec(v___y_2035_);
lean_dec_ref(v___y_2034_);
lean_dec_ref(v_as_2030_);
lean_dec_ref(v___x_2028_);
return v_res_2041_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__1(lean_object* v___x_2042_, lean_object* v_ys_2043_, lean_object* v_as_2044_, size_t v_sz_2045_, size_t v_i_2046_, lean_object* v_bs_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__1___redArg(v___x_2042_, v_ys_2043_, v_sz_2045_, v_i_2046_, v_bs_2047_, v___y_2048_, v___y_2049_, v___y_2050_, v___y_2051_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__1___boxed(lean_object* v___x_2055_, lean_object* v_ys_2056_, lean_object* v_as_2057_, lean_object* v_sz_2058_, lean_object* v_i_2059_, lean_object* v_bs_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_){
_start:
{
size_t v_sz_boxed_2066_; size_t v_i_boxed_2067_; lean_object* v_res_2068_; 
v_sz_boxed_2066_ = lean_unbox_usize(v_sz_2058_);
lean_dec(v_sz_2058_);
v_i_boxed_2067_ = lean_unbox_usize(v_i_2059_);
lean_dec(v_i_2059_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_packMutual_spec__1(v___x_2055_, v_ys_2056_, v_as_2057_, v_sz_boxed_2066_, v_i_boxed_2067_, v_bs_2060_, v___y_2061_, v___y_2062_, v___y_2063_, v___y_2064_);
v_res_2068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2068_, 0, _res.v0);
}
lean_dec(v___y_2064_);
lean_dec_ref(v___y_2063_);
lean_dec(v___y_2062_);
lean_dec_ref(v___y_2061_);
lean_dec_ref(v_as_2057_);
lean_dec_ref(v___x_2055_);
return v_res_2068_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_varyingVarNames_spec__0___redArg(lean_object* v_e_2069_, lean_object* v_k_2070_, uint8_t v_cleanupAnnotations_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_){
_start:
{
lean_object* v___f_2077_; uint8_t v___x_2078_; uint8_t v___x_2079_; lean_object* v___x_2080_; lean_object* v___y_2081_; uint8_t v___y_2082_; 
v___f_2077_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2077_, 0, v_k_2070_);
v___x_2078_ = 1;
v___x_2079_ = 0;
v___x_2080_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_2069_, v___x_2078_, v___x_2079_, v___x_2078_, v___x_2079_, v___x_2080_, v___f_2077_, v_cleanupAnnotations_2071_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_);
v___y_2081_ = _res.v0;
v___y_2082_ = _res.v1;
}
if (v___y_2082_ == 0)
{
uint8_t v_tag_2083_; 
v_tag_2083_ = 0;
struct lean_results_1 _res = {v___y_2081_, v_tag_2083_};
return _res;
}
else
{
uint8_t v_tag_2084_; 
v_tag_2084_ = 1;
struct lean_results_1 _res = {v___y_2081_, v_tag_2084_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_varyingVarNames_spec__0___redArg___boxed(lean_object* v_e_2085_, lean_object* v_k_2086_, lean_object* v_cleanupAnnotations_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2093_; lean_object* v_res_2094_; 
v_cleanupAnnotations_boxed_2093_ = lean_unbox(v_cleanupAnnotations_2087_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_varyingVarNames_spec__0___redArg(v_e_2085_, v_k_2086_, v_cleanupAnnotations_boxed_2093_, v___y_2088_, v___y_2089_, v___y_2090_, v___y_2091_);
v_res_2094_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2094_, 0, _res.v0);
}
lean_dec(v___y_2091_);
lean_dec_ref(v___y_2090_);
lean_dec(v___y_2089_);
lean_dec_ref(v___y_2088_);
return v_res_2094_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_varyingVarNames_spec__0(lean_object* v_00_u03b1_2095_, lean_object* v_e_2096_, lean_object* v_k_2097_, uint8_t v_cleanupAnnotations_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_varyingVarNames_spec__0___redArg(v_e_2096_, v_k_2097_, v_cleanupAnnotations_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_varyingVarNames_spec__0___boxed(lean_object* v_00_u03b1_2106_, lean_object* v_e_2107_, lean_object* v_k_2108_, lean_object* v_cleanupAnnotations_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2115_; lean_object* v_res_2116_; 
v_cleanupAnnotations_boxed_2115_ = lean_unbox(v_cleanupAnnotations_2109_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_varyingVarNames_spec__0(v_00_u03b1_2106_, v_e_2107_, v_k_2108_, v_cleanupAnnotations_boxed_2115_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_);
v_res_2116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2116_, 0, _res.v0);
}
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
lean_dec(v___y_2111_);
lean_dec_ref(v___y_2110_);
return v_res_2116_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_WF_varyingVarNames_spec__1(lean_object* v_msg_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_){
_start:
{
lean_object* v___f_2123_; lean_object* v___x_1163__overap_2124_; lean_object* v___x_2125_; 
v___f_2123_ = ((lean_object*)(l_panic___at___00Lean_Elab_WF_packCalls_spec__1___closed__0));
v___x_1163__overap_2124_ = lean_panic_fn_borrowed(v___f_2123_, v_msg_2117_);
lean_inc(v___y_2121_);
lean_inc_ref(v___y_2120_);
lean_inc(v___y_2119_);
lean_inc_ref(v___y_2118_);
v___x_2125_ = lean_apply_5(v___x_1163__overap_2124_, v___y_2118_, v___y_2119_, v___y_2120_, v___y_2121_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2125_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2125_);
lean_dec_ref(v___x_2125_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_WF_varyingVarNames_spec__1___boxed(lean_object* v_msg_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_){
_start:
{
lean_object* v_res_2132_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_WF_varyingVarNames_spec__1(v_msg_2126_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_);
v_res_2132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2132_, 0, _res.v0);
}
lean_dec(v___y_2130_);
lean_dec_ref(v___y_2129_);
lean_dec(v___y_2128_);
lean_dec_ref(v___y_2127_);
return v_res_2132_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_varyingVarNames___lam__0(lean_object* v_xs_2133_, lean_object* v_x_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_){
_start:
{
lean_object* v___x_2140_; uint8_t v_tag_2141_; 
v___x_2140_ = lean_array_get_size(v_xs_2133_);
v_tag_2141_ = 0;
struct lean_results_1 _res = {v___x_2140_, v_tag_2141_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_varyingVarNames___lam__0___boxed(lean_object* v_xs_2142_, lean_object* v_x_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_){
_start:
{
lean_object* v_res_2149_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_varyingVarNames___lam__0(v_xs_2142_, v_x_2143_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
v_res_2149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2149_, 0, _res.v0);
}
lean_dec(v___y_2147_);
lean_dec_ref(v___y_2146_);
lean_dec(v___y_2145_);
lean_dec_ref(v___y_2144_);
lean_dec_ref(v_x_2143_);
lean_dec_ref(v_xs_2142_);
return v_res_2149_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_varyingVarNames_spec__2___redArg(lean_object* v_as_2150_, size_t v_sz_2151_, size_t v_i_2152_, lean_object* v_b_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_){
_start:
{
lean_object* v_a_2159_; uint8_t v___x_2164_; 
v___x_2164_ = lean_usize_dec_lt(v_i_2152_, v_sz_2151_);
if (v___x_2164_ == 0)
{
uint8_t v_tag_2165_; 
v_tag_2165_ = 0;
struct lean_results_1 _res = {v_b_2153_, v_tag_2165_};
return _res;
}
else
{
lean_object* v_snd_2166_; lean_object* v_fst_2167_; lean_object* v___x_2169_; uint8_t v_isShared_2170_; uint8_t v_isSharedCheck_2204_; 
v_snd_2166_ = lean_ctor_get(v_b_2153_, 1);
v_fst_2167_ = lean_ctor_get(v_b_2153_, 0);
v_isSharedCheck_2204_ = !lean_is_exclusive(v_b_2153_);
if (v_isSharedCheck_2204_ == 0)
{
v___x_2169_ = v_b_2153_;
v_isShared_2170_ = v_isSharedCheck_2204_;
goto v_resetjp_2168_;
}
else
{
lean_inc(v_snd_2166_);
lean_inc(v_fst_2167_);
lean_dec(v_b_2153_);
v___x_2169_ = lean_box(0);
v_isShared_2170_ = v_isSharedCheck_2204_;
goto v_resetjp_2168_;
}
v_resetjp_2168_:
{
lean_object* v_array_2171_; lean_object* v_start_2172_; lean_object* v_stop_2173_; uint8_t v___x_2174_; 
v_array_2171_ = lean_ctor_get(v_snd_2166_, 0);
v_start_2172_ = lean_ctor_get(v_snd_2166_, 1);
v_stop_2173_ = lean_ctor_get(v_snd_2166_, 2);
v___x_2174_ = lean_nat_dec_lt(v_start_2172_, v_stop_2173_);
if (v___x_2174_ == 0)
{
lean_object* v___x_2176_; 
if (v_isShared_2170_ == 0)
{
v___x_2176_ = v___x_2169_;
goto v_reusejp_2175_;
}
else
{
lean_object* v_reuseFailAlloc_2178_; 
v_reuseFailAlloc_2178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2178_, 0, v_fst_2167_);
lean_ctor_set(v_reuseFailAlloc_2178_, 1, v_snd_2166_);
v___x_2176_ = v_reuseFailAlloc_2178_;
goto v_reusejp_2175_;
}
v_reusejp_2175_:
{
uint8_t v_tag_2177_; 
v_tag_2177_ = 0;
struct lean_results_1 _res = {v___x_2176_, v_tag_2177_};
return _res;
}
}
else
{
lean_object* v___x_2180_; uint8_t v_isShared_2181_; uint8_t v_isSharedCheck_2200_; 
lean_inc(v_stop_2173_);
lean_inc(v_start_2172_);
lean_inc_ref(v_array_2171_);
v_isSharedCheck_2200_ = !lean_is_exclusive(v_snd_2166_);
if (v_isSharedCheck_2200_ == 0)
{
lean_object* v_unused_2201_; lean_object* v_unused_2202_; lean_object* v_unused_2203_; 
v_unused_2201_ = lean_ctor_get(v_snd_2166_, 2);
lean_dec(v_unused_2201_);
v_unused_2202_ = lean_ctor_get(v_snd_2166_, 1);
lean_dec(v_unused_2202_);
v_unused_2203_ = lean_ctor_get(v_snd_2166_, 0);
lean_dec(v_unused_2203_);
v___x_2180_ = v_snd_2166_;
v_isShared_2181_ = v_isSharedCheck_2200_;
goto v_resetjp_2179_;
}
else
{
lean_dec(v_snd_2166_);
v___x_2180_ = lean_box(0);
v_isShared_2181_ = v_isSharedCheck_2200_;
goto v_resetjp_2179_;
}
v_resetjp_2179_:
{
lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2186_; 
v___x_2182_ = lean_array_fget(v_array_2171_, v_start_2172_);
v___x_2183_ = lean_unsigned_to_nat(1u);
v___x_2184_ = lean_nat_add(v_start_2172_, v___x_2183_);
lean_dec(v_start_2172_);
if (v_isShared_2181_ == 0)
{
lean_ctor_set(v___x_2180_, 1, v___x_2184_);
v___x_2186_ = v___x_2180_;
goto v_reusejp_2185_;
}
else
{
lean_object* v_reuseFailAlloc_2199_; 
v_reuseFailAlloc_2199_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2199_, 0, v_array_2171_);
lean_ctor_set(v_reuseFailAlloc_2199_, 1, v___x_2184_);
lean_ctor_set(v_reuseFailAlloc_2199_, 2, v_stop_2173_);
v___x_2186_ = v_reuseFailAlloc_2199_;
goto v_reusejp_2185_;
}
v_reusejp_2185_:
{
if (!lean_is_scalar(v___x_2182_))
{
lean_object* v___x_2197_; 
lean_dec_ref_known(v___x_2182_, 1);
if (v_isShared_2170_ == 0)
{
lean_ctor_set(v___x_2169_, 1, v___x_2186_);
v___x_2197_ = v___x_2169_;
goto v_reusejp_2196_;
}
else
{
lean_object* v_reuseFailAlloc_2198_; 
v_reuseFailAlloc_2198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2198_, 0, v_fst_2167_);
lean_ctor_set(v_reuseFailAlloc_2198_, 1, v___x_2186_);
v___x_2197_ = v_reuseFailAlloc_2198_;
goto v_reusejp_2196_;
}
v_reusejp_2196_:
{
v_a_2159_ = v___x_2197_;
goto v___jp_2158_;
}
}
else
{
lean_object* v_a_2187_; lean_object* v___x_2188_; lean_object* v___y_2189_; uint8_t v___y_2190_; 
v_a_2187_ = lean_array_uget_borrowed(v_as_2150_, v_i_2152_);
v___x_2188_ = l_Lean_Expr_fvarId_x21(v_a_2187_);
{
struct lean_results_1 _res = l_Lean_FVarId_getUserName___redArg(v___x_2188_, v___y_2154_, v___y_2155_, v___y_2156_);
v___y_2189_ = _res.v0;
v___y_2190_ = _res.v1;
}
if (v___y_2190_ == 0)
{
lean_object* v___x_2191_; lean_object* v___x_2193_; 
v___x_2191_ = lean_array_push(v_fst_2167_, v___y_2189_);
if (v_isShared_2170_ == 0)
{
lean_ctor_set(v___x_2169_, 1, v___x_2186_);
lean_ctor_set(v___x_2169_, 0, v___x_2191_);
v___x_2193_ = v___x_2169_;
goto v_reusejp_2192_;
}
else
{
lean_object* v_reuseFailAlloc_2194_; 
v_reuseFailAlloc_2194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2194_, 0, v___x_2191_);
lean_ctor_set(v_reuseFailAlloc_2194_, 1, v___x_2186_);
v___x_2193_ = v_reuseFailAlloc_2194_;
goto v_reusejp_2192_;
}
v_reusejp_2192_:
{
v_a_2159_ = v___x_2193_;
goto v___jp_2158_;
}
}
else
{
uint8_t v_tag_2195_; 
lean_dec_ref(v___x_2186_);
lean_del_object(v___x_2169_);
lean_dec(v_fst_2167_);
v_tag_2195_ = 1;
struct lean_results_1 _res = {v___y_2189_, v_tag_2195_};
return _res;
}
}
}
}
}
}
}
v___jp_2158_:
{
size_t v___x_2160_; size_t v___x_2161_; 
v___x_2160_ = ((size_t)1ULL);
v___x_2161_ = lean_usize_add(v_i_2152_, v___x_2160_);
v_i_2152_ = v___x_2161_;
v_b_2153_ = v_a_2159_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_varyingVarNames_spec__2___redArg___boxed(lean_object* v_as_2205_, lean_object* v_sz_2206_, lean_object* v_i_2207_, lean_object* v_b_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_){
_start:
{
size_t v_sz_boxed_2213_; size_t v_i_boxed_2214_; lean_object* v_res_2215_; 
v_sz_boxed_2213_ = lean_unbox_usize(v_sz_2206_);
lean_dec(v_sz_2206_);
v_i_boxed_2214_ = lean_unbox_usize(v_i_2207_);
lean_dec(v_i_2207_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_varyingVarNames_spec__2___redArg(v_as_2205_, v_sz_boxed_2213_, v_i_boxed_2214_, v_b_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v_res_2215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2215_, 0, _res.v0);
}
lean_dec(v___y_2211_);
lean_dec_ref(v___y_2210_);
lean_dec_ref(v___y_2209_);
lean_dec_ref(v_as_2205_);
return v_res_2215_;
}
}
static lean_object* _init_l_Lean_Elab_WF_varyingVarNames___lam__1___closed__2(void){
_start:
{
lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; 
v___x_2218_ = ((lean_object*)(l_Lean_Elab_WF_varyingVarNames___lam__1___closed__1));
v___x_2219_ = lean_unsigned_to_nat(4u);
v___x_2220_ = lean_unsigned_to_nat(121u);
v___x_2221_ = ((lean_object*)(l_Lean_Elab_WF_varyingVarNames___lam__1___closed__0));
v___x_2222_ = ((lean_object*)(l_Lean_Elab_WF_packCalls___lam__2___closed__0));
v___x_2223_ = l_mkPanicMessageWithDecl(v___x_2222_, v___x_2221_, v___x_2220_, v___x_2219_, v___x_2218_);
return v___x_2223_;
}
}
static lean_object* _init_l_Lean_Elab_WF_varyingVarNames___lam__1___closed__4(void){
_start:
{
lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; 
v___x_2225_ = ((lean_object*)(l_Lean_Elab_WF_varyingVarNames___lam__1___closed__3));
v___x_2226_ = lean_unsigned_to_nat(4u);
v___x_2227_ = lean_unsigned_to_nat(122u);
v___x_2228_ = ((lean_object*)(l_Lean_Elab_WF_varyingVarNames___lam__1___closed__0));
v___x_2229_ = ((lean_object*)(l_Lean_Elab_WF_packCalls___lam__2___closed__0));
v___x_2230_ = l_mkPanicMessageWithDecl(v___x_2229_, v___x_2228_, v___x_2227_, v___x_2226_, v___x_2225_);
return v___x_2230_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_varyingVarNames___lam__1(lean_object* v_a_2233_, lean_object* v_fixedParamPerms_2234_, lean_object* v___x_2235_, lean_object* v_preDefIdx_2236_, lean_object* v_xs_2237_, lean_object* v_x_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_){
_start:
{
lean_object* v___x_2244_; uint8_t v___x_2245_; 
v___x_2244_ = lean_array_get_size(v_xs_2237_);
v___x_2245_ = lean_nat_dec_eq(v___x_2244_, v_a_2233_);
if (v___x_2245_ == 0)
{
lean_object* v___x_2246_; 
v___x_2246_ = lean_obj_once(&l_Lean_Elab_WF_varyingVarNames___lam__1___closed__2, &l_Lean_Elab_WF_varyingVarNames___lam__1___closed__2_once, _init_l_Lean_Elab_WF_varyingVarNames___lam__1___closed__2);
return l_panic___at___00Lean_Elab_WF_varyingVarNames_spec__1(v___x_2246_, v___y_2239_, v___y_2240_, v___y_2241_, v___y_2242_);
}
else
{
lean_object* v_perms_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; uint8_t v___x_2252_; 
v_perms_2249_ = lean_ctor_get(v_fixedParamPerms_2234_, 1);
v___x_2250_ = lean_array_get_borrowed(v___x_2235_, v_perms_2249_, v_preDefIdx_2236_);
v___x_2251_ = lean_array_get_size(v___x_2250_);
v___x_2252_ = lean_nat_dec_eq(v___x_2251_, v_a_2233_);
if (v___x_2252_ == 0)
{
lean_object* v___x_2253_; 
v___x_2253_ = lean_obj_once(&l_Lean_Elab_WF_varyingVarNames___lam__1___closed__4, &l_Lean_Elab_WF_varyingVarNames___lam__1___closed__4_once, _init_l_Lean_Elab_WF_varyingVarNames___lam__1___closed__4);
return l_panic___at___00Lean_Elab_WF_varyingVarNames_spec__1(v___x_2253_, v___y_2239_, v___y_2240_, v___y_2241_, v___y_2242_);
}
else
{
lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; size_t v_sz_2260_; size_t v___x_2261_; lean_object* v___y_2262_; uint8_t v___y_2263_; 
v___x_2256_ = lean_unsigned_to_nat(0u);
v___x_2257_ = ((lean_object*)(l_Lean_Elab_WF_varyingVarNames___lam__1___closed__5));
lean_inc(v___x_2250_);
v___x_2258_ = l_Array_toSubarray___redArg(v___x_2250_, v___x_2256_, v___x_2251_);
v___x_2259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2259_, 0, v___x_2257_);
lean_ctor_set(v___x_2259_, 1, v___x_2258_);
v_sz_2260_ = lean_array_size(v_xs_2237_);
v___x_2261_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_varyingVarNames_spec__2___redArg(v_xs_2237_, v_sz_2260_, v___x_2261_, v___x_2259_, v___y_2239_, v___y_2241_, v___y_2242_);
v___y_2262_ = _res.v0;
v___y_2263_ = _res.v1;
}
if (v___y_2263_ == 0)
{
lean_object* v_fst_2264_; uint8_t v_tag_2265_; 
v_fst_2264_ = lean_ctor_get(v___y_2262_, 0);
lean_inc(v_fst_2264_);
lean_dec(v___y_2262_);
v_tag_2265_ = 0;
struct lean_results_1 _res = {v_fst_2264_, v_tag_2265_};
return _res;
}
else
{
uint8_t v_tag_2266_; 
v_tag_2266_ = 1;
struct lean_results_1 _res = {v___y_2262_, v_tag_2266_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_varyingVarNames___lam__1___boxed(lean_object* v_a_2267_, lean_object* v_fixedParamPerms_2268_, lean_object* v___x_2269_, lean_object* v_preDefIdx_2270_, lean_object* v_xs_2271_, lean_object* v_x_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_){
_start:
{
lean_object* v_res_2278_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_varyingVarNames___lam__1(v_a_2267_, v_fixedParamPerms_2268_, v___x_2269_, v_preDefIdx_2270_, v_xs_2271_, v_x_2272_, v___y_2273_, v___y_2274_, v___y_2275_, v___y_2276_);
v_res_2278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2278_, 0, _res.v0);
}
lean_dec(v___y_2276_);
lean_dec_ref(v___y_2275_);
lean_dec(v___y_2274_);
lean_dec_ref(v___y_2273_);
lean_dec_ref(v_x_2272_);
lean_dec_ref(v_xs_2271_);
lean_dec(v_preDefIdx_2270_);
lean_dec_ref(v___x_2269_);
lean_dec_ref(v_fixedParamPerms_2268_);
lean_dec(v_a_2267_);
return v_res_2278_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_varyingVarNames(lean_object* v_fixedParamPerms_2280_, lean_object* v_preDefIdx_2281_, lean_object* v_preDef_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_){
_start:
{
lean_object* v_type_2288_; lean_object* v_value_2289_; lean_object* v___f_2290_; lean_object* v___x_2291_; uint8_t v___x_2292_; lean_object* v___y_2293_; uint8_t v___y_2294_; 
v_type_2288_ = lean_ctor_get(v_preDef_2282_, 6);
lean_inc_ref(v_type_2288_);
v_value_2289_ = lean_ctor_get(v_preDef_2282_, 7);
lean_inc_ref(v_value_2289_);
lean_dec_ref(v_preDef_2282_);
v___f_2290_ = ((lean_object*)(l_Lean_Elab_WF_varyingVarNames___closed__0));
v___x_2291_ = lean_obj_once(&l_Lean_Elab_WF_packCalls___closed__1, &l_Lean_Elab_WF_packCalls___closed__1_once, _init_l_Lean_Elab_WF_packCalls___closed__1);
v___x_2292_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_WF_varyingVarNames_spec__0___redArg(v_value_2289_, v___f_2290_, v___x_2292_, v_a_2283_, v_a_2284_, v_a_2285_, v_a_2286_);
v___y_2293_ = _res.v0;
v___y_2294_ = _res.v1;
}
if (v___y_2294_ == 0)
{
lean_object* v___f_2295_; lean_object* v___x_2296_; 
lean_inc(v___y_2293_);
v___f_2295_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_varyingVarNames___lam__1___boxed), 11, 4);
lean_closure_set(v___f_2295_, 0, v___y_2293_);
lean_closure_set(v___f_2295_, 1, v_fixedParamPerms_2280_);
lean_closure_set(v___f_2295_, 2, v___x_2291_);
lean_closure_set(v___f_2295_, 3, v_preDefIdx_2281_);
v___x_2296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2296_, 0, v___y_2293_);
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___redArg(v_type_2288_, v___x_2296_, v___f_2295_, v___x_2292_, v___x_2292_, v_a_2283_, v_a_2284_, v_a_2285_, v_a_2286_);
}
else
{
uint8_t v_tag_2299_; 
lean_dec_ref(v_type_2288_);
lean_dec(v_preDefIdx_2281_);
lean_dec_ref(v_fixedParamPerms_2280_);
v_tag_2299_ = 1;
struct lean_results_1 _res = {v___y_2293_, v_tag_2299_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_varyingVarNames___boxed(lean_object* v_fixedParamPerms_2300_, lean_object* v_preDefIdx_2301_, lean_object* v_preDef_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_){
_start:
{
lean_object* v_res_2308_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_varyingVarNames(v_fixedParamPerms_2300_, v_preDefIdx_2301_, v_preDef_2302_, v_a_2303_, v_a_2304_, v_a_2305_, v_a_2306_);
v_res_2308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2308_, 0, _res.v0);
}
lean_dec(v_a_2306_);
lean_dec_ref(v_a_2305_);
lean_dec(v_a_2304_);
lean_dec_ref(v_a_2303_);
return v_res_2308_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_varyingVarNames_spec__2(lean_object* v_as_2309_, size_t v_sz_2310_, size_t v_i_2311_, lean_object* v_b_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_varyingVarNames_spec__2___redArg(v_as_2309_, v_sz_2310_, v_i_2311_, v_b_2312_, v___y_2313_, v___y_2315_, v___y_2316_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_varyingVarNames_spec__2___boxed(lean_object* v_as_2320_, lean_object* v_sz_2321_, lean_object* v_i_2322_, lean_object* v_b_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_){
_start:
{
size_t v_sz_boxed_2329_; size_t v_i_boxed_2330_; lean_object* v_res_2331_; 
v_sz_boxed_2329_ = lean_unbox_usize(v_sz_2321_);
lean_dec(v_sz_2321_);
v_i_boxed_2330_ = lean_unbox_usize(v_i_2322_);
lean_dec(v_i_2322_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_varyingVarNames_spec__2(v_as_2320_, v_sz_boxed_2329_, v_i_boxed_2330_, v_b_2323_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_);
v_res_2331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2331_, 0, _res.v0);
}
lean_dec(v___y_2327_);
lean_dec_ref(v___y_2326_);
lean_dec(v___y_2325_);
lean_dec_ref(v___y_2324_);
lean_dec_ref(v_as_2320_);
return v_res_2331_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__0(lean_object* v_msg_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_){
_start:
{
lean_object* v___f_2338_; lean_object* v___x_1311__overap_2339_; lean_object* v___x_2340_; 
v___f_2338_ = ((lean_object*)(l_panic___at___00Lean_Elab_WF_packCalls_spec__1___closed__0));
v___x_1311__overap_2339_ = lean_panic_fn_borrowed(v___f_2338_, v_msg_2332_);
lean_inc(v___y_2336_);
lean_inc_ref(v___y_2335_);
lean_inc(v___y_2334_);
lean_inc_ref(v___y_2333_);
v___x_2340_ = lean_apply_5(v___x_1311__overap_2339_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2340_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2340_);
lean_dec_ref(v___x_2340_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__0___boxed(lean_object* v_msg_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_){
_start:
{
lean_object* v_res_2347_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__0(v_msg_2341_, v___y_2342_, v___y_2343_, v___y_2344_, v___y_2345_);
v_res_2347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2347_, 0, _res.v0);
}
lean_dec(v___y_2345_);
lean_dec_ref(v___y_2344_);
lean_dec(v___y_2343_);
lean_dec_ref(v___y_2342_);
return v_res_2347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__1(lean_object* v_cls_2351_, lean_object* v_msg_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_){
_start:
{
lean_object* v_ref_2358_; lean_object* v___y_2359_; uint8_t v___y_2360_; lean_object* v___x_2361_; lean_object* v_traceState_2362_; lean_object* v_env_2363_; lean_object* v_nextMacroScope_2364_; lean_object* v_ngen_2365_; lean_object* v_auxDeclNGen_2366_; lean_object* v_cache_2367_; lean_object* v_recordedDeps_2368_; lean_object* v_messages_2369_; lean_object* v_infoState_2370_; lean_object* v_snapshotTasks_2371_; lean_object* v___x_2373_; uint8_t v_isShared_2374_; uint8_t v_isSharedCheck_2399_; 
v_ref_2358_ = lean_ctor_get(v___y_2355_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_WF_withAppN_spec__0_spec__0(v_msg_2352_, v___y_2353_, v___y_2354_, v___y_2355_, v___y_2356_);
v___y_2359_ = _res.v0;
v___y_2360_ = _res.v1;
}
v___x_2361_ = lean_st_ref_take(v___y_2356_);
v_traceState_2362_ = lean_ctor_get(v___x_2361_, 4);
v_env_2363_ = lean_ctor_get(v___x_2361_, 0);
v_nextMacroScope_2364_ = lean_ctor_get(v___x_2361_, 1);
v_ngen_2365_ = lean_ctor_get(v___x_2361_, 2);
v_auxDeclNGen_2366_ = lean_ctor_get(v___x_2361_, 3);
v_cache_2367_ = lean_ctor_get(v___x_2361_, 5);
v_recordedDeps_2368_ = lean_ctor_get(v___x_2361_, 6);
v_messages_2369_ = lean_ctor_get(v___x_2361_, 7);
v_infoState_2370_ = lean_ctor_get(v___x_2361_, 8);
v_snapshotTasks_2371_ = lean_ctor_get(v___x_2361_, 9);
v_isSharedCheck_2399_ = !lean_is_exclusive(v___x_2361_);
if (v_isSharedCheck_2399_ == 0)
{
v___x_2373_ = v___x_2361_;
v_isShared_2374_ = v_isSharedCheck_2399_;
goto v_resetjp_2372_;
}
else
{
lean_inc(v_snapshotTasks_2371_);
lean_inc(v_infoState_2370_);
lean_inc(v_messages_2369_);
lean_inc(v_recordedDeps_2368_);
lean_inc(v_cache_2367_);
lean_inc(v_traceState_2362_);
lean_inc(v_auxDeclNGen_2366_);
lean_inc(v_ngen_2365_);
lean_inc(v_nextMacroScope_2364_);
lean_inc(v_env_2363_);
lean_dec(v___x_2361_);
v___x_2373_ = lean_box(0);
v_isShared_2374_ = v_isSharedCheck_2399_;
goto v_resetjp_2372_;
}
v_resetjp_2372_:
{
uint64_t v_tid_2375_; lean_object* v_traces_2376_; lean_object* v___x_2378_; uint8_t v_isShared_2379_; uint8_t v_isSharedCheck_2398_; 
v_tid_2375_ = lean_ctor_get_uint64(v_traceState_2362_, sizeof(void*)*1);
v_traces_2376_ = lean_ctor_get(v_traceState_2362_, 0);
v_isSharedCheck_2398_ = !lean_is_exclusive(v_traceState_2362_);
if (v_isSharedCheck_2398_ == 0)
{
v___x_2378_ = v_traceState_2362_;
v_isShared_2379_ = v_isSharedCheck_2398_;
goto v_resetjp_2377_;
}
else
{
lean_inc(v_traces_2376_);
lean_dec(v_traceState_2362_);
v___x_2378_ = lean_box(0);
v_isShared_2379_ = v_isSharedCheck_2398_;
goto v_resetjp_2377_;
}
v_resetjp_2377_:
{
lean_object* v___x_2380_; lean_object* v___x_2381_; double v___x_2382_; uint8_t v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2391_; 
v___x_2380_ = lean_box(0);
v___x_2381_ = lean_box(0);
v___x_2382_ = lean_float_of_bits(0ULL);
v___x_2383_ = 0;
v___x_2384_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__1___closed__0));
v___x_2385_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2385_, 0, v_cls_2351_);
lean_ctor_set(v___x_2385_, 1, v___x_2381_);
lean_ctor_set(v___x_2385_, 2, v___x_2384_);
lean_ctor_set_float(v___x_2385_, sizeof(void*)*3, v___x_2382_);
lean_ctor_set_float(v___x_2385_, sizeof(void*)*3 + 8, v___x_2382_);
lean_ctor_set_uint8(v___x_2385_, sizeof(void*)*3 + 16, v___x_2383_);
v___x_2386_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__1___closed__1));
v___x_2387_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2387_, 0, v___x_2385_);
lean_ctor_set(v___x_2387_, 1, v___y_2359_);
lean_ctor_set(v___x_2387_, 2, v___x_2386_);
lean_inc(v_ref_2358_);
v___x_2388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2388_, 0, v_ref_2358_);
lean_ctor_set(v___x_2388_, 1, v___x_2387_);
v___x_2389_ = l_Lean_PersistentArray_push___redArg(v_traces_2376_, v___x_2388_);
if (v_isShared_2379_ == 0)
{
lean_ctor_set(v___x_2378_, 0, v___x_2389_);
v___x_2391_ = v___x_2378_;
goto v_reusejp_2390_;
}
else
{
lean_object* v_reuseFailAlloc_2397_; 
v_reuseFailAlloc_2397_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2397_, 0, v___x_2389_);
lean_ctor_set_uint64(v_reuseFailAlloc_2397_, sizeof(void*)*1, v_tid_2375_);
v___x_2391_ = v_reuseFailAlloc_2397_;
goto v_reusejp_2390_;
}
v_reusejp_2390_:
{
lean_object* v___x_2393_; 
if (v_isShared_2374_ == 0)
{
lean_ctor_set(v___x_2373_, 4, v___x_2391_);
v___x_2393_ = v___x_2373_;
goto v_reusejp_2392_;
}
else
{
lean_object* v_reuseFailAlloc_2396_; 
v_reuseFailAlloc_2396_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2396_, 0, v_env_2363_);
lean_ctor_set(v_reuseFailAlloc_2396_, 1, v_nextMacroScope_2364_);
lean_ctor_set(v_reuseFailAlloc_2396_, 2, v_ngen_2365_);
lean_ctor_set(v_reuseFailAlloc_2396_, 3, v_auxDeclNGen_2366_);
lean_ctor_set(v_reuseFailAlloc_2396_, 4, v___x_2391_);
lean_ctor_set(v_reuseFailAlloc_2396_, 5, v_cache_2367_);
lean_ctor_set(v_reuseFailAlloc_2396_, 6, v_recordedDeps_2368_);
lean_ctor_set(v_reuseFailAlloc_2396_, 7, v_messages_2369_);
lean_ctor_set(v_reuseFailAlloc_2396_, 8, v_infoState_2370_);
lean_ctor_set(v_reuseFailAlloc_2396_, 9, v_snapshotTasks_2371_);
v___x_2393_ = v_reuseFailAlloc_2396_;
goto v_reusejp_2392_;
}
v_reusejp_2392_:
{
lean_object* v___x_2394_; uint8_t v_tag_2395_; 
v___x_2394_ = lean_st_ref_put(v___y_2356_, v___x_2393_);
v_tag_2395_ = 0;
struct lean_results_1 _res = {v___x_2380_, v_tag_2395_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__1___boxed(lean_object* v_cls_2400_, lean_object* v_msg_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_){
_start:
{
lean_object* v_res_2407_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__1(v_cls_2400_, v_msg_2401_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_);
v_res_2407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2407_, 0, _res.v0);
}
lean_dec(v___y_2405_);
lean_dec_ref(v___y_2404_);
lean_dec(v___y_2403_);
lean_dec_ref(v___y_2402_);
return v_res_2407_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; 
v___x_2410_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___closed__1));
v___x_2411_ = lean_unsigned_to_nat(8u);
v___x_2412_ = lean_unsigned_to_nat(137u);
v___x_2413_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___closed__0));
v___x_2414_ = ((lean_object*)(l_Lean_Elab_WF_packCalls___lam__2___closed__0));
v___x_2415_ = l_mkPanicMessageWithDecl(v___x_2414_, v___x_2413_, v___x_2412_, v___x_2411_, v___x_2410_);
return v___x_2415_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0(lean_object* v___x_2416_, lean_object* v_unaryPreDefNonRec_2417_, lean_object* v___x_2418_, lean_object* v_us_2419_, lean_object* v_argsPacker_2420_, lean_object* v___x_2421_, lean_object* v_params_2422_, lean_object* v_x_2423_, lean_object* v___y_2424_, lean_object* v___y_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_){
_start:
{
lean_object* v___x_2429_; uint8_t v___x_2430_; 
v___x_2429_ = lean_array_get_size(v_params_2422_);
v___x_2430_ = lean_nat_dec_eq(v___x_2416_, v___x_2429_);
if (v___x_2430_ == 0)
{
lean_object* v___x_2431_; 
lean_dec(v___x_2421_);
lean_dec(v_us_2419_);
lean_dec_ref(v_unaryPreDefNonRec_2417_);
v___x_2431_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___closed__2, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___closed__2);
return l_panic___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__0(v___x_2431_, v___y_2424_, v___y_2425_, v___y_2426_, v___y_2427_);
}
else
{
lean_object* v_declName_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___y_2439_; uint8_t v___y_2440_; 
v_declName_2434_ = lean_ctor_get(v_unaryPreDefNonRec_2417_, 3);
lean_inc(v_declName_2434_);
lean_dec_ref(v_unaryPreDefNonRec_2417_);
v___x_2435_ = l_Lean_Elab_FixedParamPerm_pickFixed___redArg(v___x_2418_, v_params_2422_);
v___x_2436_ = l_Lean_Elab_FixedParamPerm_pickVarying___redArg(v___x_2418_, v_params_2422_);
v___x_2437_ = l_Lean_mkConst(v_declName_2434_, v_us_2419_);
v___x_2438_ = l_Lean_mkAppN(v___x_2437_, v___x_2435_);
lean_dec_ref(v___x_2435_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_curryProj(v_argsPacker_2420_, v___x_2438_, v___x_2421_, v___y_2424_, v___y_2425_, v___y_2426_, v___y_2427_);
v___y_2439_ = _res.v0;
v___y_2440_ = _res.v1;
}
if (v___y_2440_ == 0)
{
lean_object* v___x_2441_; uint8_t v___x_2442_; uint8_t v___x_2443_; 
v___x_2441_ = l_Lean_Expr_beta(v___y_2439_, v___x_2436_);
v___x_2442_ = 0;
v___x_2443_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_params_2422_, v___x_2441_, v___x_2442_, v___x_2430_, v___x_2442_, v___x_2430_, v___x_2443_, v___y_2424_, v___y_2425_, v___y_2426_, v___y_2427_);
}
else
{
lean_dec_ref(v___x_2436_);
struct lean_results_1 _res = {v___y_2439_, v___y_2440_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___boxed(lean_object* v___x_2446_, lean_object* v_unaryPreDefNonRec_2447_, lean_object* v___x_2448_, lean_object* v_us_2449_, lean_object* v_argsPacker_2450_, lean_object* v___x_2451_, lean_object* v_params_2452_, lean_object* v_x_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_, lean_object* v___y_2458_){
_start:
{
lean_object* v_res_2459_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0(v___x_2446_, v_unaryPreDefNonRec_2447_, v___x_2448_, v_us_2449_, v_argsPacker_2450_, v___x_2451_, v_params_2452_, v_x_2453_, v___y_2454_, v___y_2455_, v___y_2456_, v___y_2457_);
v_res_2459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2459_, 0, _res.v0);
}
lean_dec(v___y_2457_);
lean_dec_ref(v___y_2456_);
lean_dec(v___y_2455_);
lean_dec_ref(v___y_2454_);
lean_dec_ref(v_x_2453_);
lean_dec_ref(v_params_2452_);
lean_dec_ref(v_argsPacker_2450_);
lean_dec_ref(v___x_2448_);
lean_dec(v___x_2446_);
return v_res_2459_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__6(void){
_start:
{
lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; 
v___x_2470_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__3));
v___x_2471_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__5));
v___x_2472_ = l_Lean_Name_append(v___x_2471_, v___x_2470_);
return v___x_2472_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__8(void){
_start:
{
lean_object* v___x_2474_; lean_object* v___x_2475_; 
v___x_2474_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__7));
v___x_2475_ = l_Lean_stringToMessageData(v___x_2474_);
return v___x_2475_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg(lean_object* v_fixedParamPerms_2476_, lean_object* v_unaryPreDefNonRec_2477_, lean_object* v_us_2478_, lean_object* v_argsPacker_2479_, size_t v_sz_2480_, size_t v_i_2481_, lean_object* v_bs_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_){
_start:
{
uint8_t v___x_2488_; 
v___x_2488_ = lean_usize_dec_lt(v_i_2481_, v_sz_2480_);
if (v___x_2488_ == 0)
{
uint8_t v_tag_2489_; 
lean_dec_ref(v_argsPacker_2479_);
lean_dec(v_us_2478_);
lean_dec_ref(v_unaryPreDefNonRec_2477_);
v_tag_2489_ = 0;
struct lean_results_1 _res = {v_bs_2482_, v_tag_2489_};
return _res;
}
else
{
lean_object* v_v_2490_; lean_object* v_perms_2491_; lean_object* v_ref_2492_; uint8_t v_kind_2493_; lean_object* v_levelParams_2494_; lean_object* v_modifiers_2495_; lean_object* v_declName_2496_; lean_object* v_binders_2497_; lean_object* v_numSectionVars_2498_; lean_object* v_type_2499_; lean_object* v_termination_2500_; lean_object* v___x_2502_; uint8_t v_isShared_2503_; uint8_t v_isSharedCheck_2540_; 
v_v_2490_ = lean_array_uget(v_bs_2482_, v_i_2481_);
v_perms_2491_ = lean_ctor_get(v_fixedParamPerms_2476_, 1);
v_ref_2492_ = lean_ctor_get(v_v_2490_, 0);
v_kind_2493_ = lean_ctor_get_uint8(v_v_2490_, sizeof(void*)*9);
v_levelParams_2494_ = lean_ctor_get(v_v_2490_, 1);
v_modifiers_2495_ = lean_ctor_get(v_v_2490_, 2);
v_declName_2496_ = lean_ctor_get(v_v_2490_, 3);
v_binders_2497_ = lean_ctor_get(v_v_2490_, 4);
v_numSectionVars_2498_ = lean_ctor_get(v_v_2490_, 5);
v_type_2499_ = lean_ctor_get(v_v_2490_, 6);
v_termination_2500_ = lean_ctor_get(v_v_2490_, 8);
v_isSharedCheck_2540_ = !lean_is_exclusive(v_v_2490_);
if (v_isSharedCheck_2540_ == 0)
{
lean_object* v_unused_2541_; 
v_unused_2541_ = lean_ctor_get(v_v_2490_, 7);
lean_dec(v_unused_2541_);
v___x_2502_ = v_v_2490_;
v_isShared_2503_ = v_isSharedCheck_2540_;
goto v_resetjp_2501_;
}
else
{
lean_inc(v_termination_2500_);
lean_inc(v_type_2499_);
lean_inc(v_numSectionVars_2498_);
lean_inc(v_binders_2497_);
lean_inc(v_declName_2496_);
lean_inc(v_modifiers_2495_);
lean_inc(v_levelParams_2494_);
lean_inc(v_ref_2492_);
lean_dec(v_v_2490_);
v___x_2502_ = lean_box(0);
v_isShared_2503_ = v_isSharedCheck_2540_;
goto v_resetjp_2501_;
}
v_resetjp_2501_:
{
lean_object* v___x_2504_; lean_object* v_bs_x27_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___f_2510_; lean_object* v___x_2511_; uint8_t v___x_2512_; lean_object* v___y_2513_; uint8_t v___y_2514_; 
v___x_2504_ = lean_unsigned_to_nat(0u);
v_bs_x27_2505_ = lean_array_uset(v_bs_2482_, v_i_2481_, v___x_2504_);
v___x_2506_ = lean_obj_once(&l_Lean_Elab_WF_packCalls___closed__1, &l_Lean_Elab_WF_packCalls___closed__1_once, _init_l_Lean_Elab_WF_packCalls___closed__1);
v___x_2507_ = lean_usize_to_nat(v_i_2481_);
v___x_2508_ = lean_array_get_borrowed(v___x_2506_, v_perms_2491_, v___x_2507_);
v___x_2509_ = lean_array_get_size(v___x_2508_);
lean_inc_ref(v_argsPacker_2479_);
lean_inc(v_us_2478_);
lean_inc(v___x_2508_);
lean_inc_ref(v_unaryPreDefNonRec_2477_);
v___f_2510_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___lam__0___boxed), 13, 6);
lean_closure_set(v___f_2510_, 0, v___x_2509_);
lean_closure_set(v___f_2510_, 1, v_unaryPreDefNonRec_2477_);
lean_closure_set(v___f_2510_, 2, v___x_2508_);
lean_closure_set(v___f_2510_, 3, v_us_2478_);
lean_closure_set(v___f_2510_, 4, v_argsPacker_2479_);
lean_closure_set(v___f_2510_, 5, v___x_2507_);
v___x_2511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2511_, 0, v___x_2509_);
v___x_2512_ = 0;
lean_inc_ref(v_type_2499_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_withAppN_spec__1___redArg(v_type_2499_, v___x_2511_, v___f_2510_, v___x_2512_, v___x_2512_, v___y_2483_, v___y_2484_, v___y_2485_, v___y_2486_);
v___y_2513_ = _res.v0;
v___y_2514_ = _res.v1;
}
if (v___y_2514_ == 0)
{
lean_object* v_toCold_2524_; lean_object* v_options_2525_; uint8_t v_hasTrace_2526_; 
v_toCold_2524_ = lean_ctor_get(v___y_2485_, 0);
v_options_2525_ = lean_ctor_get(v_toCold_2524_, 2);
v_hasTrace_2526_ = lean_ctor_get_uint8(v_options_2525_, sizeof(void*)*1);
if (v_hasTrace_2526_ == 0)
{
goto v___jp_2515_;
}
else
{
lean_object* v_inheritedTraceOptions_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; uint8_t v___x_2530_; 
v_inheritedTraceOptions_2527_ = lean_ctor_get(v_toCold_2524_, 11);
v___x_2528_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__3));
v___x_2529_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__6, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__6);
v___x_2530_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2527_, v_options_2525_, v___x_2529_);
if (v___x_2530_ == 0)
{
goto v___jp_2515_;
}
else
{
lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___y_2536_; uint8_t v___y_2537_; 
lean_inc(v_declName_2496_);
v___x_2531_ = l_Lean_MessageData_ofName(v_declName_2496_);
v___x_2532_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__8, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___closed__8);
v___x_2533_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2533_, 0, v___x_2531_);
lean_ctor_set(v___x_2533_, 1, v___x_2532_);
lean_inc(v___y_2513_);
v___x_2534_ = l_Lean_MessageData_ofExpr(v___y_2513_);
v___x_2535_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2535_, 0, v___x_2533_);
lean_ctor_set(v___x_2535_, 1, v___x_2534_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__1(v___x_2528_, v___x_2535_, v___y_2483_, v___y_2484_, v___y_2485_, v___y_2486_);
v___y_2536_ = _res.v0;
v___y_2537_ = _res.v1;
}
if (v___y_2537_ == 0)
{
lean_dec(v___y_2536_);
goto v___jp_2515_;
}
else
{
uint8_t v_tag_2538_; 
lean_dec(v___y_2513_);
lean_dec_ref(v_bs_x27_2505_);
lean_del_object(v___x_2502_);
lean_dec_ref(v_termination_2500_);
lean_dec_ref(v_type_2499_);
lean_dec(v_numSectionVars_2498_);
lean_dec(v_binders_2497_);
lean_dec(v_declName_2496_);
lean_dec_ref(v_modifiers_2495_);
lean_dec(v_levelParams_2494_);
lean_dec(v_ref_2492_);
lean_dec_ref(v_argsPacker_2479_);
lean_dec(v_us_2478_);
lean_dec_ref(v_unaryPreDefNonRec_2477_);
v_tag_2538_ = 1;
struct lean_results_1 _res = {v___y_2536_, v_tag_2538_};
return _res;
}
}
}
v___jp_2515_:
{
lean_object* v___x_2517_; 
if (v_isShared_2503_ == 0)
{
lean_ctor_set(v___x_2502_, 7, v___y_2513_);
v___x_2517_ = v___x_2502_;
goto v_reusejp_2516_;
}
else
{
lean_object* v_reuseFailAlloc_2523_; 
v_reuseFailAlloc_2523_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_2523_, 0, v_ref_2492_);
lean_ctor_set(v_reuseFailAlloc_2523_, 1, v_levelParams_2494_);
lean_ctor_set(v_reuseFailAlloc_2523_, 2, v_modifiers_2495_);
lean_ctor_set(v_reuseFailAlloc_2523_, 3, v_declName_2496_);
lean_ctor_set(v_reuseFailAlloc_2523_, 4, v_binders_2497_);
lean_ctor_set(v_reuseFailAlloc_2523_, 5, v_numSectionVars_2498_);
lean_ctor_set(v_reuseFailAlloc_2523_, 6, v_type_2499_);
lean_ctor_set(v_reuseFailAlloc_2523_, 7, v___y_2513_);
lean_ctor_set(v_reuseFailAlloc_2523_, 8, v_termination_2500_);
lean_ctor_set_uint8(v_reuseFailAlloc_2523_, sizeof(void*)*9, v_kind_2493_);
v___x_2517_ = v_reuseFailAlloc_2523_;
goto v_reusejp_2516_;
}
v_reusejp_2516_:
{
size_t v___x_2518_; size_t v___x_2519_; lean_object* v___x_2520_; 
v___x_2518_ = ((size_t)1ULL);
v___x_2519_ = lean_usize_add(v_i_2481_, v___x_2518_);
v___x_2520_ = lean_array_uset(v_bs_x27_2505_, v_i_2481_, v___x_2517_);
v_i_2481_ = v___x_2519_;
v_bs_2482_ = v___x_2520_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2539_; 
lean_dec_ref(v_bs_x27_2505_);
lean_del_object(v___x_2502_);
lean_dec_ref(v_termination_2500_);
lean_dec_ref(v_type_2499_);
lean_dec(v_numSectionVars_2498_);
lean_dec(v_binders_2497_);
lean_dec(v_declName_2496_);
lean_dec_ref(v_modifiers_2495_);
lean_dec(v_levelParams_2494_);
lean_dec(v_ref_2492_);
lean_dec_ref(v_argsPacker_2479_);
lean_dec(v_us_2478_);
lean_dec_ref(v_unaryPreDefNonRec_2477_);
v_tag_2539_ = 1;
struct lean_results_1 _res = {v___y_2513_, v_tag_2539_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg___boxed(lean_object* v_fixedParamPerms_2542_, lean_object* v_unaryPreDefNonRec_2543_, lean_object* v_us_2544_, lean_object* v_argsPacker_2545_, lean_object* v_sz_2546_, lean_object* v_i_2547_, lean_object* v_bs_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_){
_start:
{
size_t v_sz_boxed_2554_; size_t v_i_boxed_2555_; lean_object* v_res_2556_; 
v_sz_boxed_2554_ = lean_unbox_usize(v_sz_2546_);
lean_dec(v_sz_2546_);
v_i_boxed_2555_ = lean_unbox_usize(v_i_2547_);
lean_dec(v_i_2547_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg(v_fixedParamPerms_2542_, v_unaryPreDefNonRec_2543_, v_us_2544_, v_argsPacker_2545_, v_sz_boxed_2554_, v_i_boxed_2555_, v_bs_2548_, v___y_2549_, v___y_2550_, v___y_2551_, v___y_2552_);
v_res_2556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2556_, 0, _res.v0);
}
lean_dec(v___y_2552_);
lean_dec_ref(v___y_2551_);
lean_dec(v___y_2550_);
lean_dec_ref(v___y_2549_);
lean_dec_ref(v_fixedParamPerms_2542_);
return v_res_2556_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_preDefsFromUnaryNonRec___lam__0(lean_object* v_unaryPreDefNonRec_2557_, lean_object* v_preDefs_2558_, lean_object* v_fixedParamPerms_2559_, lean_object* v_us_2560_, lean_object* v_argsPacker_2561_, lean_object* v___y_2562_, lean_object* v___y_2563_, lean_object* v___y_2564_, lean_object* v___y_2565_){
_start:
{
lean_object* v___y_2567_; uint8_t v___y_2568_; 
lean_inc_ref(v_unaryPreDefNonRec_2557_);
{
struct lean_results_1 _res = l_Lean_Elab_addAsAxiom___redArg(v_unaryPreDefNonRec_2557_, v___y_2564_, v___y_2565_);
v___y_2567_ = _res.v0;
v___y_2568_ = _res.v1;
}
if (v___y_2568_ == 0)
{
size_t v_sz_2569_; size_t v___x_2570_; 
lean_dec(v___y_2567_);
v_sz_2569_ = lean_array_size(v_preDefs_2558_);
v___x_2570_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg(v_fixedParamPerms_2559_, v_unaryPreDefNonRec_2557_, v_us_2560_, v_argsPacker_2561_, v_sz_2569_, v___x_2570_, v_preDefs_2558_, v___y_2562_, v___y_2563_, v___y_2564_, v___y_2565_);
}
else
{
uint8_t v_tag_2573_; 
lean_dec_ref(v_argsPacker_2561_);
lean_dec(v_us_2560_);
lean_dec_ref(v_preDefs_2558_);
lean_dec_ref(v_unaryPreDefNonRec_2557_);
v_tag_2573_ = 1;
struct lean_results_1 _res = {v___y_2567_, v_tag_2573_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_preDefsFromUnaryNonRec___lam__0___boxed(lean_object* v_unaryPreDefNonRec_2574_, lean_object* v_preDefs_2575_, lean_object* v_fixedParamPerms_2576_, lean_object* v_us_2577_, lean_object* v_argsPacker_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_, lean_object* v___y_2581_, lean_object* v___y_2582_, lean_object* v___y_2583_){
_start:
{
lean_object* v_res_2584_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_preDefsFromUnaryNonRec___lam__0(v_unaryPreDefNonRec_2574_, v_preDefs_2575_, v_fixedParamPerms_2576_, v_us_2577_, v_argsPacker_2578_, v___y_2579_, v___y_2580_, v___y_2581_, v___y_2582_);
v_res_2584_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2584_, 0, _res.v0);
}
lean_dec(v___y_2582_);
lean_dec_ref(v___y_2581_);
lean_dec(v___y_2580_);
lean_dec_ref(v___y_2579_);
lean_dec_ref(v_fixedParamPerms_2576_);
return v_res_2584_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_2585_; 
v___x_2585_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2585_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_2586_; lean_object* v___x_2587_; 
v___x_2586_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_2587_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2587_, 0, v___x_2586_);
return v___x_2587_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg(){
_start:
{
lean_object* v___x_2589_; 
v___x_2589_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__1);
return v___x_2589_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v___dummy_2590_){
_start:
{
lean_object* v_res_2591_; 
v_res_2591_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg();
return v_res_2591_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_2592_; lean_object* v___x_2593_; 
v___x_2592_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_2593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2593_, 0, v___x_2592_);
return v___x_2593_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__5___redArg(){
_start:
{
lean_object* v___x_2595_; 
v___x_2595_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__5___redArg___closed__0);
return v___x_2595_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__5___redArg___boxed(lean_object* v___dummy_2596_){
_start:
{
lean_object* v_res_2597_; 
v_res_2597_ = l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__5___redArg();
return v_res_2597_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_2598_; lean_object* v___x_2599_; 
v___x_2598_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_2599_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2599_, 0, v___x_2598_);
return v___x_2599_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_2600_; lean_object* v___x_2601_; 
v___x_2600_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__0, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__0);
v___x_2601_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2601_, 0, v___x_2600_);
lean_ctor_set(v___x_2601_, 1, v___x_2600_);
return v___x_2601_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__2(void){
_start:
{
lean_object* v___x_2602_; 
v___x_2602_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5___redArg();
return v___x_2602_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_2603_; lean_object* v___x_2604_; 
v___x_2603_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__0, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__0);
v___x_2604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2604_, 0, v___x_2603_);
lean_ctor_set(v___x_2604_, 1, v___x_2603_);
return v___x_2604_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__4(void){
_start:
{
lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; 
v___x_2605_ = lean_unsigned_to_nat(0u);
v___x_2606_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__0, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__0);
v___x_2607_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2607_, 0, v___x_2606_);
lean_ctor_set(v___x_2607_, 1, v___x_2606_);
lean_ctor_set(v___x_2607_, 2, v___x_2605_);
return v___x_2607_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_2608_; 
v___x_2608_ = l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__5___redArg();
return v___x_2608_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__6(void){
_start:
{
lean_object* v___x_2609_; lean_object* v___x_2610_; 
v___x_2609_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__5, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__5);
v___x_2610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2610_, 0, v___x_2609_);
lean_ctor_set(v___x_2610_, 1, v___x_2609_);
return v___x_2610_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__7(void){
_start:
{
lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; 
v___x_2611_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__5, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__5);
v___x_2612_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__6, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__6_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__6);
v___x_2613_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__4, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__4_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__4);
v___x_2614_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__3, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__3_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__3);
v___x_2615_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__0, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__0);
v___x_2616_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__2, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__2);
v___x_2617_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2617_, 0, v___x_2616_);
lean_ctor_set(v___x_2617_, 1, v___x_2615_);
lean_ctor_set(v___x_2617_, 2, v___x_2614_);
lean_ctor_set(v___x_2617_, 3, v___x_2615_);
lean_ctor_set(v___x_2617_, 4, v___x_2615_);
lean_ctor_set(v___x_2617_, 5, v___x_2615_);
lean_ctor_set(v___x_2617_, 6, v___x_2613_);
lean_ctor_set(v___x_2617_, 7, v___x_2612_);
lean_ctor_set(v___x_2617_, 8, v___x_2611_);
return v___x_2617_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg(lean_object* v_env_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_){
_start:
{
lean_object* v___x_2622_; lean_object* v_nextMacroScope_2623_; lean_object* v_ngen_2624_; lean_object* v_auxDeclNGen_2625_; lean_object* v_traceState_2626_; lean_object* v_recordedDeps_2627_; lean_object* v_messages_2628_; lean_object* v_infoState_2629_; lean_object* v_snapshotTasks_2630_; lean_object* v___x_2632_; uint8_t v_isShared_2633_; uint8_t v_isSharedCheck_2656_; 
v___x_2622_ = lean_st_ref_take(v___y_2620_);
v_nextMacroScope_2623_ = lean_ctor_get(v___x_2622_, 1);
v_ngen_2624_ = lean_ctor_get(v___x_2622_, 2);
v_auxDeclNGen_2625_ = lean_ctor_get(v___x_2622_, 3);
v_traceState_2626_ = lean_ctor_get(v___x_2622_, 4);
v_recordedDeps_2627_ = lean_ctor_get(v___x_2622_, 6);
v_messages_2628_ = lean_ctor_get(v___x_2622_, 7);
v_infoState_2629_ = lean_ctor_get(v___x_2622_, 8);
v_snapshotTasks_2630_ = lean_ctor_get(v___x_2622_, 9);
v_isSharedCheck_2656_ = !lean_is_exclusive(v___x_2622_);
if (v_isSharedCheck_2656_ == 0)
{
lean_object* v_unused_2657_; lean_object* v_unused_2658_; 
v_unused_2657_ = lean_ctor_get(v___x_2622_, 5);
lean_dec(v_unused_2657_);
v_unused_2658_ = lean_ctor_get(v___x_2622_, 0);
lean_dec(v_unused_2658_);
v___x_2632_ = v___x_2622_;
v_isShared_2633_ = v_isSharedCheck_2656_;
goto v_resetjp_2631_;
}
else
{
lean_inc(v_snapshotTasks_2630_);
lean_inc(v_infoState_2629_);
lean_inc(v_messages_2628_);
lean_inc(v_recordedDeps_2627_);
lean_inc(v_traceState_2626_);
lean_inc(v_auxDeclNGen_2625_);
lean_inc(v_ngen_2624_);
lean_inc(v_nextMacroScope_2623_);
lean_dec(v___x_2622_);
v___x_2632_ = lean_box(0);
v_isShared_2633_ = v_isSharedCheck_2656_;
goto v_resetjp_2631_;
}
v_resetjp_2631_:
{
lean_object* v___x_2634_; lean_object* v___x_2636_; 
v___x_2634_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__1, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__1);
if (v_isShared_2633_ == 0)
{
lean_ctor_set(v___x_2632_, 5, v___x_2634_);
lean_ctor_set(v___x_2632_, 0, v_env_2618_);
v___x_2636_ = v___x_2632_;
goto v_reusejp_2635_;
}
else
{
lean_object* v_reuseFailAlloc_2655_; 
v_reuseFailAlloc_2655_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2655_, 0, v_env_2618_);
lean_ctor_set(v_reuseFailAlloc_2655_, 1, v_nextMacroScope_2623_);
lean_ctor_set(v_reuseFailAlloc_2655_, 2, v_ngen_2624_);
lean_ctor_set(v_reuseFailAlloc_2655_, 3, v_auxDeclNGen_2625_);
lean_ctor_set(v_reuseFailAlloc_2655_, 4, v_traceState_2626_);
lean_ctor_set(v_reuseFailAlloc_2655_, 5, v___x_2634_);
lean_ctor_set(v_reuseFailAlloc_2655_, 6, v_recordedDeps_2627_);
lean_ctor_set(v_reuseFailAlloc_2655_, 7, v_messages_2628_);
lean_ctor_set(v_reuseFailAlloc_2655_, 8, v_infoState_2629_);
lean_ctor_set(v_reuseFailAlloc_2655_, 9, v_snapshotTasks_2630_);
v___x_2636_ = v_reuseFailAlloc_2655_;
goto v_reusejp_2635_;
}
v_reusejp_2635_:
{
lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v_mctx_2639_; lean_object* v_zetaDeltaFVarIds_2640_; lean_object* v_postponed_2641_; lean_object* v_diag_2642_; lean_object* v___x_2644_; uint8_t v_isShared_2645_; uint8_t v_isSharedCheck_2653_; 
v___x_2637_ = lean_st_ref_put(v___y_2620_, v___x_2636_);
v___x_2638_ = lean_st_ref_take(v___y_2619_);
v_mctx_2639_ = lean_ctor_get(v___x_2638_, 0);
v_zetaDeltaFVarIds_2640_ = lean_ctor_get(v___x_2638_, 2);
v_postponed_2641_ = lean_ctor_get(v___x_2638_, 3);
v_diag_2642_ = lean_ctor_get(v___x_2638_, 4);
v_isSharedCheck_2653_ = !lean_is_exclusive(v___x_2638_);
if (v_isSharedCheck_2653_ == 0)
{
lean_object* v_unused_2654_; 
v_unused_2654_ = lean_ctor_get(v___x_2638_, 1);
lean_dec(v_unused_2654_);
v___x_2644_ = v___x_2638_;
v_isShared_2645_ = v_isSharedCheck_2653_;
goto v_resetjp_2643_;
}
else
{
lean_inc(v_diag_2642_);
lean_inc(v_postponed_2641_);
lean_inc(v_zetaDeltaFVarIds_2640_);
lean_inc(v_mctx_2639_);
lean_dec(v___x_2638_);
v___x_2644_ = lean_box(0);
v_isShared_2645_ = v_isSharedCheck_2653_;
goto v_resetjp_2643_;
}
v_resetjp_2643_:
{
lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2649_; 
v___x_2646_ = lean_box(0);
v___x_2647_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__7, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__7_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__7);
if (v_isShared_2645_ == 0)
{
lean_ctor_set(v___x_2644_, 1, v___x_2647_);
v___x_2649_ = v___x_2644_;
goto v_reusejp_2648_;
}
else
{
lean_object* v_reuseFailAlloc_2652_; 
v_reuseFailAlloc_2652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2652_, 0, v_mctx_2639_);
lean_ctor_set(v_reuseFailAlloc_2652_, 1, v___x_2647_);
lean_ctor_set(v_reuseFailAlloc_2652_, 2, v_zetaDeltaFVarIds_2640_);
lean_ctor_set(v_reuseFailAlloc_2652_, 3, v_postponed_2641_);
lean_ctor_set(v_reuseFailAlloc_2652_, 4, v_diag_2642_);
v___x_2649_ = v_reuseFailAlloc_2652_;
goto v_reusejp_2648_;
}
v_reusejp_2648_:
{
lean_object* v___x_2650_; uint8_t v_tag_2651_; 
v___x_2650_ = lean_st_ref_put(v___y_2619_, v___x_2649_);
v_tag_2651_ = 0;
struct lean_results_1 _res = {v___x_2646_, v_tag_2651_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___boxed(lean_object* v_env_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_){
_start:
{
lean_object* v_res_2663_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg(v_env_2659_, v___y_2660_, v___y_2661_);
v_res_2663_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2663_, 0, _res.v0);
}
lean_dec(v___y_2661_);
lean_dec(v___y_2660_);
return v_res_2663_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3___redArg(lean_object* v_env_2664_, lean_object* v_x_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_, lean_object* v___y_2669_){
_start:
{
lean_object* v___x_2671_; lean_object* v_env_2672_; lean_object* v_a_2674_; lean_object* v___y_2678_; uint8_t v___y_2679_; lean_object* v___x_2680_; 
v___x_2671_ = lean_st_ref_get(v___y_2669_);
v_env_2672_ = lean_ctor_get(v___x_2671_, 0);
lean_inc_ref(v_env_2672_);
lean_dec(v___x_2671_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg(v_env_2664_, v___y_2667_, v___y_2669_);
v___y_2678_ = _res.v0;
v___y_2679_ = _res.v1;
}
lean_dec(v___y_2678_);
lean_inc(v___y_2669_);
lean_inc_ref(v___y_2668_);
lean_inc(v___y_2667_);
lean_inc_ref(v___y_2666_);
v___x_2680_ = lean_apply_5(v_x_2665_, v___y_2666_, v___y_2667_, v___y_2668_, v___y_2669_, lean_box(0));
if (lean_ptr_tag(v___x_2680_) == 0)
{
lean_object* v_a_2681_; lean_object* v___y_2682_; uint8_t v___y_2683_; uint8_t v_tag_2684_; 
v_a_2681_ = lean_ctor_get(v___x_2680_, 0);
lean_inc(v_a_2681_);
lean_dec_ref_known(v___x_2680_, 1);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg(v_env_2672_, v___y_2667_, v___y_2669_);
v___y_2682_ = _res.v0;
v___y_2683_ = _res.v1;
}
lean_dec(v___y_2682_);
v_tag_2684_ = 0;
struct lean_results_1 _res = {v_a_2681_, v_tag_2684_};
return _res;
}
else
{
lean_object* v_a_2685_; 
v_a_2685_ = lean_ctor_get(v___x_2680_, 0);
lean_inc(v_a_2685_);
lean_dec_ref_known(v___x_2680_, 1);
v_a_2674_ = v_a_2685_;
goto v___jp_2673_;
}
v___jp_2673_:
{
lean_object* v___y_2675_; uint8_t v___y_2676_; uint8_t v_tag_2677_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg(v_env_2672_, v___y_2667_, v___y_2669_);
v___y_2675_ = _res.v0;
v___y_2676_ = _res.v1;
}
lean_dec(v___y_2675_);
v_tag_2677_ = 1;
struct lean_results_1 _res = {v_a_2674_, v_tag_2677_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3___redArg___boxed(lean_object* v_env_2686_, lean_object* v_x_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_, lean_object* v___y_2690_, lean_object* v___y_2691_, lean_object* v___y_2692_){
_start:
{
lean_object* v_res_2693_; 
{
struct lean_results_1 _res = l_Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3___redArg(v_env_2686_, v_x_2687_, v___y_2688_, v___y_2689_, v___y_2690_, v___y_2691_);
v_res_2693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2693_, 0, _res.v0);
}
lean_dec(v___y_2691_);
lean_dec_ref(v___y_2690_);
lean_dec(v___y_2689_);
lean_dec_ref(v___y_2688_);
return v_res_2693_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_preDefsFromUnaryNonRec(lean_object* v_fixedParamPerms_2694_, lean_object* v_argsPacker_2695_, lean_object* v_preDefs_2696_, lean_object* v_unaryPreDefNonRec_2697_, lean_object* v_a_2698_, lean_object* v_a_2699_, lean_object* v_a_2700_, lean_object* v_a_2701_){
_start:
{
lean_object* v_levelParams_2703_; lean_object* v___x_2704_; lean_object* v_us_2705_; lean_object* v___f_2706_; lean_object* v___x_2707_; lean_object* v_env_2708_; lean_object* v___x_2709_; 
v_levelParams_2703_ = lean_ctor_get(v_unaryPreDefNonRec_2697_, 1);
v___x_2704_ = lean_box(0);
lean_inc(v_levelParams_2703_);
v_us_2705_ = l_List_mapTR_loop___at___00Lean_Elab_WF_packMutual_spec__2(v_levelParams_2703_, v___x_2704_);
v___f_2706_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_preDefsFromUnaryNonRec___lam__0___boxed), 10, 5);
lean_closure_set(v___f_2706_, 0, v_unaryPreDefNonRec_2697_);
lean_closure_set(v___f_2706_, 1, v_preDefs_2696_);
lean_closure_set(v___f_2706_, 2, v_fixedParamPerms_2694_);
lean_closure_set(v___f_2706_, 3, v_us_2705_);
lean_closure_set(v___f_2706_, 4, v_argsPacker_2695_);
v___x_2707_ = lean_st_ref_get(v_a_2701_);
v_env_2708_ = lean_ctor_get(v___x_2707_, 0);
lean_inc_ref(v_env_2708_);
lean_dec(v___x_2707_);
v___x_2709_ = l_Lean_Environment_unlockAsync(v_env_2708_);
return l_Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3___redArg(v___x_2709_, v___f_2706_, v_a_2698_, v_a_2699_, v_a_2700_, v_a_2701_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_preDefsFromUnaryNonRec___boxed(lean_object* v_fixedParamPerms_2712_, lean_object* v_argsPacker_2713_, lean_object* v_preDefs_2714_, lean_object* v_unaryPreDefNonRec_2715_, lean_object* v_a_2716_, lean_object* v_a_2717_, lean_object* v_a_2718_, lean_object* v_a_2719_, lean_object* v_a_2720_){
_start:
{
lean_object* v_res_2721_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_preDefsFromUnaryNonRec(v_fixedParamPerms_2712_, v_argsPacker_2713_, v_preDefs_2714_, v_unaryPreDefNonRec_2715_, v_a_2716_, v_a_2717_, v_a_2718_, v_a_2719_);
v_res_2721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2721_, 0, _res.v0);
}
lean_dec(v_a_2719_);
lean_dec_ref(v_a_2718_);
lean_dec(v_a_2717_);
lean_dec_ref(v_a_2716_);
return v_res_2721_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2(lean_object* v_fixedParamPerms_2722_, lean_object* v_unaryPreDefNonRec_2723_, lean_object* v_us_2724_, lean_object* v_argsPacker_2725_, lean_object* v_as_2726_, size_t v_sz_2727_, size_t v_i_2728_, lean_object* v_bs_2729_, lean_object* v___y_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___redArg(v_fixedParamPerms_2722_, v_unaryPreDefNonRec_2723_, v_us_2724_, v_argsPacker_2725_, v_sz_2727_, v_i_2728_, v_bs_2729_, v___y_2730_, v___y_2731_, v___y_2732_, v___y_2733_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2___boxed(lean_object* v_fixedParamPerms_2737_, lean_object* v_unaryPreDefNonRec_2738_, lean_object* v_us_2739_, lean_object* v_argsPacker_2740_, lean_object* v_as_2741_, lean_object* v_sz_2742_, lean_object* v_i_2743_, lean_object* v_bs_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_, lean_object* v___y_2749_){
_start:
{
size_t v_sz_boxed_2750_; size_t v_i_boxed_2751_; lean_object* v_res_2752_; 
v_sz_boxed_2750_ = lean_unbox_usize(v_sz_2742_);
lean_dec(v_sz_2742_);
v_i_boxed_2751_ = lean_unbox_usize(v_i_2743_);
lean_dec(v_i_2743_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__2(v_fixedParamPerms_2737_, v_unaryPreDefNonRec_2738_, v_us_2739_, v_argsPacker_2740_, v_as_2741_, v_sz_boxed_2750_, v_i_boxed_2751_, v_bs_2744_, v___y_2745_, v___y_2746_, v___y_2747_, v___y_2748_);
v_res_2752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2752_, 0, _res.v0);
}
lean_dec(v___y_2748_);
lean_dec_ref(v___y_2747_);
lean_dec(v___y_2746_);
lean_dec_ref(v___y_2745_);
lean_dec_ref(v_as_2741_);
lean_dec_ref(v_fixedParamPerms_2737_);
return v_res_2752_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3(lean_object* v_00_u03b1_2753_, lean_object* v_env_2754_, lean_object* v_x_2755_, lean_object* v___y_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_){
_start:
{
return l_Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3___redArg(v_env_2754_, v_x_2755_, v___y_2756_, v___y_2757_, v___y_2758_, v___y_2759_);
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3___boxed(lean_object* v_00_u03b1_2763_, lean_object* v_env_2764_, lean_object* v_x_2765_, lean_object* v___y_2766_, lean_object* v___y_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_, lean_object* v___y_2770_){
_start:
{
lean_object* v_res_2771_; 
{
struct lean_results_1 _res = l_Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3(v_00_u03b1_2763_, v_env_2764_, v_x_2765_, v___y_2766_, v___y_2767_, v___y_2768_, v___y_2769_);
v_res_2771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2771_, 0, _res.v0);
}
lean_dec(v___y_2769_);
lean_dec_ref(v___y_2768_);
lean_dec(v___y_2767_);
lean_dec_ref(v___y_2766_);
return v_res_2771_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__5(lean_object* v_00_u03b2_2772_){
_start:
{
lean_object* v___x_2773_; 
v___x_2773_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__5, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__5);
return v___x_2773_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3(lean_object* v_env_2774_, lean_object* v___y_2775_, lean_object* v___y_2776_, lean_object* v___y_2777_, lean_object* v___y_2778_){
_start:
{
return l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg(v_env_2774_, v___y_2776_, v___y_2778_);
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___boxed(lean_object* v_env_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_){
_start:
{
lean_object* v_res_2788_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3(v_env_2782_, v___y_2783_, v___y_2784_, v___y_2785_, v___y_2786_);
v_res_2788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2788_, 0, _res.v0);
}
lean_dec(v___y_2786_);
lean_dec_ref(v___y_2785_);
lean_dec(v___y_2784_);
lean_dec_ref(v___y_2783_);
return v_res_2788_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_2789_){
_start:
{
lean_object* v___x_2790_; 
v___x_2790_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__2, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__2);
return v___x_2790_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4___redArg(){
_start:
{
lean_object* v___x_2792_; 
v___x_2792_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__2, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__2);
return v___x_2792_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4___redArg___boxed(lean_object* v___dummy_2793_){
_start:
{
lean_object* v_res_2794_; 
v_res_2794_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4___redArg();
return v_res_2794_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3_spec__4(lean_object* v_00_u03b2_2795_){
_start:
{
lean_object* v___x_2796_; 
v___x_2796_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__2, &l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00Lean_Elab_WF_preDefsFromUnaryNonRec_spec__3_spec__3___redArg___closed__2);
return v___x_2796_;
}
}
lean_object* runtime_initialize_Lean_Meta_ArgsPacker(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_WF_Eqns(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_PreDefinition_WF_PackMutual(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_ArgsPacker(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_WF_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_PreDefinition_WF_PackMutual(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_ArgsPacker(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_WF_Eqns(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_PreDefinition_WF_PackMutual(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_ArgsPacker(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_WF_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_WF_PackMutual(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_PreDefinition_WF_PackMutual(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_PreDefinition_WF_PackMutual(builtin);
}
#ifdef __cplusplus
}
#endif
