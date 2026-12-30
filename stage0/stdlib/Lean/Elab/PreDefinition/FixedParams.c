// Lean compiler output
// Module: Lean.Elab.PreDefinition.FixedParams
// Imports: public import Lean.Elab.PreDefinition.Basic import Init.Omega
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
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Std_Format_fill(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateLambda(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_instDecidableEqNat___boxed(lean_object*, lean_object*);
uint8_t l_Option_instDecidableEq___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Array_range(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_instInhabitedPreDefinition_default;
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Std_Format_indentD(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParams_Info_init_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParams_Info_init_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_init(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__1___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_addSelfCalls(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0;
LEAN_EXPORT uint8_t l_Lean_Elab_FixedParams_Info_mayBeFixed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_mayBeFixed___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_setVarying(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParams_Info_setVarying_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParams_Info_setVarying_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_setVarying___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_getCallerParam_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_getCallerParam_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_setCallerParam(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_setCallerParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Elab_FixedParams_Info_format_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Lean_Elab_FixedParams_Info_format_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Lean_Elab_FixedParams_Info_format_spec__1(lean_object*, lean_object*);
static const lean_string_object l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\?"};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__0_value;
static const lean_ctor_object l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__0_value)}};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__1 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__1_value;
static const lean_string_object l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__2 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__2_value;
static const lean_ctor_object l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__2_value)}};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__3 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0(lean_object*, lean_object*);
static const lean_string_object l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "❌"};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__0_value;
static const lean_ctor_object l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__0_value)}};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__1 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__1_value;
static const lean_string_object l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__2 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__2_value;
static const lean_ctor_object l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__2_value)}};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__3 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__3_value;
static const lean_string_object l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__4 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__4_value;
static const lean_string_object l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__5 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__5_value;
static lean_once_cell_t l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__6;
static lean_once_cell_t l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__7;
static const lean_ctor_object l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__4_value)}};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__8 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__8_value;
static const lean_ctor_object l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__5_value)}};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3(lean_object*, lean_object*);
static const lean_string_object l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "• "};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__4___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__4___closed__0_value;
static const lean_ctor_object l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__4___closed__0_value)}};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__4___closed__1 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__4___closed__1_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_format(lean_object*);
static const lean_closure_object l_Lean_Elab_FixedParams_instToFormatInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_FixedParams_Info_format, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_FixedParams_instToFormatInfo___closed__0 = (const lean_object*)&l_Lean_Elab_FixedParams_instToFormatInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_FixedParams_instToFormatInfo = (const lean_object*)&l_Lean_Elab_FixedParams_instToFormatInfo___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__1;
static lean_once_cell_t l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_getParamRevDeps___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_getParamRevDeps___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_getParamRevDeps___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getParamRevDeps___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getParamRevDeps___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_getParamRevDeps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_getParamRevDeps___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_getParamRevDeps___closed__0 = (const lean_object*)&l_Lean_Elab_getParamRevDeps___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getParamRevDeps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getParamRevDeps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0 = (const lean_object*)&l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25_spec__26___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__10(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Elab_getFixedParamsInfo_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Elab_getFixedParamsInfo_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fixedParams"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__2_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(127, 238, 145, 63, 173, 125, 183, 95)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(80, 131, 105, 217, 25, 82, 145, 102)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__4_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__5 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__5_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "getFixedParams: notFixed "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__7 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__7_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = ":\nIn "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__10 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__10_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "\ntoo few arguments for "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__12 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__12_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__13;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__14 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__14_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " =/= "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__16 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__16_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__17;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = " not matched"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__18 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__18_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__19;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Elab.PreDefinition.FixedParams"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Elab.getFixedParamsInfo"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 185, .m_capacity = 185, .m_length = 184, .m_data = "assertion violation: params.size = arities[callerIdx]!\n\n      -- TODO: transform is overkill, a simple visit-all-subexpression that takes applications\n      -- as whole suffices\n      "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__2_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__3;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_getFixedParamsInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "getFixedParams:"};
static const lean_object* l_Lean_Elab_getFixedParamsInfo___closed__0 = (const lean_object*)&l_Lean_Elab_getFixedParamsInfo___closed__0_value;
static lean_once_cell_t l_Lean_Elab_getFixedParamsInfo___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getFixedParamsInfo___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getFixedParamsInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamsInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25_spec__26(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_instInhabitedFixedParamPerms_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_instInhabitedFixedParamPerms_default___closed__0 = (const lean_object*)&l_Lean_Elab_instInhabitedFixedParamPerms_default___closed__0_value;
static const lean_ctor_object l_Lean_Elab_instInhabitedFixedParamPerms_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_instInhabitedFixedParamPerms_default___closed__0_value),((lean_object*)&l_Lean_Elab_instInhabitedFixedParamPerms_default___closed__0_value)}};
static const lean_object* l_Lean_Elab_instInhabitedFixedParamPerms_default___closed__1 = (const lean_object*)&l_Lean_Elab_instInhabitedFixedParamPerms_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instInhabitedFixedParamPerms_default = (const lean_object*)&l_Lean_Elab_instInhabitedFixedParamPerms_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instInhabitedFixedParamPerms = (const lean_object*)&l_Lean_Elab_instInhabitedFixedParamPerms_default___closed__1_value;
static const lean_string_object l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__0_value;
static const lean_ctor_object l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__0_value)}};
static const lean_object* l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__1 = (const lean_object*)&l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__1_value;
static const lean_string_object l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "some "};
static const lean_object* l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__2 = (const lean_object*)&l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__2_value;
static const lean_ctor_object l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__2_value)}};
static const lean_object* l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__3 = (const lean_object*)&l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__3_value;
LEAN_EXPORT lean_object* l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2_spec__4_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2(lean_object*, lean_object*);
static const lean_string_object l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__0 = (const lean_object*)&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__0_value;
static const lean_string_object l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__1 = (const lean_object*)&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__1_value;
static const lean_ctor_object l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__1_value)}};
static const lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__2 = (const lean_object*)&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__2_value;
static const lean_ctor_object l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__2_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3 = (const lean_object*)&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3_value;
static lean_once_cell_t l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__4;
static lean_once_cell_t l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5;
static const lean_ctor_object l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__0_value)}};
static const lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6 = (const lean_object*)&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6_value;
static const lean_string_object l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "#[]"};
static const lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__7 = (const lean_object*)&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__7_value;
static const lean_ctor_object l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__7_value)}};
static const lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8 = (const lean_object*)&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8_value;
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9_spec__12_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9_spec__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__8_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__4_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1(lean_object*);
static const lean_string_object l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "numFixed"};
static const lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__3_value),((lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__7;
static const lean_string_object l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "perms"};
static const lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__9 = (const lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__9_value;
static lean_once_cell_t l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__10;
static const lean_string_object l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "revDeps"};
static const lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__11 = (const lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__11_value;
static const lean_ctor_object l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__11_value)}};
static const lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__12 = (const lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__12_value;
static lean_once_cell_t l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__13;
static const lean_string_object l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__14 = (const lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__14_value;
static lean_once_cell_t l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__15;
static lean_once_cell_t l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__16;
static const lean_ctor_object l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__17 = (const lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__17_value;
static const lean_ctor_object l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__14_value)}};
static const lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__18 = (const lean_object*)&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__18_value;
LEAN_EXPORT lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_instReprFixedParamPerms_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_instReprFixedParamPerms___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_instReprFixedParamPerms_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_instReprFixedParamPerms___closed__0 = (const lean_object*)&l_Lean_Elab_instReprFixedParamPerms___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instReprFixedParamPerms = (const lean_object*)&l_Lean_Elab_instReprFixedParamPerms___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_getFixedParamPerms_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_getFixedParamPerms_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_getFixedParamPerms_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Elab.getFixedParamPerms"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 67, .m_capacity = 67, .m_length = 66, .m_data = "assertion violation: firstPerm[firstParamIdx]!.isSome\n            "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__2;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Incomplete paramInfo"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__3_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "assertion violation: paramInfo[0]! = some paramIdx\n        "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_getFixedParamPerms___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "assertion violation: xs.size = paramInfos.size\n\n    "};
static const lean_object* l_Lean_Elab_getFixedParamPerms___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_getFixedParamPerms___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_getFixedParamPerms___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getFixedParamPerms___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getFixedParamPerms___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamPerms___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getFixedParamPerms(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamPerms___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_FixedParamPerm_numFixed_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_FixedParamPerm_numFixed_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_numFixed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_numFixed___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_FixedParamPerm_isFixed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_isFixed___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 95, .m_capacity = 95, .m_length = 94, .m_data = "_private.Lean.Elab.PreDefinition.FixedParams.0.Lean.Elab.FixedParamPerm.forallTelescopeImpl.go"};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "assertion violation: type.isForall\n      "};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__2;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__3_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "assertion violation: xs'.size = 1\n        "};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__1;
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "assertion violation: fixedParamIdx < xs.size\n        "};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__3;
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 126, .m_capacity = 126, .m_length = 125, .m_data = "assertion violation: !( __do_lift._@.Lean.Elab.PreDefinition.FixedParams.75993854._hygCtx._hyg.102.0 ).hasLooseBVars\n        "};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 93, .m_capacity = 93, .m_length = 92, .m_data = "_private.Lean.Elab.PreDefinition.FixedParams.0.Lean.Elab.FixedParamPerm.instantiateForall.go"};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "assertion violation: ys.size = 1\n          "};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_FixedParamPerm_instantiateForall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Lean.Elab.FixedParamPerm.instantiateForall"};
static const lean_object* l_Lean_Elab_FixedParamPerm_instantiateForall___closed__0 = (const lean_object*)&l_Lean_Elab_FixedParamPerm_instantiateForall___closed__0_value;
static const lean_string_object l_Lean_Elab_FixedParamPerm_instantiateForall___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "assertion violation: xs.size = perm.numFixed\n  "};
static const lean_object* l_Lean_Elab_FixedParamPerm_instantiateForall___closed__1 = (const lean_object*)&l_Lean_Elab_FixedParamPerm_instantiateForall___closed__1_value;
static lean_once_cell_t l_Lean_Elab_FixedParamPerm_instantiateForall___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_FixedParamPerm_instantiateForall___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_instantiateForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__0___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 93, .m_capacity = 93, .m_length = 92, .m_data = "_private.Lean.Elab.PreDefinition.FixedParams.0.Lean.Elab.FixedParamPerm.instantiateLambda.go"};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "assertion violation: ys.size = 1\n            "};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Lean.Elab.FixedParamPerm.instantiateLambda"};
static const lean_object* l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__0 = (const lean_object*)&l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__0_value;
static lean_once_cell_t l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_instantiateLambda(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_instantiateLambda___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__0_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__4_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__5 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__5_value;
static const lean_closure_object l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__6 = (const lean_object*)&l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__6_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 85, .m_capacity = 85, .m_length = 84, .m_data = "_private.Lean.Elab.PreDefinition.FixedParams.0.Lean.Elab.FixedParamPerm.pickFixed.go"};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "assertion violation: fixedParamIdx < ys.size\n        "};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Lean.Elab.FixedParamPerm.pickFixed"};
static const lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__0_value;
static const lean_string_object l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "assertion violation: xs.size = perm.size\n  "};
static const lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__2;
static const lean_array_object l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickFixed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickVarying___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickVarying___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickVarying(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickVarying___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 85, .m_capacity = 85, .m_length = 84, .m_data = "_private.Lean.Elab.PreDefinition.FixedParams.0.Lean.Elab.FixedParamPerm.buildArgs.go"};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "FixedParams.buildArgs: too few fixed args"};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__2;
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "FixedParams.buildArgs: too few varying args"};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__3_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Lean.Elab.FixedParamPerm.buildArgs"};
static const lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__0_value;
static const lean_string_object l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "assertion violation: fixedArgs.size = perm.numFixed\n  "};
static const lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_buildArgs(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__3(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_FixedParamPerms_fixedArePrefix(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerms_fixedArePrefix___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0(lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_erase_spec__11(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_erase_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Elab.FixedParamPerms.erase"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "assertion violation: paramIdx < mapping.size\n      "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__2;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_FixedParamPerms_erase___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "assertion violation: fixedParamPerms.numFixed  = xs.size\n  "};
static const lean_object* l_Lean_Elab_FixedParamPerms_erase___closed__0 = (const lean_object*)&l_Lean_Elab_FixedParamPerms_erase___closed__0_value;
static lean_once_cell_t l_Lean_Elab_FixedParamPerms_erase___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_FixedParamPerms_erase___closed__1;
static const lean_string_object l_Lean_Elab_FixedParamPerms_erase___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 134, .m_capacity = 134, .m_length = 133, .m_data = "assertion violation: toErase.size = fixedParamPerms.perms.size\n  -- Calculate a mask on the fixed parameters of variables to erase\n  "};
static const lean_object* l_Lean_Elab_FixedParamPerms_erase___closed__2 = (const lean_object*)&l_Lean_Elab_FixedParamPerms_erase___closed__2_value;
static lean_once_cell_t l_Lean_Elab_FixedParamPerms_erase___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_FixedParamPerms_erase___closed__3;
static const lean_string_object l_Lean_Elab_FixedParamPerms_erase___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 41, .m_data = "assertion violation: xs.all (·.isFVar)\n  "};
static const lean_object* l_Lean_Elab_FixedParamPerms_erase___closed__4 = (const lean_object*)&l_Lean_Elab_FixedParamPerms_erase___closed__4_value;
static lean_once_cell_t l_Lean_Elab_FixedParamPerms_erase___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_FixedParamPerms_erase___closed__5;
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerms_erase(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__0_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__0_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__0_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__1_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__0_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__1_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__1_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__2_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__2_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__2_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__3_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__1_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__2_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__3_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__3_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__4_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__3_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__4_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__4_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__5_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "PreDefinition"};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__5_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__5_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__6_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__4_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__5_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 172, 242, 185, 134, 214, 81, 182)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__6_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__6_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__7_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "FixedParams"};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__7_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__7_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__8_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__6_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__7_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(201, 87, 32, 251, 113, 133, 158, 252)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__8_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__8_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__9_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__8_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(140, 135, 17, 208, 62, 57, 192, 16)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__9_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__9_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__10_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__10_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__10_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__11_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__9_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__10_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(249, 225, 135, 56, 213, 49, 154, 134)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__11_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__11_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__12_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__12_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__12_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__13_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__11_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__12_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(180, 208, 124, 62, 167, 39, 159, 30)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__13_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__13_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__14_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__13_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__2_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(181, 118, 73, 0, 78, 121, 48, 169)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__14_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__14_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__15_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__14_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 144, 90, 0, 164, 70, 155, 205)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__15_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__15_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__16_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__15_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__5_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(80, 80, 200, 145, 119, 202, 92, 1)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__16_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__16_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__17_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__16_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__7_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(26, 27, 9, 206, 200, 16, 168, 251)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__17_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__17_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__18_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__17_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),((lean_object*)(((size_t)(791000795) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(47, 149, 235, 94, 82, 130, 210, 117)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__18_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__18_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__19_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__19_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__19_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__20_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__18_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__19_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(36, 33, 115, 184, 239, 184, 190, 148)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__20_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__20_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__21_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__21_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__21_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__22_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__20_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__21_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(48, 81, 13, 137, 134, 8, 99, 98)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__22_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__22_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__23_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__22_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(225, 58, 56, 207, 96, 242, 57, 49)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__23_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__23_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParams_Info_init_spec__0(lean_object* v_revDeps_1_, size_t v_sz_2_, size_t v_i_3_, lean_object* v_bs_4_){
_start:
{
uint8_t v___x_5_; 
v___x_5_ = lean_usize_dec_lt(v_i_3_, v_sz_2_);
if (v___x_5_ == 0)
{
return v_bs_4_;
}
else
{
lean_object* v_v_6_; lean_object* v___x_7_; lean_object* v_bs_x27_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; size_t v___x_15_; size_t v___x_16_; lean_object* v___x_17_; 
v_v_6_ = lean_array_uget(v_bs_4_, v_i_3_);
v___x_7_ = lean_unsigned_to_nat(0u);
v_bs_x27_8_ = lean_array_uset(v_bs_4_, v_i_3_, v___x_7_);
v___x_9_ = lean_array_get_size(v_v_6_);
lean_dec(v_v_6_);
v___x_10_ = lean_array_get_size(v_revDeps_1_);
v___x_11_ = lean_box(0);
v___x_12_ = lean_mk_array(v___x_10_, v___x_11_);
v___x_13_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_13_, 0, v___x_12_);
v___x_14_ = lean_mk_array(v___x_9_, v___x_13_);
v___x_15_ = ((size_t)1ULL);
v___x_16_ = lean_usize_add(v_i_3_, v___x_15_);
v___x_17_ = lean_array_uset(v_bs_x27_8_, v_i_3_, v___x_14_);
v_i_3_ = v___x_16_;
v_bs_4_ = v___x_17_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParams_Info_init_spec__0___boxed(lean_object* v_revDeps_19_, lean_object* v_sz_20_, lean_object* v_i_21_, lean_object* v_bs_22_){
_start:
{
size_t v_sz_boxed_23_; size_t v_i_boxed_24_; lean_object* v_res_25_; 
v_sz_boxed_23_ = lean_unbox_usize(v_sz_20_);
lean_dec(v_sz_20_);
v_i_boxed_24_ = lean_unbox_usize(v_i_21_);
lean_dec(v_i_21_);
v_res_25_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParams_Info_init_spec__0(v_revDeps_19_, v_sz_boxed_23_, v_i_boxed_24_, v_bs_22_);
lean_dec_ref(v_revDeps_19_);
return v_res_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_init(lean_object* v_revDeps_26_){
_start:
{
size_t v_sz_27_; size_t v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
v_sz_27_ = lean_array_size(v_revDeps_26_);
v___x_28_ = ((size_t)0ULL);
lean_inc_ref(v_revDeps_26_);
v___x_29_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParams_Info_init_spec__0(v_revDeps_26_, v_sz_27_, v___x_28_, v_revDeps_26_);
v___x_30_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_30_, 0, v___x_29_);
lean_ctor_set(v___x_30_, 1, v_revDeps_26_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__0___redArg(lean_object* v_i_31_, size_t v_sz_32_, size_t v_i_33_, lean_object* v_bs_34_){
_start:
{
uint8_t v___x_35_; 
v___x_35_ = lean_usize_dec_lt(v_i_33_, v_sz_32_);
if (v___x_35_ == 0)
{
return v_bs_34_;
}
else
{
lean_object* v_v_36_; lean_object* v___x_37_; lean_object* v_bs_x27_38_; lean_object* v___y_40_; 
v_v_36_ = lean_array_uget(v_bs_34_, v_i_33_);
v___x_37_ = lean_unsigned_to_nat(0u);
v_bs_x27_38_ = lean_array_uset(v_bs_34_, v_i_33_, v___x_37_);
if (!lean_is_scalar(v_v_36_))
{
lean_object* v_val_45_; lean_object* v___x_47_; uint8_t v_isShared_48_; uint8_t v_isSharedCheck_55_; 
v_val_45_ = lean_ctor_get(v_v_36_, 0);
v_isSharedCheck_55_ = !lean_is_exclusive(v_v_36_);
if (v_isSharedCheck_55_ == 0)
{
v___x_47_ = v_v_36_;
v_isShared_48_ = v_isSharedCheck_55_;
goto v_resetjp_46_;
}
else
{
lean_inc(v_val_45_);
lean_dec(v_v_36_);
v___x_47_ = lean_box(0);
v_isShared_48_ = v_isSharedCheck_55_;
goto v_resetjp_46_;
}
v_resetjp_46_:
{
lean_object* v___x_49_; lean_object* v___x_51_; 
v___x_49_ = lean_usize_to_nat(v_i_33_);
if (v_isShared_48_ == 0)
{
lean_ctor_set(v___x_47_, 0, v___x_49_);
v___x_51_ = v___x_47_;
goto v_reusejp_50_;
}
else
{
lean_object* v_reuseFailAlloc_54_; 
v_reuseFailAlloc_54_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_54_, 0, v___x_49_);
v___x_51_ = v_reuseFailAlloc_54_;
goto v_reusejp_50_;
}
v_reusejp_50_:
{
lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_52_ = lean_array_set(v_val_45_, v_i_31_, v___x_51_);
v___x_53_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_53_, 0, v___x_52_);
v___y_40_ = v___x_53_;
goto v___jp_39_;
}
}
}
else
{
v___y_40_ = v_v_36_;
goto v___jp_39_;
}
v___jp_39_:
{
size_t v___x_41_; size_t v___x_42_; lean_object* v___x_43_; 
v___x_41_ = ((size_t)1ULL);
v___x_42_ = lean_usize_add(v_i_33_, v___x_41_);
v___x_43_ = lean_array_uset(v_bs_x27_38_, v_i_33_, v___y_40_);
v_i_33_ = v___x_42_;
v_bs_34_ = v___x_43_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__0___redArg___boxed(lean_object* v_i_56_, lean_object* v_sz_57_, lean_object* v_i_58_, lean_object* v_bs_59_){
_start:
{
size_t v_sz_boxed_60_; size_t v_i_boxed_61_; lean_object* v_res_62_; 
v_sz_boxed_60_ = lean_unbox_usize(v_sz_57_);
lean_dec(v_sz_57_);
v_i_boxed_61_ = lean_unbox_usize(v_i_58_);
lean_dec(v_i_58_);
v_res_62_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__0___redArg(v_i_56_, v_sz_boxed_60_, v_i_boxed_61_, v_bs_59_);
lean_dec(v_i_56_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__1___redArg(size_t v_sz_63_, size_t v_i_64_, lean_object* v_bs_65_){
_start:
{
uint8_t v___x_66_; 
v___x_66_ = lean_usize_dec_lt(v_i_64_, v_sz_63_);
if (v___x_66_ == 0)
{
return v_bs_65_;
}
else
{
lean_object* v_v_67_; lean_object* v___x_68_; lean_object* v_bs_x27_69_; lean_object* v___x_70_; size_t v_sz_71_; size_t v___x_72_; lean_object* v___x_73_; size_t v___x_74_; size_t v___x_75_; lean_object* v___x_76_; 
v_v_67_ = lean_array_uget(v_bs_65_, v_i_64_);
v___x_68_ = lean_unsigned_to_nat(0u);
v_bs_x27_69_ = lean_array_uset(v_bs_65_, v_i_64_, v___x_68_);
v___x_70_ = lean_usize_to_nat(v_i_64_);
v_sz_71_ = lean_array_size(v_v_67_);
v___x_72_ = ((size_t)0ULL);
v___x_73_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__0___redArg(v___x_70_, v_sz_71_, v___x_72_, v_v_67_);
lean_dec(v___x_70_);
v___x_74_ = ((size_t)1ULL);
v___x_75_ = lean_usize_add(v_i_64_, v___x_74_);
v___x_76_ = lean_array_uset(v_bs_x27_69_, v_i_64_, v___x_73_);
v_i_64_ = v___x_75_;
v_bs_65_ = v___x_76_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__1___redArg___boxed(lean_object* v_sz_78_, lean_object* v_i_79_, lean_object* v_bs_80_){
_start:
{
size_t v_sz_boxed_81_; size_t v_i_boxed_82_; lean_object* v_res_83_; 
v_sz_boxed_81_ = lean_unbox_usize(v_sz_78_);
lean_dec(v_sz_78_);
v_i_boxed_82_ = lean_unbox_usize(v_i_79_);
lean_dec(v_i_79_);
v_res_83_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__1___redArg(v_sz_boxed_81_, v_i_boxed_82_, v_bs_80_);
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_addSelfCalls(lean_object* v_info_84_){
_start:
{
lean_object* v_graph_85_; lean_object* v_revDeps_86_; lean_object* v___x_88_; uint8_t v_isShared_89_; uint8_t v_isSharedCheck_96_; 
v_graph_85_ = lean_ctor_get(v_info_84_, 0);
v_revDeps_86_ = lean_ctor_get(v_info_84_, 1);
v_isSharedCheck_96_ = !lean_is_exclusive(v_info_84_);
if (v_isSharedCheck_96_ == 0)
{
v___x_88_ = v_info_84_;
v_isShared_89_ = v_isSharedCheck_96_;
goto v_resetjp_87_;
}
else
{
lean_inc(v_revDeps_86_);
lean_inc(v_graph_85_);
lean_dec(v_info_84_);
v___x_88_ = lean_box(0);
v_isShared_89_ = v_isSharedCheck_96_;
goto v_resetjp_87_;
}
v_resetjp_87_:
{
size_t v_sz_90_; size_t v___x_91_; lean_object* v___x_92_; lean_object* v___x_94_; 
v_sz_90_ = lean_array_size(v_graph_85_);
v___x_91_ = ((size_t)0ULL);
v___x_92_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__1___redArg(v_sz_90_, v___x_91_, v_graph_85_);
if (v_isShared_89_ == 0)
{
lean_ctor_set(v___x_88_, 0, v___x_92_);
v___x_94_ = v___x_88_;
goto v_reusejp_93_;
}
else
{
lean_object* v_reuseFailAlloc_95_; 
v_reuseFailAlloc_95_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_95_, 0, v___x_92_);
lean_ctor_set(v_reuseFailAlloc_95_, 1, v_revDeps_86_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__0(lean_object* v_i_97_, lean_object* v_as_98_, size_t v_sz_99_, size_t v_i_100_, lean_object* v_bs_101_){
_start:
{
lean_object* v___x_102_; 
v___x_102_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__0___redArg(v_i_97_, v_sz_99_, v_i_100_, v_bs_101_);
return v___x_102_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__0___boxed(lean_object* v_i_103_, lean_object* v_as_104_, lean_object* v_sz_105_, lean_object* v_i_106_, lean_object* v_bs_107_){
_start:
{
size_t v_sz_boxed_108_; size_t v_i_boxed_109_; lean_object* v_res_110_; 
v_sz_boxed_108_ = lean_unbox_usize(v_sz_105_);
lean_dec(v_sz_105_);
v_i_boxed_109_ = lean_unbox_usize(v_i_106_);
lean_dec(v_i_106_);
v_res_110_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__0(v_i_103_, v_as_104_, v_sz_boxed_108_, v_i_boxed_109_, v_bs_107_);
lean_dec_ref(v_as_104_);
lean_dec(v_i_103_);
return v_res_110_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__1(lean_object* v_as_111_, size_t v_sz_112_, size_t v_i_113_, lean_object* v_bs_114_){
_start:
{
lean_object* v___x_115_; 
v___x_115_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__1___redArg(v_sz_112_, v_i_113_, v_bs_114_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__1___boxed(lean_object* v_as_116_, lean_object* v_sz_117_, lean_object* v_i_118_, lean_object* v_bs_119_){
_start:
{
size_t v_sz_boxed_120_; size_t v_i_boxed_121_; lean_object* v_res_122_; 
v_sz_boxed_120_ = lean_unbox_usize(v_sz_117_);
lean_dec(v_sz_117_);
v_i_boxed_121_ = lean_unbox_usize(v_i_118_);
lean_dec(v_i_118_);
v_res_122_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_FixedParams_Info_addSelfCalls_spec__1(v_as_116_, v_sz_boxed_120_, v_i_boxed_121_, v_bs_119_);
lean_dec_ref(v_as_116_);
return v_res_122_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0(void){
_start:
{
lean_object* v___x_123_; 
v___x_123_ = l_Array_instInhabited___redArg();
return v___x_123_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_FixedParams_Info_mayBeFixed(lean_object* v_callerIdx_124_, lean_object* v_paramIdx_125_, lean_object* v_info_126_){
_start:
{
lean_object* v_graph_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; 
v_graph_127_ = lean_ctor_get(v_info_126_, 0);
v___x_128_ = lean_box(0);
v___x_129_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_130_ = lean_array_get_borrowed(v___x_129_, v_graph_127_, v_callerIdx_124_);
v___x_131_ = lean_array_get_borrowed(v___x_128_, v___x_130_, v_paramIdx_125_);
if (!lean_is_scalar(v___x_131_))
{
uint8_t v___x_133_; 
v___x_133_ = 1;
return v___x_133_;
}
else
{
uint8_t v___x_132_; 
v___x_132_ = 0;
return v___x_132_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_mayBeFixed___boxed(lean_object* v_callerIdx_134_, lean_object* v_paramIdx_135_, lean_object* v_info_136_){
_start:
{
uint8_t v_res_137_; lean_object* v_r_138_; 
v_res_137_ = l_Lean_Elab_FixedParams_Info_mayBeFixed(v_callerIdx_134_, v_paramIdx_135_, v_info_136_);
lean_dec_ref(v_info_136_);
lean_dec(v_paramIdx_135_);
lean_dec(v_callerIdx_134_);
v_r_138_ = lean_box(v_res_137_);
return v_r_138_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1___redArg(lean_object* v_upperBound_139_, lean_object* v_next_140_, lean_object* v_funIdx_141_, lean_object* v_paramIdx_142_, lean_object* v_a_143_, lean_object* v_b_144_){
_start:
{
lean_object* v_a_146_; uint8_t v___x_150_; 
v___x_150_ = lean_nat_dec_lt(v_a_143_, v_upperBound_139_);
if (v___x_150_ == 0)
{
lean_dec(v_a_143_);
lean_dec(v_paramIdx_142_);
return v_b_144_;
}
else
{
lean_object* v_graph_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; 
v_graph_151_ = lean_ctor_get(v_b_144_, 0);
v___x_152_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_153_ = lean_box(0);
v___x_154_ = lean_array_get_borrowed(v___x_152_, v_graph_151_, v_next_140_);
v___x_155_ = lean_array_get(v___x_153_, v___x_154_, v_a_143_);
if (lean_obj_tag(v___x_155_) == 1)
{
lean_object* v_val_156_; lean_object* v___x_158_; uint8_t v_isShared_159_; uint8_t v_isSharedCheck_167_; 
v_val_156_ = lean_ctor_get(v___x_155_, 0);
v_isSharedCheck_167_ = !lean_is_exclusive(v___x_155_);
if (v_isSharedCheck_167_ == 0)
{
v___x_158_ = v___x_155_;
v_isShared_159_ = v_isSharedCheck_167_;
goto v_resetjp_157_;
}
else
{
lean_inc(v_val_156_);
lean_dec(v___x_155_);
v___x_158_ = lean_box(0);
v_isShared_159_ = v_isSharedCheck_167_;
goto v_resetjp_157_;
}
v_resetjp_157_:
{
lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_163_; 
v___x_160_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___x_161_ = lean_array_get(v___x_153_, v_val_156_, v_funIdx_141_);
lean_dec(v_val_156_);
lean_inc(v_paramIdx_142_);
if (v_isShared_159_ == 0)
{
lean_ctor_set(v___x_158_, 0, v_paramIdx_142_);
v___x_163_ = v___x_158_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v_paramIdx_142_);
v___x_163_ = v_reuseFailAlloc_166_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
uint8_t v___x_164_; 
v___x_164_ = l_Option_instDecidableEq___redArg(v___x_160_, v___x_161_, v___x_163_);
if (v___x_164_ == 0)
{
v_a_146_ = v_b_144_;
goto v___jp_145_;
}
else
{
lean_object* v___x_165_; 
lean_inc(v_a_143_);
v___x_165_ = l_Lean_Elab_FixedParams_Info_setVarying(v_next_140_, v_a_143_, v_b_144_);
v_a_146_ = v___x_165_;
goto v___jp_145_;
}
}
}
}
else
{
lean_dec(v___x_155_);
v_a_146_ = v_b_144_;
goto v___jp_145_;
}
}
v___jp_145_:
{
lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_147_ = lean_unsigned_to_nat(1u);
v___x_148_ = lean_nat_add(v_a_143_, v___x_147_);
lean_dec(v_a_143_);
v_a_143_ = v___x_148_;
v_b_144_ = v_a_146_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2___redArg(lean_object* v_upperBound_168_, lean_object* v_funIdx_169_, lean_object* v_paramIdx_170_, lean_object* v_a_171_, lean_object* v_b_172_){
_start:
{
uint8_t v___x_173_; 
v___x_173_ = lean_nat_dec_lt(v_a_171_, v_upperBound_168_);
if (v___x_173_ == 0)
{
lean_dec(v_a_171_);
lean_dec(v_paramIdx_170_);
return v_b_172_;
}
else
{
lean_object* v_graph_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v_graph_174_ = lean_ctor_get(v_b_172_, 0);
v___x_175_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_176_ = lean_array_get_borrowed(v___x_175_, v_graph_174_, v_a_171_);
v___x_177_ = lean_array_get_size(v___x_176_);
v___x_178_ = lean_unsigned_to_nat(0u);
lean_inc(v_paramIdx_170_);
v___x_179_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1___redArg(v___x_177_, v_a_171_, v_funIdx_169_, v_paramIdx_170_, v___x_178_, v_b_172_);
v___x_180_ = lean_unsigned_to_nat(1u);
v___x_181_ = lean_nat_add(v_a_171_, v___x_180_);
lean_dec(v_a_171_);
v_a_171_ = v___x_181_;
v_b_172_ = v___x_179_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_setVarying(lean_object* v_funIdx_183_, lean_object* v_paramIdx_184_, lean_object* v_info_185_){
_start:
{
uint8_t v___x_186_; 
v___x_186_ = l_Lean_Elab_FixedParams_Info_mayBeFixed(v_funIdx_183_, v_paramIdx_184_, v_info_185_);
if (v___x_186_ == 0)
{
lean_dec(v_paramIdx_184_);
return v_info_185_;
}
else
{
lean_object* v_graph_187_; lean_object* v_revDeps_188_; lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_216_; 
v_graph_187_ = lean_ctor_get(v_info_185_, 0);
v_revDeps_188_ = lean_ctor_get(v_info_185_, 1);
v_isSharedCheck_216_ = !lean_is_exclusive(v_info_185_);
if (v_isSharedCheck_216_ == 0)
{
v___x_190_ = v_info_185_;
v_isShared_191_ = v_isSharedCheck_216_;
goto v_resetjp_189_;
}
else
{
lean_inc(v_revDeps_188_);
lean_inc(v_graph_187_);
lean_dec(v_info_185_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_216_;
goto v_resetjp_189_;
}
v_resetjp_189_:
{
lean_object* v___x_192_; lean_object* v___y_194_; lean_object* v___x_207_; uint8_t v___x_208_; 
v___x_192_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_207_ = lean_array_get_size(v_graph_187_);
v___x_208_ = lean_nat_dec_lt(v_funIdx_183_, v___x_207_);
if (v___x_208_ == 0)
{
v___y_194_ = v_graph_187_;
goto v___jp_193_;
}
else
{
lean_object* v_xs_209_; lean_object* v_v_210_; lean_object* v___x_211_; lean_object* v_xs_x27_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; 
v_xs_209_ = lean_ensure_exclusive_array(v_graph_187_);
v_v_210_ = lean_array_fget_borrowed(v_xs_209_, v_funIdx_183_);
v___x_211_ = lean_box(0);
v_xs_x27_212_ = lean_array_fset_exclusive_no_dec(v_xs_209_, v_funIdx_183_, v___x_211_);
v___x_213_ = lean_box(0);
v___x_214_ = lean_array_set(v_v_210_, v_paramIdx_184_, v___x_213_);
v___x_215_ = lean_array_fset(v_xs_x27_212_, v_funIdx_183_, v___x_214_);
v___y_194_ = v___x_215_;
goto v___jp_193_;
}
v___jp_193_:
{
lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v_info_198_; 
v___x_195_ = lean_array_get_size(v___y_194_);
v___x_196_ = lean_unsigned_to_nat(0u);
if (v_isShared_191_ == 0)
{
lean_ctor_set(v___x_190_, 0, v___y_194_);
v_info_198_ = v___x_190_;
goto v_reusejp_197_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___y_194_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v_revDeps_188_);
v_info_198_ = v_reuseFailAlloc_206_;
goto v_reusejp_197_;
}
v_reusejp_197_:
{
lean_object* v___x_199_; lean_object* v_revDeps_200_; lean_object* v___x_201_; lean_object* v___x_202_; size_t v_sz_203_; size_t v___x_204_; lean_object* v___x_205_; 
lean_inc(v_paramIdx_184_);
v___x_199_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2___redArg(v___x_195_, v_funIdx_183_, v_paramIdx_184_, v___x_196_, v_info_198_);
v_revDeps_200_ = lean_ctor_get(v___x_199_, 1);
v___x_201_ = lean_array_get_borrowed(v___x_192_, v_revDeps_200_, v_funIdx_183_);
v___x_202_ = lean_array_get(v___x_192_, v___x_201_, v_paramIdx_184_);
lean_dec(v_paramIdx_184_);
v_sz_203_ = lean_array_size(v___x_202_);
v___x_204_ = ((size_t)0ULL);
v___x_205_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParams_Info_setVarying_spec__0(v_funIdx_183_, v___x_202_, v_sz_203_, v___x_204_, v___x_199_);
lean_dec(v___x_202_);
return v___x_205_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParams_Info_setVarying_spec__0(lean_object* v_funIdx_217_, lean_object* v_as_218_, size_t v_sz_219_, size_t v_i_220_, lean_object* v_b_221_){
_start:
{
uint8_t v___x_222_; 
v___x_222_ = lean_usize_dec_lt(v_i_220_, v_sz_219_);
if (v___x_222_ == 0)
{
return v_b_221_;
}
else
{
lean_object* v_a_223_; lean_object* v___x_224_; size_t v___x_225_; size_t v___x_226_; 
v_a_223_ = lean_array_uget_borrowed(v_as_218_, v_i_220_);
lean_inc(v_a_223_);
v___x_224_ = l_Lean_Elab_FixedParams_Info_setVarying(v_funIdx_217_, v_a_223_, v_b_221_);
v___x_225_ = ((size_t)1ULL);
v___x_226_ = lean_usize_add(v_i_220_, v___x_225_);
v_i_220_ = v___x_226_;
v_b_221_ = v___x_224_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParams_Info_setVarying_spec__0___boxed(lean_object* v_funIdx_228_, lean_object* v_as_229_, lean_object* v_sz_230_, lean_object* v_i_231_, lean_object* v_b_232_){
_start:
{
size_t v_sz_boxed_233_; size_t v_i_boxed_234_; lean_object* v_res_235_; 
v_sz_boxed_233_ = lean_unbox_usize(v_sz_230_);
lean_dec(v_sz_230_);
v_i_boxed_234_ = lean_unbox_usize(v_i_231_);
lean_dec(v_i_231_);
v_res_235_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParams_Info_setVarying_spec__0(v_funIdx_228_, v_as_229_, v_sz_boxed_233_, v_i_boxed_234_, v_b_232_);
lean_dec_ref(v_as_229_);
lean_dec(v_funIdx_228_);
return v_res_235_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2___redArg___boxed(lean_object* v_upperBound_236_, lean_object* v_funIdx_237_, lean_object* v_paramIdx_238_, lean_object* v_a_239_, lean_object* v_b_240_){
_start:
{
lean_object* v_res_241_; 
v_res_241_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2___redArg(v_upperBound_236_, v_funIdx_237_, v_paramIdx_238_, v_a_239_, v_b_240_);
lean_dec(v_funIdx_237_);
lean_dec(v_upperBound_236_);
return v_res_241_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1___redArg___boxed(lean_object* v_upperBound_242_, lean_object* v_next_243_, lean_object* v_funIdx_244_, lean_object* v_paramIdx_245_, lean_object* v_a_246_, lean_object* v_b_247_){
_start:
{
lean_object* v_res_248_; 
v_res_248_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1___redArg(v_upperBound_242_, v_next_243_, v_funIdx_244_, v_paramIdx_245_, v_a_246_, v_b_247_);
lean_dec(v_funIdx_244_);
lean_dec(v_next_243_);
lean_dec(v_upperBound_242_);
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_setVarying___boxed(lean_object* v_funIdx_249_, lean_object* v_paramIdx_250_, lean_object* v_info_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l_Lean_Elab_FixedParams_Info_setVarying(v_funIdx_249_, v_paramIdx_250_, v_info_251_);
lean_dec(v_funIdx_249_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1(lean_object* v_upperBound_253_, lean_object* v_next_254_, lean_object* v_funIdx_255_, lean_object* v_paramIdx_256_, lean_object* v_inst_257_, lean_object* v_R_258_, lean_object* v_a_259_, lean_object* v_b_260_, lean_object* v_c_261_){
_start:
{
lean_object* v___x_262_; 
v___x_262_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1___redArg(v_upperBound_253_, v_next_254_, v_funIdx_255_, v_paramIdx_256_, v_a_259_, v_b_260_);
return v___x_262_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1___boxed(lean_object* v_upperBound_263_, lean_object* v_next_264_, lean_object* v_funIdx_265_, lean_object* v_paramIdx_266_, lean_object* v_inst_267_, lean_object* v_R_268_, lean_object* v_a_269_, lean_object* v_b_270_, lean_object* v_c_271_){
_start:
{
lean_object* v_res_272_; 
v_res_272_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1(v_upperBound_263_, v_next_264_, v_funIdx_265_, v_paramIdx_266_, v_inst_267_, v_R_268_, v_a_269_, v_b_270_, v_c_271_);
lean_dec(v_funIdx_265_);
lean_dec(v_next_264_);
lean_dec(v_upperBound_263_);
return v_res_272_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2(lean_object* v_upperBound_273_, lean_object* v_funIdx_274_, lean_object* v_paramIdx_275_, lean_object* v_inst_276_, lean_object* v_R_277_, lean_object* v_a_278_, lean_object* v_b_279_, lean_object* v_c_280_){
_start:
{
lean_object* v___x_281_; 
v___x_281_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2___redArg(v_upperBound_273_, v_funIdx_274_, v_paramIdx_275_, v_a_278_, v_b_279_);
return v___x_281_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2___boxed(lean_object* v_upperBound_282_, lean_object* v_funIdx_283_, lean_object* v_paramIdx_284_, lean_object* v_inst_285_, lean_object* v_R_286_, lean_object* v_a_287_, lean_object* v_b_288_, lean_object* v_c_289_){
_start:
{
lean_object* v_res_290_; 
v_res_290_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2(v_upperBound_282_, v_funIdx_283_, v_paramIdx_284_, v_inst_285_, v_R_286_, v_a_287_, v_b_288_, v_c_289_);
lean_dec(v_funIdx_283_);
lean_dec(v_upperBound_282_);
return v_res_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_getCallerParam_x3f(lean_object* v_calleeIdx_291_, lean_object* v_argIdx_292_, lean_object* v_callerIdx_293_, lean_object* v_info_294_){
_start:
{
lean_object* v_graph_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; 
v_graph_295_ = lean_ctor_get(v_info_294_, 0);
v___x_296_ = lean_box(0);
v___x_297_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_298_ = lean_array_get_borrowed(v___x_297_, v_graph_295_, v_calleeIdx_291_);
v___x_299_ = lean_array_get_borrowed(v___x_296_, v___x_298_, v_argIdx_292_);
if (!lean_is_scalar(v___x_299_))
{
lean_object* v_val_300_; lean_object* v___x_301_; 
v_val_300_ = lean_ctor_get(v___x_299_, 0);
v___x_301_ = lean_array_get_borrowed(v___x_296_, v_val_300_, v_callerIdx_293_);
lean_inc(v___x_301_);
return v___x_301_;
}
else
{
return v___x_296_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_getCallerParam_x3f___boxed(lean_object* v_calleeIdx_302_, lean_object* v_argIdx_303_, lean_object* v_callerIdx_304_, lean_object* v_info_305_){
_start:
{
lean_object* v_res_306_; 
v_res_306_ = l_Lean_Elab_FixedParams_Info_getCallerParam_x3f(v_calleeIdx_302_, v_argIdx_303_, v_callerIdx_304_, v_info_305_);
lean_dec_ref(v_info_305_);
lean_dec(v_callerIdx_304_);
lean_dec(v_argIdx_303_);
lean_dec(v_calleeIdx_302_);
return v_res_306_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2___redArg(lean_object* v_upperBound_307_, lean_object* v_val_308_, lean_object* v_calleeIdx_309_, lean_object* v_argIdx_310_, lean_object* v_a_311_, lean_object* v_b_312_){
_start:
{
lean_object* v_a_314_; uint8_t v___x_318_; 
v___x_318_ = lean_nat_dec_lt(v_a_311_, v_upperBound_307_);
if (v___x_318_ == 0)
{
lean_dec(v_a_311_);
lean_dec(v_argIdx_310_);
return v_b_312_;
}
else
{
lean_object* v___x_319_; 
v___x_319_ = lean_array_fget_borrowed(v_val_308_, v_a_311_);
if (lean_obj_tag(v___x_319_) == 1)
{
lean_object* v_val_320_; lean_object* v___x_321_; 
v_val_320_ = lean_ctor_get(v___x_319_, 0);
lean_inc(v_val_320_);
lean_inc(v_argIdx_310_);
v___x_321_ = l_Lean_Elab_FixedParams_Info_setCallerParam(v_calleeIdx_309_, v_argIdx_310_, v_a_311_, v_val_320_, v_b_312_);
v_a_314_ = v___x_321_;
goto v___jp_313_;
}
else
{
v_a_314_ = v_b_312_;
goto v___jp_313_;
}
}
v___jp_313_:
{
lean_object* v___x_315_; lean_object* v___x_316_; 
v___x_315_ = lean_unsigned_to_nat(1u);
v___x_316_ = lean_nat_add(v_a_311_, v___x_315_);
lean_dec(v_a_311_);
v_a_311_ = v___x_316_;
v_b_312_ = v_a_314_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_setCallerParam(lean_object* v_calleeIdx_322_, lean_object* v_argIdx_323_, lean_object* v_callerIdx_324_, lean_object* v_paramIdx_325_, lean_object* v_info_326_){
_start:
{
lean_object* v_info_328_; lean_object* v_graph_329_; uint8_t v___x_333_; 
v___x_333_ = l_Lean_Elab_FixedParams_Info_mayBeFixed(v_calleeIdx_322_, v_argIdx_323_, v_info_326_);
if (v___x_333_ == 0)
{
lean_dec(v_paramIdx_325_);
lean_dec(v_argIdx_323_);
return v_info_326_;
}
else
{
uint8_t v___x_334_; 
v___x_334_ = l_Lean_Elab_FixedParams_Info_mayBeFixed(v_callerIdx_324_, v_paramIdx_325_, v_info_326_);
if (v___x_334_ == 0)
{
lean_object* v___x_335_; 
lean_dec(v_paramIdx_325_);
v___x_335_ = l_Lean_Elab_FixedParams_Info_setVarying(v_calleeIdx_322_, v_argIdx_323_, v_info_326_);
return v___x_335_;
}
else
{
lean_object* v___x_336_; 
v___x_336_ = l_Lean_Elab_FixedParams_Info_getCallerParam_x3f(v_calleeIdx_322_, v_argIdx_323_, v_callerIdx_324_, v_info_326_);
if (lean_obj_tag(v___x_336_) == 1)
{
lean_object* v_val_337_; uint8_t v___x_338_; 
v_val_337_ = lean_ctor_get(v___x_336_, 0);
lean_inc(v_val_337_);
lean_dec_ref_known(v___x_336_, 1);
v___x_338_ = lean_nat_dec_eq(v_paramIdx_325_, v_val_337_);
lean_dec(v_val_337_);
lean_dec(v_paramIdx_325_);
if (v___x_338_ == 0)
{
lean_object* v___x_339_; 
v___x_339_ = l_Lean_Elab_FixedParams_Info_setVarying(v_calleeIdx_322_, v_argIdx_323_, v_info_326_);
return v___x_339_;
}
else
{
lean_dec(v_argIdx_323_);
return v_info_326_;
}
}
else
{
lean_object* v_graph_340_; lean_object* v_revDeps_341_; lean_object* v___x_343_; uint8_t v_isShared_344_; uint8_t v_isSharedCheck_386_; 
lean_dec(v___x_336_);
v_graph_340_ = lean_ctor_get(v_info_326_, 0);
v_revDeps_341_ = lean_ctor_get(v_info_326_, 1);
v_isSharedCheck_386_ = !lean_is_exclusive(v_info_326_);
if (v_isSharedCheck_386_ == 0)
{
v___x_343_ = v_info_326_;
v_isShared_344_ = v_isSharedCheck_386_;
goto v_resetjp_342_;
}
else
{
lean_inc(v_revDeps_341_);
lean_inc(v_graph_340_);
lean_dec(v_info_326_);
v___x_343_ = lean_box(0);
v_isShared_344_ = v_isSharedCheck_386_;
goto v_resetjp_342_;
}
v_resetjp_342_:
{
lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___y_348_; lean_object* v___x_359_; uint8_t v___x_360_; 
v___x_345_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_346_ = lean_box(0);
v___x_359_ = lean_array_get_size(v_graph_340_);
v___x_360_ = lean_nat_dec_lt(v_calleeIdx_322_, v___x_359_);
if (v___x_360_ == 0)
{
v___y_348_ = v_graph_340_;
goto v___jp_347_;
}
else
{
lean_object* v_xs_361_; lean_object* v_v_362_; lean_object* v___x_363_; lean_object* v_xs_x27_364_; lean_object* v___y_366_; lean_object* v___x_368_; uint8_t v___x_369_; 
v_xs_361_ = lean_ensure_exclusive_array(v_graph_340_);
v_v_362_ = lean_array_fget_borrowed(v_xs_361_, v_calleeIdx_322_);
v___x_363_ = lean_box(0);
v_xs_x27_364_ = lean_array_fset_exclusive_no_dec(v_xs_361_, v_calleeIdx_322_, v___x_363_);
v___x_368_ = lean_array_get_size(v_v_362_);
v___x_369_ = lean_nat_dec_lt(v_argIdx_323_, v___x_368_);
if (v___x_369_ == 0)
{
v___y_366_ = v_v_362_;
goto v___jp_365_;
}
else
{
lean_object* v_xs_370_; lean_object* v_v_371_; lean_object* v_xs_x27_372_; lean_object* v___y_374_; 
v_xs_370_ = lean_ensure_exclusive_array(v_v_362_);
v_v_371_ = lean_array_fget_borrowed(v_xs_370_, v_argIdx_323_);
v_xs_x27_372_ = lean_array_fset_exclusive_no_dec(v_xs_370_, v_argIdx_323_, v___x_363_);
if (!lean_is_scalar(v_v_371_))
{
lean_object* v_val_376_; lean_object* v___x_378_; uint8_t v_isShared_379_; uint8_t v_isSharedCheck_385_; 
v_val_376_ = lean_ctor_get(v_v_371_, 0);
v_isSharedCheck_385_ = !lean_is_exclusive(v_v_371_);
if (v_isSharedCheck_385_ == 0)
{
v___x_378_ = v_v_371_;
v_isShared_379_ = v_isSharedCheck_385_;
goto v_resetjp_377_;
}
else
{
lean_inc(v_val_376_);
lean_dec(v_v_371_);
v___x_378_ = lean_box(0);
v_isShared_379_ = v_isSharedCheck_385_;
goto v_resetjp_377_;
}
v_resetjp_377_:
{
lean_object* v___x_381_; 
lean_inc(v_paramIdx_325_);
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 0, v_paramIdx_325_);
v___x_381_ = v___x_378_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_384_; 
v_reuseFailAlloc_384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_384_, 0, v_paramIdx_325_);
v___x_381_ = v_reuseFailAlloc_384_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
lean_object* v___x_382_; lean_object* v___x_383_; 
v___x_382_ = lean_array_set(v_val_376_, v_callerIdx_324_, v___x_381_);
v___x_383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_383_, 0, v___x_382_);
v___y_374_ = v___x_383_;
goto v___jp_373_;
}
}
}
else
{
v___y_374_ = v_v_371_;
goto v___jp_373_;
}
v___jp_373_:
{
lean_object* v___x_375_; 
v___x_375_ = lean_array_fset(v_xs_x27_372_, v_argIdx_323_, v___y_374_);
v___y_366_ = v___x_375_;
goto v___jp_365_;
}
}
v___jp_365_:
{
lean_object* v___x_367_; 
v___x_367_ = lean_array_fset(v_xs_x27_364_, v_calleeIdx_322_, v___y_366_);
v___y_348_ = v___x_367_;
goto v___jp_347_;
}
}
v___jp_347_:
{
lean_object* v_info_350_; 
lean_inc_ref(v___y_348_);
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 0, v___y_348_);
v_info_350_ = v___x_343_;
goto v_reusejp_349_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v___y_348_);
lean_ctor_set(v_reuseFailAlloc_358_, 1, v_revDeps_341_);
v_info_350_ = v_reuseFailAlloc_358_;
goto v_reusejp_349_;
}
v_reusejp_349_:
{
lean_object* v___x_351_; lean_object* v___x_352_; 
v___x_351_ = lean_array_get_borrowed(v___x_345_, v___y_348_, v_callerIdx_324_);
v___x_352_ = lean_array_get_borrowed(v___x_346_, v___x_351_, v_paramIdx_325_);
if (lean_obj_tag(v___x_352_) == 1)
{
lean_object* v_val_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v_graph_357_; 
lean_inc_ref(v___x_352_);
lean_dec_ref(v___y_348_);
v_val_353_ = lean_ctor_get(v___x_352_, 0);
lean_inc(v_val_353_);
lean_dec_ref_known(v___x_352_, 1);
v___x_354_ = lean_array_get_size(v_val_353_);
v___x_355_ = lean_unsigned_to_nat(0u);
lean_inc(v_argIdx_323_);
v___x_356_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2___redArg(v___x_354_, v_val_353_, v_calleeIdx_322_, v_argIdx_323_, v___x_355_, v_info_350_);
lean_dec(v_val_353_);
v_graph_357_ = lean_ctor_get(v___x_356_, 0);
lean_inc_ref(v_graph_357_);
v_info_328_ = v___x_356_;
v_graph_329_ = v_graph_357_;
goto v___jp_327_;
}
else
{
v_info_328_ = v_info_350_;
v_graph_329_ = v___y_348_;
goto v___jp_327_;
}
}
}
}
}
}
}
v___jp_327_:
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_330_ = lean_array_get_size(v_graph_329_);
lean_dec_ref(v_graph_329_);
v___x_331_ = lean_unsigned_to_nat(0u);
v___x_332_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1___redArg(v___x_330_, v_calleeIdx_322_, v_argIdx_323_, v_callerIdx_324_, v_paramIdx_325_, v___x_331_, v_info_328_);
lean_dec(v_argIdx_323_);
return v___x_332_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0___redArg(lean_object* v_upperBound_387_, lean_object* v_next_388_, lean_object* v_calleeIdx_389_, lean_object* v_argIdx_390_, lean_object* v_callerIdx_391_, lean_object* v_paramIdx_392_, lean_object* v_a_393_, lean_object* v_b_394_){
_start:
{
lean_object* v_a_396_; uint8_t v___x_400_; 
v___x_400_ = lean_nat_dec_lt(v_a_393_, v_upperBound_387_);
if (v___x_400_ == 0)
{
lean_dec(v_a_393_);
lean_dec(v_paramIdx_392_);
return v_b_394_;
}
else
{
lean_object* v_graph_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; 
v_graph_401_ = lean_ctor_get(v_b_394_, 0);
v___x_402_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_403_ = lean_box(0);
v___x_404_ = lean_array_get_borrowed(v___x_402_, v_graph_401_, v_next_388_);
v___x_405_ = lean_array_get_borrowed(v___x_403_, v___x_404_, v_a_393_);
if (lean_obj_tag(v___x_405_) == 1)
{
lean_object* v_val_406_; lean_object* v___x_407_; 
v_val_406_ = lean_ctor_get(v___x_405_, 0);
v___x_407_ = lean_array_get_borrowed(v___x_403_, v_val_406_, v_calleeIdx_389_);
if (lean_obj_tag(v___x_407_) == 1)
{
lean_object* v_val_408_; uint8_t v___x_409_; 
v_val_408_ = lean_ctor_get(v___x_407_, 0);
v___x_409_ = lean_nat_dec_eq(v_val_408_, v_argIdx_390_);
if (v___x_409_ == 0)
{
v_a_396_ = v_b_394_;
goto v___jp_395_;
}
else
{
lean_object* v___x_410_; 
lean_inc(v_paramIdx_392_);
lean_inc(v_a_393_);
v___x_410_ = l_Lean_Elab_FixedParams_Info_setCallerParam(v_next_388_, v_a_393_, v_callerIdx_391_, v_paramIdx_392_, v_b_394_);
v_a_396_ = v___x_410_;
goto v___jp_395_;
}
}
else
{
v_a_396_ = v_b_394_;
goto v___jp_395_;
}
}
else
{
v_a_396_ = v_b_394_;
goto v___jp_395_;
}
}
v___jp_395_:
{
lean_object* v___x_397_; lean_object* v___x_398_; 
v___x_397_ = lean_unsigned_to_nat(1u);
v___x_398_ = lean_nat_add(v_a_393_, v___x_397_);
lean_dec(v_a_393_);
v_a_393_ = v___x_398_;
v_b_394_ = v_a_396_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1___redArg(lean_object* v_upperBound_411_, lean_object* v_calleeIdx_412_, lean_object* v_argIdx_413_, lean_object* v_callerIdx_414_, lean_object* v_paramIdx_415_, lean_object* v_a_416_, lean_object* v_b_417_){
_start:
{
uint8_t v___x_418_; 
v___x_418_ = lean_nat_dec_lt(v_a_416_, v_upperBound_411_);
if (v___x_418_ == 0)
{
lean_dec(v_a_416_);
lean_dec(v_paramIdx_415_);
return v_b_417_;
}
else
{
lean_object* v_graph_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
v_graph_419_ = lean_ctor_get(v_b_417_, 0);
v___x_420_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_421_ = lean_array_get_borrowed(v___x_420_, v_graph_419_, v_a_416_);
v___x_422_ = lean_array_get_size(v___x_421_);
v___x_423_ = lean_unsigned_to_nat(0u);
lean_inc(v_paramIdx_415_);
v___x_424_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0___redArg(v___x_422_, v_a_416_, v_calleeIdx_412_, v_argIdx_413_, v_callerIdx_414_, v_paramIdx_415_, v___x_423_, v_b_417_);
v___x_425_ = lean_unsigned_to_nat(1u);
v___x_426_ = lean_nat_add(v_a_416_, v___x_425_);
lean_dec(v_a_416_);
v_a_416_ = v___x_426_;
v_b_417_ = v___x_424_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1___redArg___boxed(lean_object* v_upperBound_428_, lean_object* v_calleeIdx_429_, lean_object* v_argIdx_430_, lean_object* v_callerIdx_431_, lean_object* v_paramIdx_432_, lean_object* v_a_433_, lean_object* v_b_434_){
_start:
{
lean_object* v_res_435_; 
v_res_435_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1___redArg(v_upperBound_428_, v_calleeIdx_429_, v_argIdx_430_, v_callerIdx_431_, v_paramIdx_432_, v_a_433_, v_b_434_);
lean_dec(v_callerIdx_431_);
lean_dec(v_argIdx_430_);
lean_dec(v_calleeIdx_429_);
lean_dec(v_upperBound_428_);
return v_res_435_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2___redArg___boxed(lean_object* v_upperBound_436_, lean_object* v_val_437_, lean_object* v_calleeIdx_438_, lean_object* v_argIdx_439_, lean_object* v_a_440_, lean_object* v_b_441_){
_start:
{
lean_object* v_res_442_; 
v_res_442_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2___redArg(v_upperBound_436_, v_val_437_, v_calleeIdx_438_, v_argIdx_439_, v_a_440_, v_b_441_);
lean_dec(v_calleeIdx_438_);
lean_dec_ref(v_val_437_);
lean_dec(v_upperBound_436_);
return v_res_442_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0___redArg___boxed(lean_object* v_upperBound_443_, lean_object* v_next_444_, lean_object* v_calleeIdx_445_, lean_object* v_argIdx_446_, lean_object* v_callerIdx_447_, lean_object* v_paramIdx_448_, lean_object* v_a_449_, lean_object* v_b_450_){
_start:
{
lean_object* v_res_451_; 
v_res_451_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0___redArg(v_upperBound_443_, v_next_444_, v_calleeIdx_445_, v_argIdx_446_, v_callerIdx_447_, v_paramIdx_448_, v_a_449_, v_b_450_);
lean_dec(v_callerIdx_447_);
lean_dec(v_argIdx_446_);
lean_dec(v_calleeIdx_445_);
lean_dec(v_next_444_);
lean_dec(v_upperBound_443_);
return v_res_451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_setCallerParam___boxed(lean_object* v_calleeIdx_452_, lean_object* v_argIdx_453_, lean_object* v_callerIdx_454_, lean_object* v_paramIdx_455_, lean_object* v_info_456_){
_start:
{
lean_object* v_res_457_; 
v_res_457_ = l_Lean_Elab_FixedParams_Info_setCallerParam(v_calleeIdx_452_, v_argIdx_453_, v_callerIdx_454_, v_paramIdx_455_, v_info_456_);
lean_dec(v_callerIdx_454_);
lean_dec(v_calleeIdx_452_);
return v_res_457_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0(lean_object* v_upperBound_458_, lean_object* v_next_459_, lean_object* v_calleeIdx_460_, lean_object* v_argIdx_461_, lean_object* v_callerIdx_462_, lean_object* v_paramIdx_463_, lean_object* v_inst_464_, lean_object* v_R_465_, lean_object* v_a_466_, lean_object* v_b_467_, lean_object* v_c_468_){
_start:
{
lean_object* v___x_469_; 
v___x_469_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0___redArg(v_upperBound_458_, v_next_459_, v_calleeIdx_460_, v_argIdx_461_, v_callerIdx_462_, v_paramIdx_463_, v_a_466_, v_b_467_);
return v___x_469_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0___boxed(lean_object* v_upperBound_470_, lean_object* v_next_471_, lean_object* v_calleeIdx_472_, lean_object* v_argIdx_473_, lean_object* v_callerIdx_474_, lean_object* v_paramIdx_475_, lean_object* v_inst_476_, lean_object* v_R_477_, lean_object* v_a_478_, lean_object* v_b_479_, lean_object* v_c_480_){
_start:
{
lean_object* v_res_481_; 
v_res_481_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0(v_upperBound_470_, v_next_471_, v_calleeIdx_472_, v_argIdx_473_, v_callerIdx_474_, v_paramIdx_475_, v_inst_476_, v_R_477_, v_a_478_, v_b_479_, v_c_480_);
lean_dec(v_callerIdx_474_);
lean_dec(v_argIdx_473_);
lean_dec(v_calleeIdx_472_);
lean_dec(v_next_471_);
lean_dec(v_upperBound_470_);
return v_res_481_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1(lean_object* v_upperBound_482_, lean_object* v_calleeIdx_483_, lean_object* v_argIdx_484_, lean_object* v_callerIdx_485_, lean_object* v_paramIdx_486_, lean_object* v_inst_487_, lean_object* v_R_488_, lean_object* v_a_489_, lean_object* v_b_490_, lean_object* v_c_491_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1___redArg(v_upperBound_482_, v_calleeIdx_483_, v_argIdx_484_, v_callerIdx_485_, v_paramIdx_486_, v_a_489_, v_b_490_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1___boxed(lean_object* v_upperBound_493_, lean_object* v_calleeIdx_494_, lean_object* v_argIdx_495_, lean_object* v_callerIdx_496_, lean_object* v_paramIdx_497_, lean_object* v_inst_498_, lean_object* v_R_499_, lean_object* v_a_500_, lean_object* v_b_501_, lean_object* v_c_502_){
_start:
{
lean_object* v_res_503_; 
v_res_503_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1(v_upperBound_493_, v_calleeIdx_494_, v_argIdx_495_, v_callerIdx_496_, v_paramIdx_497_, v_inst_498_, v_R_499_, v_a_500_, v_b_501_, v_c_502_);
lean_dec(v_callerIdx_496_);
lean_dec(v_argIdx_495_);
lean_dec(v_calleeIdx_494_);
lean_dec(v_upperBound_493_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2(lean_object* v_upperBound_504_, lean_object* v_val_505_, lean_object* v_calleeIdx_506_, lean_object* v_argIdx_507_, lean_object* v_inst_508_, lean_object* v_R_509_, lean_object* v_a_510_, lean_object* v_b_511_, lean_object* v_c_512_){
_start:
{
lean_object* v___x_513_; 
v___x_513_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2___redArg(v_upperBound_504_, v_val_505_, v_calleeIdx_506_, v_argIdx_507_, v_a_510_, v_b_511_);
return v___x_513_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2___boxed(lean_object* v_upperBound_514_, lean_object* v_val_515_, lean_object* v_calleeIdx_516_, lean_object* v_argIdx_517_, lean_object* v_inst_518_, lean_object* v_R_519_, lean_object* v_a_520_, lean_object* v_b_521_, lean_object* v_c_522_){
_start:
{
lean_object* v_res_523_; 
v_res_523_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2(v_upperBound_514_, v_val_515_, v_calleeIdx_516_, v_argIdx_517_, v_inst_518_, v_R_519_, v_a_520_, v_b_521_, v_c_522_);
lean_dec(v_calleeIdx_516_);
lean_dec_ref(v_val_515_);
lean_dec(v_upperBound_514_);
return v_res_523_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Elab_FixedParams_Info_format_spec__2(lean_object* v_a_524_){
_start:
{
lean_object* v___x_525_; 
v___x_525_ = lean_nat_to_int(v_a_524_);
return v___x_525_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Lean_Elab_FixedParams_Info_format_spec__1_spec__1(lean_object* v_x_526_, lean_object* v_x_527_, lean_object* v_x_528_){
_start:
{
if (!lean_is_scalar(v_x_528_))
{
lean_object* v_head_529_; lean_object* v_tail_530_; lean_object* v___x_532_; uint8_t v_isShared_533_; uint8_t v_isSharedCheck_539_; 
v_head_529_ = lean_ctor_get(v_x_528_, 0);
v_tail_530_ = lean_ctor_get(v_x_528_, 1);
v_isSharedCheck_539_ = !lean_is_exclusive(v_x_528_);
if (v_isSharedCheck_539_ == 0)
{
v___x_532_ = v_x_528_;
v_isShared_533_ = v_isSharedCheck_539_;
goto v_resetjp_531_;
}
else
{
lean_inc(v_tail_530_);
lean_inc(v_head_529_);
lean_dec(v_x_528_);
v___x_532_ = lean_box(0);
v_isShared_533_ = v_isSharedCheck_539_;
goto v_resetjp_531_;
}
v_resetjp_531_:
{
lean_object* v___x_535_; 
lean_inc(v_x_526_);
if (v_isShared_533_ == 0)
{
lean_ctor_set_tag(v___x_532_, 5);
lean_ctor_set(v___x_532_, 1, v_x_526_);
lean_ctor_set(v___x_532_, 0, v_x_527_);
v___x_535_ = v___x_532_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_538_; 
v_reuseFailAlloc_538_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_538_, 0, v_x_527_);
lean_ctor_set(v_reuseFailAlloc_538_, 1, v_x_526_);
v___x_535_ = v_reuseFailAlloc_538_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
lean_object* v___x_536_; 
v___x_536_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_536_, 0, v___x_535_);
lean_ctor_set(v___x_536_, 1, v_head_529_);
v_x_527_ = v___x_536_;
v_x_528_ = v_tail_530_;
goto _start;
}
}
}
else
{
lean_dec(v_x_526_);
return v_x_527_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Lean_Elab_FixedParams_Info_format_spec__1(lean_object* v_x_540_, lean_object* v_x_541_){
_start:
{
if (!lean_is_scalar(v_x_540_))
{
lean_object* v_tail_543_; 
v_tail_543_ = lean_ctor_get(v_x_540_, 1);
if (!lean_is_scalar(v_tail_543_))
{
lean_object* v_head_545_; lean_object* v___x_546_; 
lean_inc_ref(v_tail_543_);
v_head_545_ = lean_ctor_get(v_x_540_, 0);
lean_inc(v_head_545_);
lean_dec_ref_known(v_x_540_, 2);
v___x_546_ = l_List_foldl___at___00Std_Format_joinSep___at___00Lean_Elab_FixedParams_Info_format_spec__1_spec__1(v_x_541_, v_head_545_, v_tail_543_);
return v___x_546_;
}
else
{
lean_object* v_head_544_; 
lean_dec(v_x_541_);
v_head_544_ = lean_ctor_get(v_x_540_, 0);
lean_inc(v_head_544_);
lean_dec_ref_known(v_x_540_, 2);
return v_head_544_;
}
}
else
{
lean_object* v___x_542_; 
lean_dec(v_x_541_);
v___x_542_ = lean_box(0);
return v___x_542_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0(lean_object* v_a_553_, lean_object* v_a_554_){
_start:
{
if (!lean_is_scalar(v_a_553_))
{
lean_object* v_head_556_; lean_object* v_tail_557_; lean_object* v___x_559_; uint8_t v_isShared_560_; uint8_t v_isSharedCheck_581_; 
v_head_556_ = lean_ctor_get(v_a_553_, 0);
v_tail_557_ = lean_ctor_get(v_a_553_, 1);
v_isSharedCheck_581_ = !lean_is_exclusive(v_a_553_);
if (v_isSharedCheck_581_ == 0)
{
v___x_559_ = v_a_553_;
v_isShared_560_ = v_isSharedCheck_581_;
goto v_resetjp_558_;
}
else
{
lean_inc(v_tail_557_);
lean_inc(v_head_556_);
lean_dec(v_a_553_);
v___x_559_ = lean_box(0);
v_isShared_560_ = v_isSharedCheck_581_;
goto v_resetjp_558_;
}
v_resetjp_558_:
{
lean_object* v___y_562_; 
if (!lean_is_scalar(v_head_556_))
{
lean_object* v_val_568_; lean_object* v___x_570_; uint8_t v_isShared_571_; uint8_t v_isSharedCheck_580_; 
v_val_568_ = lean_ctor_get(v_head_556_, 0);
v_isSharedCheck_580_ = !lean_is_exclusive(v_head_556_);
if (v_isSharedCheck_580_ == 0)
{
v___x_570_ = v_head_556_;
v_isShared_571_ = v_isSharedCheck_580_;
goto v_resetjp_569_;
}
else
{
lean_inc(v_val_568_);
lean_dec(v_head_556_);
v___x_570_ = lean_box(0);
v_isShared_571_ = v_isSharedCheck_580_;
goto v_resetjp_569_;
}
v_resetjp_569_:
{
lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_577_; 
v___x_572_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__3));
v___x_573_ = lean_unsigned_to_nat(1u);
v___x_574_ = lean_nat_add(v_val_568_, v___x_573_);
lean_dec(v_val_568_);
v___x_575_ = l_Nat_reprFast(v___x_574_);
lean_dec(v___x_574_);
if (v_isShared_571_ == 0)
{
lean_ctor_set_tag(v___x_570_, 3);
lean_ctor_set(v___x_570_, 0, v___x_575_);
v___x_577_ = v___x_570_;
goto v_reusejp_576_;
}
else
{
lean_object* v_reuseFailAlloc_579_; 
v_reuseFailAlloc_579_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_579_, 0, v___x_575_);
v___x_577_ = v_reuseFailAlloc_579_;
goto v_reusejp_576_;
}
v_reusejp_576_:
{
lean_object* v___x_578_; 
v___x_578_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_578_, 0, v___x_572_);
lean_ctor_set(v___x_578_, 1, v___x_577_);
v___y_562_ = v___x_578_;
goto v___jp_561_;
}
}
}
else
{
lean_object* v___x_567_; 
v___x_567_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__1));
v___y_562_ = v___x_567_;
goto v___jp_561_;
}
v___jp_561_:
{
lean_object* v___x_564_; 
if (v_isShared_560_ == 0)
{
lean_ctor_set(v___x_559_, 1, v_a_554_);
lean_ctor_set(v___x_559_, 0, v___y_562_);
v___x_564_ = v___x_559_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_566_; 
v_reuseFailAlloc_566_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_566_, 0, v___y_562_);
lean_ctor_set(v_reuseFailAlloc_566_, 1, v_a_554_);
v___x_564_ = v_reuseFailAlloc_566_;
goto v_reusejp_563_;
}
v_reusejp_563_:
{
v_a_553_ = v_tail_557_;
v_a_554_ = v___x_564_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_555_; 
v___x_555_ = l_List_reverse___redArg(v_a_554_);
return v___x_555_;
}
}
}
static lean_object* _init_l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__6(void){
_start:
{
lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_590_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__4));
v___x_591_ = lean_string_length(v___x_590_);
return v___x_591_;
}
}
static lean_object* _init_l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__7(void){
_start:
{
lean_object* v___x_592_; lean_object* v___x_593_; 
v___x_592_ = lean_obj_once(&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__6, &l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__6_once, _init_l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__6);
v___x_593_ = lean_nat_to_int(v___x_592_);
return v___x_593_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3(lean_object* v_a_598_, lean_object* v_a_599_){
_start:
{
if (!lean_is_scalar(v_a_598_))
{
lean_object* v_head_601_; lean_object* v_tail_602_; lean_object* v___x_604_; uint8_t v_isShared_605_; uint8_t v_isSharedCheck_627_; 
v_head_601_ = lean_ctor_get(v_a_598_, 0);
v_tail_602_ = lean_ctor_get(v_a_598_, 1);
v_isSharedCheck_627_ = !lean_is_exclusive(v_a_598_);
if (v_isSharedCheck_627_ == 0)
{
v___x_604_ = v_a_598_;
v_isShared_605_ = v_isSharedCheck_627_;
goto v_resetjp_603_;
}
else
{
lean_inc(v_tail_602_);
lean_inc(v_head_601_);
lean_dec(v_a_598_);
v___x_604_ = lean_box(0);
v_isShared_605_ = v_isSharedCheck_627_;
goto v_resetjp_603_;
}
v_resetjp_603_:
{
lean_object* v___y_607_; 
if (!lean_is_scalar(v_head_601_))
{
lean_object* v_val_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; uint8_t v___x_625_; lean_object* v___x_626_; 
v_val_613_ = lean_ctor_get(v_head_601_, 0);
lean_inc(v_val_613_);
lean_dec_ref_known(v_head_601_, 1);
v___x_614_ = lean_array_to_list(v_val_613_);
v___x_615_ = lean_box(0);
v___x_616_ = l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0(v___x_614_, v___x_615_);
v___x_617_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__3));
v___x_618_ = l_Std_Format_joinSep___at___00Lean_Elab_FixedParams_Info_format_spec__1(v___x_616_, v___x_617_);
v___x_619_ = lean_obj_once(&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__7, &l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__7_once, _init_l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__7);
v___x_620_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__8));
v___x_621_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_621_, 0, v___x_620_);
lean_ctor_set(v___x_621_, 1, v___x_618_);
v___x_622_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_623_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_623_, 0, v___x_621_);
lean_ctor_set(v___x_623_, 1, v___x_622_);
v___x_624_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_624_, 0, v___x_619_);
lean_ctor_set(v___x_624_, 1, v___x_623_);
v___x_625_ = 0;
v___x_626_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_626_, 0, v___x_624_);
lean_ctor_set_uint8(v___x_626_, sizeof(void*)*1, v___x_625_);
v___y_607_ = v___x_626_;
goto v___jp_606_;
}
else
{
lean_object* v___x_612_; 
v___x_612_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__1));
v___y_607_ = v___x_612_;
goto v___jp_606_;
}
v___jp_606_:
{
lean_object* v___x_609_; 
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 1, v_a_599_);
lean_ctor_set(v___x_604_, 0, v___y_607_);
v___x_609_ = v___x_604_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v___y_607_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v_a_599_);
v___x_609_ = v_reuseFailAlloc_611_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
v_a_598_ = v_tail_602_;
v_a_599_ = v___x_609_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_600_; 
v___x_600_ = l_List_reverse___redArg(v_a_599_);
return v___x_600_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__4(lean_object* v_a_631_, lean_object* v_a_632_){
_start:
{
if (!lean_is_scalar(v_a_631_))
{
lean_object* v_head_634_; lean_object* v_tail_635_; lean_object* v___x_637_; uint8_t v_isShared_638_; uint8_t v_isSharedCheck_650_; 
v_head_634_ = lean_ctor_get(v_a_631_, 0);
v_tail_635_ = lean_ctor_get(v_a_631_, 1);
v_isSharedCheck_650_ = !lean_is_exclusive(v_a_631_);
if (v_isSharedCheck_650_ == 0)
{
v___x_637_ = v_a_631_;
v_isShared_638_ = v_isSharedCheck_650_;
goto v_resetjp_636_;
}
else
{
lean_inc(v_tail_635_);
lean_inc(v_head_634_);
lean_dec(v_a_631_);
v___x_637_ = lean_box(0);
v_isShared_638_ = v_isSharedCheck_650_;
goto v_resetjp_636_;
}
v_resetjp_636_:
{
lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_647_; 
v___x_639_ = lean_array_to_list(v_head_634_);
v___x_640_ = lean_box(0);
v___x_641_ = l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3(v___x_639_, v___x_640_);
v___x_642_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__3));
v___x_643_ = l_Std_Format_joinSep___at___00Lean_Elab_FixedParams_Info_format_spec__1(v___x_641_, v___x_642_);
v___x_644_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__4___closed__1));
v___x_645_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_645_, 0, v___x_644_);
lean_ctor_set(v___x_645_, 1, v___x_643_);
if (v_isShared_638_ == 0)
{
lean_ctor_set(v___x_637_, 1, v_a_632_);
lean_ctor_set(v___x_637_, 0, v___x_645_);
v___x_647_ = v___x_637_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v___x_645_);
lean_ctor_set(v_reuseFailAlloc_649_, 1, v_a_632_);
v___x_647_ = v_reuseFailAlloc_649_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
v_a_631_ = v_tail_635_;
v_a_632_ = v___x_647_;
goto _start;
}
}
}
else
{
lean_object* v___x_633_; 
v___x_633_ = l_List_reverse___redArg(v_a_632_);
return v___x_633_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_format(lean_object* v_info_651_){
_start:
{
lean_object* v_graph_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; 
v_graph_652_ = lean_ctor_get(v_info_651_, 0);
lean_inc_ref(v_graph_652_);
lean_dec_ref(v_info_651_);
v___x_653_ = lean_array_to_list(v_graph_652_);
v___x_654_ = lean_box(0);
v___x_655_ = l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__4(v___x_653_, v___x_654_);
v___x_656_ = lean_box(1);
v___x_657_ = l_Std_Format_joinSep___at___00Lean_Elab_FixedParams_Info_format_spec__1(v___x_655_, v___x_656_);
return v___x_657_;
}
}
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__0(lean_object* v_x_660_){
_start:
{
uint8_t v___x_661_; 
v___x_661_ = 0;
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__0___boxed(lean_object* v_x_662_){
_start:
{
uint8_t v_res_663_; lean_object* v_r_664_; 
v_res_663_ = l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__0(v_x_662_);
lean_dec(v_x_662_);
v_r_664_ = lean_box(v_res_663_);
return v_r_664_;
}
}
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__1(lean_object* v_fvarId_665_, lean_object* v_x_666_){
_start:
{
uint8_t v___x_667_; 
v___x_667_ = l_Lean_instBEqFVarId_beq(v_fvarId_665_, v_x_666_);
return v___x_667_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__1___boxed(lean_object* v_fvarId_668_, lean_object* v_x_669_){
_start:
{
uint8_t v_res_670_; lean_object* v_r_671_; 
v_res_670_ = l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__1(v_fvarId_668_, v_x_669_);
lean_dec(v_x_669_);
lean_dec(v_fvarId_668_);
v_r_671_ = lean_box(v_res_670_);
return v_r_671_;
}
}
static lean_object* _init_l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_673_ = lean_box(0);
v___x_674_ = lean_unsigned_to_nat(16u);
v___x_675_ = lean_mk_array(v___x_674_, v___x_673_);
return v___x_675_;
}
}
static lean_object* _init_l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_676_ = lean_obj_once(&l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__1, &l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__1_once, _init_l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__1);
v___x_677_ = lean_unsigned_to_nat(0u);
v___x_678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_678_, 0, v___x_677_);
lean_ctor_set(v___x_678_, 1, v___x_676_);
return v___x_678_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg(lean_object* v_e_679_, lean_object* v_fvarId_680_, lean_object* v___y_681_){
_start:
{
lean_object* v___f_683_; lean_object* v___f_684_; lean_object* v___x_685_; uint8_t v_fst_687_; lean_object* v_mctx_688_; lean_object* v___y_706_; lean_object* v_mctx_711_; lean_object* v___x_712_; lean_object* v___x_713_; uint8_t v___x_714_; 
v___f_683_ = ((lean_object*)(l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__0));
v___f_684_ = lean_alloc_closure((void*)(l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_684_, 0, v_fvarId_680_);
v___x_685_ = lean_st_ref_get(v___y_681_);
v_mctx_711_ = lean_ctor_get(v___x_685_, 0);
lean_inc_ref_n(v_mctx_711_, 2);
lean_dec(v___x_685_);
v___x_712_ = lean_obj_once(&l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2, &l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2_once, _init_l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2);
v___x_713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_713_, 0, v___x_712_);
lean_ctor_set(v___x_713_, 1, v_mctx_711_);
v___x_714_ = l_Lean_Expr_hasFVar(v_e_679_);
if (v___x_714_ == 0)
{
uint8_t v___x_715_; 
v___x_715_ = l_Lean_Expr_hasMVar(v_e_679_);
if (v___x_715_ == 0)
{
lean_dec_ref_known(v___x_713_, 2);
lean_dec_ref(v___f_684_);
lean_dec_ref(v_e_679_);
v_fst_687_ = v___x_715_;
v_mctx_688_ = v_mctx_711_;
goto v___jp_686_;
}
else
{
lean_object* v___x_716_; 
lean_dec_ref(v_mctx_711_);
v___x_716_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_684_, v___f_683_, v_e_679_, v___x_713_);
v___y_706_ = v___x_716_;
goto v___jp_705_;
}
}
else
{
lean_object* v___x_717_; 
lean_dec_ref(v_mctx_711_);
v___x_717_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_684_, v___f_683_, v_e_679_, v___x_713_);
v___y_706_ = v___x_717_;
goto v___jp_705_;
}
v___jp_686_:
{
lean_object* v___x_689_; lean_object* v_cache_690_; lean_object* v_zetaDeltaFVarIds_691_; lean_object* v_postponed_692_; lean_object* v_diag_693_; lean_object* v___x_695_; uint8_t v_isShared_696_; uint8_t v_isSharedCheck_703_; 
v___x_689_ = lean_st_ref_take(v___y_681_);
v_cache_690_ = lean_ctor_get(v___x_689_, 1);
v_zetaDeltaFVarIds_691_ = lean_ctor_get(v___x_689_, 2);
v_postponed_692_ = lean_ctor_get(v___x_689_, 3);
v_diag_693_ = lean_ctor_get(v___x_689_, 4);
v_isSharedCheck_703_ = !lean_is_exclusive(v___x_689_);
if (v_isSharedCheck_703_ == 0)
{
lean_object* v_unused_704_; 
v_unused_704_ = lean_ctor_get(v___x_689_, 0);
lean_dec(v_unused_704_);
v___x_695_ = v___x_689_;
v_isShared_696_ = v_isSharedCheck_703_;
goto v_resetjp_694_;
}
else
{
lean_inc(v_diag_693_);
lean_inc(v_postponed_692_);
lean_inc(v_zetaDeltaFVarIds_691_);
lean_inc(v_cache_690_);
lean_dec(v___x_689_);
v___x_695_ = lean_box(0);
v_isShared_696_ = v_isSharedCheck_703_;
goto v_resetjp_694_;
}
v_resetjp_694_:
{
lean_object* v___x_698_; 
if (v_isShared_696_ == 0)
{
lean_ctor_set(v___x_695_, 0, v_mctx_688_);
v___x_698_ = v___x_695_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_702_; 
v_reuseFailAlloc_702_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_702_, 0, v_mctx_688_);
lean_ctor_set(v_reuseFailAlloc_702_, 1, v_cache_690_);
lean_ctor_set(v_reuseFailAlloc_702_, 2, v_zetaDeltaFVarIds_691_);
lean_ctor_set(v_reuseFailAlloc_702_, 3, v_postponed_692_);
lean_ctor_set(v_reuseFailAlloc_702_, 4, v_diag_693_);
v___x_698_ = v_reuseFailAlloc_702_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
lean_object* v___x_699_; uint8_t v_tag_700_; lean_object* v___x_701_; 
v___x_699_ = lean_st_ref_put(v___y_681_, v___x_698_);
v_tag_700_ = 0;
v___x_701_ = lean_box(v_fst_687_);
struct lean_results_1 _res = {v___x_701_, v_tag_700_};
return _res;
}
}
}
v___jp_705_:
{
lean_object* v_snd_707_; lean_object* v_fst_708_; lean_object* v_mctx_709_; uint8_t v___x_710_; 
v_snd_707_ = lean_ctor_get(v___y_706_, 1);
lean_inc(v_snd_707_);
v_fst_708_ = lean_ctor_get(v___y_706_, 0);
lean_inc(v_fst_708_);
lean_dec_ref(v___y_706_);
v_mctx_709_ = lean_ctor_get(v_snd_707_, 1);
lean_inc_ref(v_mctx_709_);
lean_dec(v_snd_707_);
v___x_710_ = lean_unbox(v_fst_708_);
lean_dec(v_fst_708_);
v_fst_687_ = v___x_710_;
v_mctx_688_ = v_mctx_709_;
goto v___jp_686_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___boxed(lean_object* v_e_718_, lean_object* v_fvarId_719_, lean_object* v___y_720_, lean_object* v___y_721_){
_start:
{
lean_object* v_res_722_; 
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg(v_e_718_, v_fvarId_719_, v___y_720_);
v_res_722_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_722_, 0, _res.v0);
}
lean_dec(v___y_720_);
return v_res_722_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0(lean_object* v_e_723_, lean_object* v_fvarId_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
return l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg(v_e_723_, v_fvarId_724_, v___y_726_);
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___boxed(lean_object* v_e_732_, lean_object* v_fvarId_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_){
_start:
{
lean_object* v_res_739_; 
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0(v_e_732_, v_fvarId_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_);
v_res_739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_739_, 0, _res.v0);
}
lean_dec(v___y_737_);
lean_dec_ref(v___y_736_);
lean_dec(v___y_735_);
lean_dec_ref(v___y_734_);
return v_res_739_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0(lean_object* v_k_740_, lean_object* v_b_741_, lean_object* v_c_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_){
_start:
{
lean_object* v___x_748_; 
lean_inc(v___y_746_);
lean_inc_ref(v___y_745_);
lean_inc(v___y_744_);
lean_inc_ref(v___y_743_);
v___x_748_ = lean_apply_7(v_k_740_, v_b_741_, v_c_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_748_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_748_);
lean_dec_ref(v___x_748_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0___boxed(lean_object* v_k_749_, lean_object* v_b_750_, lean_object* v_c_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_){
_start:
{
lean_object* v_res_757_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0(v_k_749_, v_b_750_, v_c_751_, v___y_752_, v___y_753_, v___y_754_, v___y_755_);
v_res_757_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_757_, 0, _res.v0);
}
lean_dec(v___y_755_);
lean_dec_ref(v___y_754_);
lean_dec(v___y_753_);
lean_dec_ref(v___y_752_);
return v_res_757_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(lean_object* v_e_758_, lean_object* v_k_759_, uint8_t v_cleanupAnnotations_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_){
_start:
{
lean_object* v___f_766_; uint8_t v___x_767_; uint8_t v___x_768_; lean_object* v___x_769_; lean_object* v___y_770_; uint8_t v___y_771_; 
v___f_766_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_766_, 0, v_k_759_);
v___x_767_ = 1;
v___x_768_ = 0;
v___x_769_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_758_, v___x_767_, v___x_768_, v___x_767_, v___x_768_, v___x_769_, v___f_766_, v_cleanupAnnotations_760_, v___y_761_, v___y_762_, v___y_763_, v___y_764_);
v___y_770_ = _res.v0;
v___y_771_ = _res.v1;
}
if (v___y_771_ == 0)
{
uint8_t v_tag_772_; 
v_tag_772_ = 0;
struct lean_results_1 _res = {v___y_770_, v_tag_772_};
return _res;
}
else
{
uint8_t v_tag_773_; 
v_tag_773_ = 1;
struct lean_results_1 _res = {v___y_770_, v_tag_773_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___boxed(lean_object* v_e_774_, lean_object* v_k_775_, lean_object* v_cleanupAnnotations_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_782_; lean_object* v_res_783_; 
v_cleanupAnnotations_boxed_782_ = lean_unbox(v_cleanupAnnotations_776_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(v_e_774_, v_k_775_, v_cleanupAnnotations_boxed_782_, v___y_777_, v___y_778_, v___y_779_, v___y_780_);
v_res_783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_783_, 0, _res.v0);
}
lean_dec(v___y_780_);
lean_dec_ref(v___y_779_);
lean_dec(v___y_778_);
lean_dec_ref(v___y_777_);
return v_res_783_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3(lean_object* v_00_u03b1_784_, lean_object* v_e_785_, lean_object* v_k_786_, uint8_t v_cleanupAnnotations_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(v_e_785_, v_k_786_, v_cleanupAnnotations_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___boxed(lean_object* v_00_u03b1_795_, lean_object* v_e_796_, lean_object* v_k_797_, lean_object* v_cleanupAnnotations_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_804_; lean_object* v_res_805_; 
v_cleanupAnnotations_boxed_804_ = lean_unbox(v_cleanupAnnotations_798_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3(v_00_u03b1_795_, v_e_796_, v_k_797_, v_cleanupAnnotations_boxed_804_, v___y_799_, v___y_800_, v___y_801_, v___y_802_);
v_res_805_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_805_, 0, _res.v0);
}
lean_dec(v___y_802_);
lean_dec_ref(v___y_801_);
lean_dec(v___y_800_);
lean_dec_ref(v___y_799_);
return v_res_805_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg(lean_object* v_upperBound_806_, lean_object* v_xs_807_, lean_object* v_next_808_, lean_object* v_a_809_, lean_object* v_b_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_){
_start:
{
lean_object* v_a_817_; uint8_t v___x_822_; 
v___x_822_ = lean_nat_dec_lt(v_a_809_, v_upperBound_806_);
if (v___x_822_ == 0)
{
uint8_t v_tag_823_; 
lean_dec(v_a_809_);
v_tag_823_ = 0;
struct lean_results_1 _res = {v_b_810_, v_tag_823_};
return _res;
}
else
{
lean_object* v___x_824_; lean_object* v___x_825_; 
v___x_824_ = lean_array_fget_borrowed(v_xs_807_, v_a_809_);
lean_inc(v___x_824_);
v___x_825_ = lean_infer_type(v___x_824_, v___y_811_, v___y_812_, v___y_813_, v___y_814_);
if (lean_ptr_tag(v___x_825_) == 0)
{
lean_object* v_a_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___y_829_; uint8_t v___y_830_; 
v_a_826_ = lean_ctor_get(v___x_825_, 0);
lean_inc(v_a_826_);
lean_dec_ref_known(v___x_825_, 1);
v___x_827_ = lean_array_fget_borrowed(v_xs_807_, v_next_808_);
v___x_828_ = l_Lean_Expr_fvarId_x21(v___x_827_);
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg(v_a_826_, v___x_828_, v___y_812_);
v___y_829_ = _res.v0;
v___y_830_ = _res.v1;
}
if (v___y_830_ == 0)
{
uint8_t v___x_831_; 
v___x_831_ = lean_unbox(v___y_829_);
lean_dec(v___y_829_);
if (v___x_831_ == 0)
{
v_a_817_ = v_b_810_;
goto v___jp_816_;
}
else
{
lean_object* v___x_832_; 
lean_inc(v_a_809_);
v___x_832_ = lean_array_push(v_b_810_, v_a_809_);
v_a_817_ = v___x_832_;
goto v___jp_816_;
}
}
else
{
uint8_t v_tag_833_; 
lean_dec_ref(v_b_810_);
lean_dec(v_a_809_);
v_tag_833_ = 1;
struct lean_results_1 _res = {v___y_829_, v_tag_833_};
return _res;
}
}
else
{
lean_object* v_a_834_; uint8_t v_tag_835_; 
lean_dec_ref(v_b_810_);
lean_dec(v_a_809_);
v_a_834_ = lean_ctor_get(v___x_825_, 0);
lean_inc(v_a_834_);
lean_dec_ref_known(v___x_825_, 1);
v_tag_835_ = 1;
struct lean_results_1 _res = {v_a_834_, v_tag_835_};
return _res;
}
}
v___jp_816_:
{
lean_object* v___x_818_; lean_object* v___x_819_; 
v___x_818_ = lean_unsigned_to_nat(1u);
v___x_819_ = lean_nat_add(v_a_809_, v___x_818_);
lean_dec(v_a_809_);
v_a_809_ = v___x_819_;
v_b_810_ = v_a_817_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg___boxed(lean_object* v_upperBound_836_, lean_object* v_xs_837_, lean_object* v_next_838_, lean_object* v_a_839_, lean_object* v_b_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_){
_start:
{
lean_object* v_res_846_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg(v_upperBound_836_, v_xs_837_, v_next_838_, v_a_839_, v_b_840_, v___y_841_, v___y_842_, v___y_843_, v___y_844_);
v_res_846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_846_, 0, _res.v0);
}
lean_dec(v___y_844_);
lean_dec_ref(v___y_843_);
lean_dec(v___y_842_);
lean_dec_ref(v___y_841_);
lean_dec(v_next_838_);
lean_dec_ref(v_xs_837_);
lean_dec(v_upperBound_836_);
return v_res_846_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg(lean_object* v_upperBound_849_, lean_object* v___x_850_, lean_object* v_xs_851_, lean_object* v_a_852_, lean_object* v_b_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_){
_start:
{
uint8_t v___x_859_; 
v___x_859_ = lean_nat_dec_lt(v_a_852_, v_upperBound_849_);
if (v___x_859_ == 0)
{
uint8_t v_tag_860_; 
lean_dec(v_a_852_);
v_tag_860_ = 0;
struct lean_results_1 _res = {v_b_853_, v_tag_860_};
return _res;
}
else
{
lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___y_864_; uint8_t v___y_865_; 
v___x_861_ = lean_unsigned_to_nat(1u);
v___x_862_ = lean_nat_add(v_a_852_, v___x_861_);
v___x_863_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg___closed__0));
lean_inc(v___x_862_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg(v___x_850_, v_xs_851_, v_a_852_, v___x_862_, v___x_863_, v___y_854_, v___y_855_, v___y_856_, v___y_857_);
v___y_864_ = _res.v0;
v___y_865_ = _res.v1;
}
lean_dec(v_a_852_);
if (v___y_865_ == 0)
{
lean_object* v___x_866_; 
v___x_866_ = lean_array_push(v_b_853_, v___y_864_);
v_a_852_ = v___x_862_;
v_b_853_ = v___x_866_;
goto _start;
}
else
{
uint8_t v_tag_869_; 
lean_dec(v___x_862_);
lean_dec_ref(v_b_853_);
v_tag_869_ = 1;
struct lean_results_1 _res = {v___y_864_, v_tag_869_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg___boxed(lean_object* v_upperBound_870_, lean_object* v___x_871_, lean_object* v_xs_872_, lean_object* v_a_873_, lean_object* v_b_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_){
_start:
{
lean_object* v_res_880_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg(v_upperBound_870_, v___x_871_, v_xs_872_, v_a_873_, v_b_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
v_res_880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_880_, 0, _res.v0);
}
lean_dec(v___y_878_);
lean_dec_ref(v___y_877_);
lean_dec(v___y_876_);
lean_dec_ref(v___y_875_);
lean_dec_ref(v_xs_872_);
lean_dec(v___x_871_);
lean_dec(v_upperBound_870_);
return v_res_880_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getParamRevDeps___lam__0(lean_object* v_xs_883_, lean_object* v_x_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_){
_start:
{
lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v_revDeps_892_; 
v___x_890_ = lean_array_get_size(v_xs_883_);
v___x_891_ = lean_unsigned_to_nat(0u);
v_revDeps_892_ = ((lean_object*)(l_Lean_Elab_getParamRevDeps___lam__0___closed__0));
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg(v___x_890_, v___x_890_, v_xs_883_, v___x_891_, v_revDeps_892_, v___y_885_, v___y_886_, v___y_887_, v___y_888_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getParamRevDeps___lam__0___boxed(lean_object* v_xs_895_, lean_object* v_x_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_){
_start:
{
lean_object* v_res_902_; 
{
struct lean_results_1 _res = l_Lean_Elab_getParamRevDeps___lam__0(v_xs_895_, v_x_896_, v___y_897_, v___y_898_, v___y_899_, v___y_900_);
v_res_902_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_902_, 0, _res.v0);
}
lean_dec(v___y_900_);
lean_dec_ref(v___y_899_);
lean_dec(v___y_898_);
lean_dec_ref(v___y_897_);
lean_dec_ref(v_x_896_);
lean_dec_ref(v_xs_895_);
return v_res_902_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getParamRevDeps(lean_object* v_value_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_){
_start:
{
lean_object* v___f_910_; uint8_t v___x_911_; 
v___f_910_ = ((lean_object*)(l_Lean_Elab_getParamRevDeps___closed__0));
v___x_911_ = 1;
return l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(v_value_904_, v___f_910_, v___x_911_, v_a_905_, v_a_906_, v_a_907_, v_a_908_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getParamRevDeps___boxed(lean_object* v_value_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_){
_start:
{
lean_object* v_res_920_; 
{
struct lean_results_1 _res = l_Lean_Elab_getParamRevDeps(v_value_914_, v_a_915_, v_a_916_, v_a_917_, v_a_918_);
v_res_920_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_920_, 0, _res.v0);
}
lean_dec(v_a_918_);
lean_dec_ref(v_a_917_);
lean_dec(v_a_916_);
lean_dec_ref(v_a_915_);
return v_res_920_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1(lean_object* v_upperBound_921_, lean_object* v_xs_922_, lean_object* v_next_923_, lean_object* v_inst_924_, lean_object* v_R_925_, lean_object* v_a_926_, lean_object* v_b_927_, lean_object* v_c_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg(v_upperBound_921_, v_xs_922_, v_next_923_, v_a_926_, v_b_927_, v___y_929_, v___y_930_, v___y_931_, v___y_932_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___boxed(lean_object* v_upperBound_936_, lean_object* v_xs_937_, lean_object* v_next_938_, lean_object* v_inst_939_, lean_object* v_R_940_, lean_object* v_a_941_, lean_object* v_b_942_, lean_object* v_c_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_){
_start:
{
lean_object* v_res_949_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1(v_upperBound_936_, v_xs_937_, v_next_938_, v_inst_939_, v_R_940_, v_a_941_, v_b_942_, v_c_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_);
v_res_949_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_949_, 0, _res.v0);
}
lean_dec(v___y_947_);
lean_dec_ref(v___y_946_);
lean_dec(v___y_945_);
lean_dec_ref(v___y_944_);
lean_dec(v_next_938_);
lean_dec_ref(v_xs_937_);
lean_dec(v_upperBound_936_);
return v_res_949_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2(lean_object* v_upperBound_950_, lean_object* v___x_951_, lean_object* v_xs_952_, lean_object* v_inst_953_, lean_object* v_R_954_, lean_object* v_a_955_, lean_object* v_b_956_, lean_object* v_c_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg(v_upperBound_950_, v___x_951_, v_xs_952_, v_a_955_, v_b_956_, v___y_958_, v___y_959_, v___y_960_, v___y_961_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___boxed(lean_object* v_upperBound_965_, lean_object* v___x_966_, lean_object* v_xs_967_, lean_object* v_inst_968_, lean_object* v_R_969_, lean_object* v_a_970_, lean_object* v_b_971_, lean_object* v_c_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_){
_start:
{
lean_object* v_res_978_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2(v_upperBound_965_, v___x_966_, v_xs_967_, v_inst_968_, v_R_969_, v_a_970_, v_b_971_, v_c_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
v_res_978_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_978_, 0, _res.v0);
}
lean_dec(v___y_976_);
lean_dec_ref(v___y_975_);
lean_dec(v___y_974_);
lean_dec_ref(v___y_973_);
lean_dec_ref(v_xs_967_);
lean_dec(v___x_966_);
lean_dec(v_upperBound_965_);
return v_res_978_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6(lean_object* v_msg_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_){
_start:
{
lean_object* v___f_986_; lean_object* v___x_24397__overap_987_; lean_object* v___x_988_; 
v___f_986_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_24397__overap_987_ = lean_panic_fn_borrowed(v___f_986_, v_msg_980_);
lean_inc(v___y_984_);
lean_inc_ref(v___y_983_);
lean_inc(v___y_982_);
lean_inc_ref(v___y_981_);
v___x_988_ = lean_apply_5(v___x_24397__overap_987_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_988_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_988_);
lean_dec_ref(v___x_988_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___boxed(lean_object* v_msg_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_){
_start:
{
lean_object* v_res_995_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6(v_msg_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
v_res_995_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_995_, 0, _res.v0);
}
lean_dec(v___y_993_);
lean_dec_ref(v___y_992_);
lean_dec(v___y_991_);
lean_dec_ref(v___y_990_);
return v_res_995_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__0(lean_object* v_e_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_){
_start:
{
lean_object* v___x_1002_; uint8_t v_tag_1003_; 
v___x_1002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1002_, 0, v_e_996_);
v_tag_1003_ = 0;
struct lean_results_1 _res = {v___x_1002_, v_tag_1003_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__0___boxed(lean_object* v_e_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_){
_start:
{
lean_object* v_res_1010_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__0(v_e_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_);
v_res_1010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1010_, 0, _res.v0);
}
lean_dec(v___y_1008_);
lean_dec_ref(v___y_1007_);
lean_dec(v___y_1006_);
lean_dec_ref(v___y_1005_);
return v_res_1010_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0(lean_object* v_00_u03b1_1011_, lean_object* v_x_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_){
_start:
{
lean_object* v___x_1018_; uint8_t v_tag_1019_; 
v___x_1018_ = lean_apply_1(v_x_1012_, lean_box(0));
v_tag_1019_ = 0;
struct lean_results_1 _res = {v___x_1018_, v_tag_1019_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0___boxed(lean_object* v_00_u03b1_1020_, lean_object* v_x_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_){
_start:
{
lean_object* v_res_1027_; 
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0(v_00_u03b1_1020_, v_x_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
v_res_1027_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1027_, 0, _res.v0);
}
lean_dec(v___y_1025_);
lean_dec_ref(v___y_1024_);
lean_dec(v___y_1023_);
lean_dec_ref(v___y_1022_);
return v_res_1027_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg(lean_object* v_a_1028_, lean_object* v_x_1029_){
_start:
{
if (!lean_is_scalar(v_x_1029_))
{
lean_object* v_key_1031_; lean_object* v_value_1032_; lean_object* v_tail_1033_; uint8_t v___x_1034_; 
v_key_1031_ = lean_ctor_get(v_x_1029_, 0);
v_value_1032_ = lean_ctor_get(v_x_1029_, 1);
v_tail_1033_ = lean_ctor_get(v_x_1029_, 2);
v___x_1034_ = l_Lean_ExprStructEq_beq(v_key_1031_, v_a_1028_);
if (v___x_1034_ == 0)
{
v_x_1029_ = v_tail_1033_;
goto _start;
}
else
{
lean_object* v___x_1036_; 
lean_inc(v_value_1032_);
v___x_1036_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1036_, 0, v_value_1032_);
return v___x_1036_;
}
}
else
{
lean_object* v___x_1030_; 
v___x_1030_ = lean_box(0);
return v___x_1030_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg___boxed(lean_object* v_a_1037_, lean_object* v_x_1038_){
_start:
{
lean_object* v_res_1039_; 
v_res_1039_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg(v_a_1037_, v_x_1038_);
lean_dec(v_x_1038_);
lean_dec_ref(v_a_1037_);
return v_res_1039_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg(lean_object* v_m_1040_, lean_object* v_a_1041_){
_start:
{
lean_object* v_buckets_1042_; lean_object* v___x_1043_; uint64_t v___x_1044_; uint64_t v___x_1045_; uint64_t v___x_1046_; uint64_t v_fold_1047_; uint64_t v___x_1048_; uint64_t v___x_1049_; uint64_t v___x_1050_; size_t v___x_1051_; size_t v___x_1052_; size_t v___x_1053_; size_t v___x_1054_; size_t v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; 
v_buckets_1042_ = lean_ctor_get(v_m_1040_, 1);
v___x_1043_ = lean_array_get_size(v_buckets_1042_);
v___x_1044_ = l_Lean_ExprStructEq_hash(v_a_1041_);
v___x_1045_ = 32ULL;
v___x_1046_ = lean_uint64_shift_right(v___x_1044_, v___x_1045_);
v_fold_1047_ = lean_uint64_xor(v___x_1044_, v___x_1046_);
v___x_1048_ = 16ULL;
v___x_1049_ = lean_uint64_shift_right(v_fold_1047_, v___x_1048_);
v___x_1050_ = lean_uint64_xor(v_fold_1047_, v___x_1049_);
v___x_1051_ = lean_uint64_to_usize(v___x_1050_);
v___x_1052_ = lean_usize_of_nat(v___x_1043_);
v___x_1053_ = ((size_t)1ULL);
v___x_1054_ = lean_usize_sub(v___x_1052_, v___x_1053_);
v___x_1055_ = lean_usize_land(v___x_1051_, v___x_1054_);
v___x_1056_ = lean_array_uget_borrowed(v_buckets_1042_, v___x_1055_);
v___x_1057_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg(v_a_1041_, v___x_1056_);
return v___x_1057_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg___boxed(lean_object* v_m_1058_, lean_object* v_a_1059_){
_start:
{
lean_object* v_res_1060_; 
v_res_1060_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg(v_m_1058_, v_a_1059_);
lean_dec_ref(v_a_1059_);
lean_dec_ref(v_m_1058_);
return v_res_1060_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__3(void){
_start:
{
lean_object* v___x_1066_; lean_object* v___x_1067_; 
v___x_1066_ = l_Lean_maxRecDepthErrorMessage;
v___x_1067_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1067_, 0, v___x_1066_);
return v___x_1067_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__4(void){
_start:
{
lean_object* v___x_1068_; lean_object* v___x_1069_; 
v___x_1068_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__3);
v___x_1069_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1069_, 0, v___x_1068_);
return v___x_1069_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__5(void){
_start:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1070_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__4);
v___x_1071_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__2));
v___x_1072_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1072_, 0, v___x_1071_);
lean_ctor_set(v___x_1072_, 1, v___x_1070_);
return v___x_1072_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg(lean_object* v_ref_1073_){
_start:
{
lean_object* v___x_1075_; lean_object* v___x_1076_; uint8_t v_tag_1077_; 
v___x_1075_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__5);
v___x_1076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1076_, 0, v_ref_1073_);
lean_ctor_set(v___x_1076_, 1, v___x_1075_);
v_tag_1077_ = 1;
struct lean_results_1 _res = {v___x_1076_, v_tag_1077_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___boxed(lean_object* v_ref_1078_, lean_object* v___y_1079_){
_start:
{
lean_object* v_res_1080_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg(v_ref_1078_);
v_res_1080_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1080_, 0, _res.v0);
}
return v_res_1080_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg(lean_object* v_x_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_){
_start:
{
lean_object* v___y_1089_; lean_object* v_toCold_1092_; lean_object* v_currRecDepth_1093_; lean_object* v_ref_1094_; uint16_t v_optionFlags_1095_; uint8_t v_suppressElabErrors_1096_; uint8_t v_checkDeprecated_1097_; uint8_t v_isRecordingDeps_1098_; lean_object* v_maxRecDepth_1104_; lean_object* v___x_1105_; uint8_t v___x_1106_; 
v_toCold_1092_ = lean_ctor_get(v___y_1085_, 0);
v_currRecDepth_1093_ = lean_ctor_get(v___y_1085_, 1);
v_ref_1094_ = lean_ctor_get(v___y_1085_, 2);
v_optionFlags_1095_ = lean_ctor_get_uint16(v___y_1085_, sizeof(void*)*3);
v_suppressElabErrors_1096_ = lean_ctor_get_uint8(v___y_1085_, sizeof(void*)*3 + 2);
v_checkDeprecated_1097_ = lean_ctor_get_uint8(v___y_1085_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1098_ = lean_ctor_get_uint8(v___y_1085_, sizeof(void*)*3 + 4);
v_maxRecDepth_1104_ = lean_ctor_get(v_toCold_1092_, 3);
v___x_1105_ = lean_unsigned_to_nat(0u);
v___x_1106_ = lean_nat_dec_eq(v_maxRecDepth_1104_, v___x_1105_);
if (v___x_1106_ == 0)
{
uint8_t v___x_1107_; 
v___x_1107_ = lean_nat_dec_eq(v_currRecDepth_1093_, v_maxRecDepth_1104_);
if (v___x_1107_ == 0)
{
goto v___jp_1099_;
}
else
{
lean_object* v___x_1108_; 
lean_dec_ref(v_x_1081_);
lean_inc(v_ref_1094_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg(v_ref_1094_);
v___x_1108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1108_, 0, _res.v0);
}
v___y_1089_ = v___x_1108_;
goto v___jp_1088_;
}
}
else
{
goto v___jp_1099_;
}
v___jp_1088_:
{
if (lean_ptr_tag(v___y_1089_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1089_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1089_);
lean_dec_ref(v___y_1089_);
return _res;
}
else
{
lean_object* v_a_1090_; uint8_t v_tag_1091_; 
v_a_1090_ = lean_ctor_get(v___y_1089_, 0);
lean_inc(v_a_1090_);
lean_dec_ref_known(v___y_1089_, 1);
v_tag_1091_ = 1;
struct lean_results_1 _res = {v_a_1090_, v_tag_1091_};
return _res;
}
}
v___jp_1099_:
{
lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; 
v___x_1100_ = lean_unsigned_to_nat(1u);
v___x_1101_ = lean_nat_add(v_currRecDepth_1093_, v___x_1100_);
lean_inc(v_ref_1094_);
lean_inc_ref(v_toCold_1092_);
v___x_1102_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1102_, 0, v_toCold_1092_);
lean_ctor_set(v___x_1102_, 1, v___x_1101_);
lean_ctor_set(v___x_1102_, 2, v_ref_1094_);
lean_ctor_set_uint16(v___x_1102_, sizeof(void*)*3, v_optionFlags_1095_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*3 + 2, v_suppressElabErrors_1096_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*3 + 3, v_checkDeprecated_1097_);
lean_ctor_set_uint8(v___x_1102_, sizeof(void*)*3 + 4, v_isRecordingDeps_1098_);
lean_inc(v___y_1086_);
lean_inc(v___y_1084_);
lean_inc_ref(v___y_1083_);
lean_inc(v___y_1082_);
v___x_1103_ = lean_apply_6(v_x_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___x_1102_, v___y_1086_, lean_box(0));
v___y_1089_ = v___x_1103_;
goto v___jp_1088_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg___boxed(lean_object* v_x_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_){
_start:
{
lean_object* v_res_1116_; 
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg(v_x_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_);
v_res_1116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1116_, 0, _res.v0);
}
lean_dec(v___y_1114_);
lean_dec_ref(v___y_1113_);
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec(v___y_1110_);
return v_res_1116_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0(lean_object* v_00_u03b1_1117_, lean_object* v_x_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_){
_start:
{
lean_object* v___x_1124_; uint8_t v_tag_1125_; 
v___x_1124_ = lean_apply_1(v_x_1118_, lean_box(0));
v_tag_1125_ = 0;
struct lean_results_1 _res = {v___x_1124_, v_tag_1125_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0___boxed(lean_object* v_00_u03b1_1126_, lean_object* v_x_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_){
_start:
{
lean_object* v_res_1133_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0(v_00_u03b1_1126_, v_x_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_);
v_res_1133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1133_, 0, _res.v0);
}
lean_dec(v___y_1131_);
lean_dec_ref(v___y_1130_);
lean_dec(v___y_1129_);
lean_dec_ref(v___y_1128_);
return v_res_1133_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25_spec__26___redArg(lean_object* v_x_1134_, lean_object* v_x_1135_){
_start:
{
if (!lean_is_scalar(v_x_1135_))
{
lean_object* v_key_1136_; lean_object* v_value_1137_; lean_object* v_tail_1138_; lean_object* v___x_1140_; uint8_t v_isShared_1141_; uint8_t v_isSharedCheck_1161_; 
v_key_1136_ = lean_ctor_get(v_x_1135_, 0);
v_value_1137_ = lean_ctor_get(v_x_1135_, 1);
v_tail_1138_ = lean_ctor_get(v_x_1135_, 2);
v_isSharedCheck_1161_ = !lean_is_exclusive(v_x_1135_);
if (v_isSharedCheck_1161_ == 0)
{
v___x_1140_ = v_x_1135_;
v_isShared_1141_ = v_isSharedCheck_1161_;
goto v_resetjp_1139_;
}
else
{
lean_inc(v_tail_1138_);
lean_inc(v_value_1137_);
lean_inc(v_key_1136_);
lean_dec(v_x_1135_);
v___x_1140_ = lean_box(0);
v_isShared_1141_ = v_isSharedCheck_1161_;
goto v_resetjp_1139_;
}
v_resetjp_1139_:
{
lean_object* v___x_1142_; uint64_t v___x_1143_; uint64_t v___x_1144_; uint64_t v___x_1145_; uint64_t v_fold_1146_; uint64_t v___x_1147_; uint64_t v___x_1148_; uint64_t v___x_1149_; size_t v___x_1150_; size_t v___x_1151_; size_t v___x_1152_; size_t v___x_1153_; size_t v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1157_; 
v___x_1142_ = lean_array_get_size(v_x_1134_);
v___x_1143_ = l_Lean_ExprStructEq_hash(v_key_1136_);
v___x_1144_ = 32ULL;
v___x_1145_ = lean_uint64_shift_right(v___x_1143_, v___x_1144_);
v_fold_1146_ = lean_uint64_xor(v___x_1143_, v___x_1145_);
v___x_1147_ = 16ULL;
v___x_1148_ = lean_uint64_shift_right(v_fold_1146_, v___x_1147_);
v___x_1149_ = lean_uint64_xor(v_fold_1146_, v___x_1148_);
v___x_1150_ = lean_uint64_to_usize(v___x_1149_);
v___x_1151_ = lean_usize_of_nat(v___x_1142_);
v___x_1152_ = ((size_t)1ULL);
v___x_1153_ = lean_usize_sub(v___x_1151_, v___x_1152_);
v___x_1154_ = lean_usize_land(v___x_1150_, v___x_1153_);
v___x_1155_ = lean_array_uget_borrowed(v_x_1134_, v___x_1154_);
lean_inc(v___x_1155_);
if (v_isShared_1141_ == 0)
{
lean_ctor_set(v___x_1140_, 2, v___x_1155_);
v___x_1157_ = v___x_1140_;
goto v_reusejp_1156_;
}
else
{
lean_object* v_reuseFailAlloc_1160_; 
v_reuseFailAlloc_1160_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1160_, 0, v_key_1136_);
lean_ctor_set(v_reuseFailAlloc_1160_, 1, v_value_1137_);
lean_ctor_set(v_reuseFailAlloc_1160_, 2, v___x_1155_);
v___x_1157_ = v_reuseFailAlloc_1160_;
goto v_reusejp_1156_;
}
v_reusejp_1156_:
{
lean_object* v___x_1158_; 
v___x_1158_ = lean_array_uset(v_x_1134_, v___x_1154_, v___x_1157_);
v_x_1134_ = v___x_1158_;
v_x_1135_ = v_tail_1138_;
goto _start;
}
}
}
else
{
return v_x_1134_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25___redArg(lean_object* v_i_1162_, lean_object* v_source_1163_, lean_object* v_target_1164_){
_start:
{
lean_object* v___x_1165_; uint8_t v___x_1166_; 
v___x_1165_ = lean_array_get_size(v_source_1163_);
v___x_1166_ = lean_nat_dec_lt(v_i_1162_, v___x_1165_);
if (v___x_1166_ == 0)
{
lean_dec_ref(v_source_1163_);
lean_dec(v_i_1162_);
return v_target_1164_;
}
else
{
lean_object* v_xs_1167_; lean_object* v_es_1168_; lean_object* v___x_1169_; lean_object* v_source_1170_; lean_object* v_target_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; 
v_xs_1167_ = lean_ensure_exclusive_array(v_source_1163_);
v_es_1168_ = lean_array_fget_borrowed(v_xs_1167_, v_i_1162_);
v___x_1169_ = lean_box(0);
v_source_1170_ = lean_array_fset_exclusive_no_dec(v_xs_1167_, v_i_1162_, v___x_1169_);
v_target_1171_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25_spec__26___redArg(v_target_1164_, v_es_1168_);
v___x_1172_ = lean_unsigned_to_nat(1u);
v___x_1173_ = lean_nat_add(v_i_1162_, v___x_1172_);
lean_dec(v_i_1162_);
v_i_1162_ = v___x_1173_;
v_source_1163_ = v_source_1170_;
v_target_1164_ = v_target_1171_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24___redArg(lean_object* v_data_1175_){
_start:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v_nbuckets_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1176_ = lean_array_get_size(v_data_1175_);
v___x_1177_ = lean_unsigned_to_nat(2u);
v_nbuckets_1178_ = lean_nat_mul(v___x_1176_, v___x_1177_);
v___x_1179_ = lean_unsigned_to_nat(0u);
v___x_1180_ = lean_box(0);
v___x_1181_ = lean_mk_array(v_nbuckets_1178_, v___x_1180_);
v___x_1182_ = lean_array_propagate_mark(v_data_1175_, v___x_1181_);
v___x_1183_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25___redArg(v___x_1179_, v_data_1175_, v___x_1182_);
return v___x_1183_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg(lean_object* v_a_1184_, lean_object* v_x_1185_){
_start:
{
if (!lean_is_scalar(v_x_1185_))
{
lean_object* v_key_1187_; lean_object* v_tail_1188_; uint8_t v___x_1189_; 
v_key_1187_ = lean_ctor_get(v_x_1185_, 0);
v_tail_1188_ = lean_ctor_get(v_x_1185_, 2);
v___x_1189_ = l_Lean_ExprStructEq_beq(v_key_1187_, v_a_1184_);
if (v___x_1189_ == 0)
{
v_x_1185_ = v_tail_1188_;
goto _start;
}
else
{
return v___x_1189_;
}
}
else
{
uint8_t v___x_1186_; 
v___x_1186_ = 0;
return v___x_1186_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg___boxed(lean_object* v_a_1191_, lean_object* v_x_1192_){
_start:
{
uint8_t v_res_1193_; lean_object* v_r_1194_; 
v_res_1193_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg(v_a_1191_, v_x_1192_);
lean_dec(v_x_1192_);
lean_dec_ref(v_a_1191_);
v_r_1194_ = lean_box(v_res_1193_);
return v_r_1194_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25___redArg(lean_object* v_a_1195_, lean_object* v_b_1196_, lean_object* v_x_1197_){
_start:
{
if (!lean_is_scalar(v_x_1197_))
{
lean_object* v_key_1198_; lean_object* v_value_1199_; lean_object* v_tail_1200_; lean_object* v___x_1202_; uint8_t v_isShared_1203_; uint8_t v_isSharedCheck_1212_; 
v_key_1198_ = lean_ctor_get(v_x_1197_, 0);
v_value_1199_ = lean_ctor_get(v_x_1197_, 1);
v_tail_1200_ = lean_ctor_get(v_x_1197_, 2);
v_isSharedCheck_1212_ = !lean_is_exclusive(v_x_1197_);
if (v_isSharedCheck_1212_ == 0)
{
v___x_1202_ = v_x_1197_;
v_isShared_1203_ = v_isSharedCheck_1212_;
goto v_resetjp_1201_;
}
else
{
lean_inc(v_tail_1200_);
lean_inc(v_value_1199_);
lean_inc(v_key_1198_);
lean_dec(v_x_1197_);
v___x_1202_ = lean_box(0);
v_isShared_1203_ = v_isSharedCheck_1212_;
goto v_resetjp_1201_;
}
v_resetjp_1201_:
{
uint8_t v___x_1204_; 
v___x_1204_ = l_Lean_ExprStructEq_beq(v_key_1198_, v_a_1195_);
if (v___x_1204_ == 0)
{
lean_object* v___x_1205_; lean_object* v___x_1207_; 
v___x_1205_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25___redArg(v_a_1195_, v_b_1196_, v_tail_1200_);
if (v_isShared_1203_ == 0)
{
lean_ctor_set(v___x_1202_, 2, v___x_1205_);
v___x_1207_ = v___x_1202_;
goto v_reusejp_1206_;
}
else
{
lean_object* v_reuseFailAlloc_1208_; 
v_reuseFailAlloc_1208_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1208_, 0, v_key_1198_);
lean_ctor_set(v_reuseFailAlloc_1208_, 1, v_value_1199_);
lean_ctor_set(v_reuseFailAlloc_1208_, 2, v___x_1205_);
v___x_1207_ = v_reuseFailAlloc_1208_;
goto v_reusejp_1206_;
}
v_reusejp_1206_:
{
return v___x_1207_;
}
}
else
{
lean_object* v___x_1210_; 
lean_dec(v_value_1199_);
lean_dec(v_key_1198_);
if (v_isShared_1203_ == 0)
{
lean_ctor_set(v___x_1202_, 1, v_b_1196_);
lean_ctor_set(v___x_1202_, 0, v_a_1195_);
v___x_1210_ = v___x_1202_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v_a_1195_);
lean_ctor_set(v_reuseFailAlloc_1211_, 1, v_b_1196_);
lean_ctor_set(v_reuseFailAlloc_1211_, 2, v_tail_1200_);
v___x_1210_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
return v___x_1210_;
}
}
}
}
else
{
lean_dec(v_b_1196_);
lean_dec_ref(v_a_1195_);
return v_x_1197_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17___redArg(lean_object* v_m_1213_, lean_object* v_a_1214_, lean_object* v_b_1215_){
_start:
{
lean_object* v_size_1216_; lean_object* v_buckets_1217_; lean_object* v___x_1219_; uint8_t v_isShared_1220_; uint8_t v_isSharedCheck_1260_; 
v_size_1216_ = lean_ctor_get(v_m_1213_, 0);
v_buckets_1217_ = lean_ctor_get(v_m_1213_, 1);
v_isSharedCheck_1260_ = !lean_is_exclusive(v_m_1213_);
if (v_isSharedCheck_1260_ == 0)
{
v___x_1219_ = v_m_1213_;
v_isShared_1220_ = v_isSharedCheck_1260_;
goto v_resetjp_1218_;
}
else
{
lean_inc(v_buckets_1217_);
lean_inc(v_size_1216_);
lean_dec(v_m_1213_);
v___x_1219_ = lean_box(0);
v_isShared_1220_ = v_isSharedCheck_1260_;
goto v_resetjp_1218_;
}
v_resetjp_1218_:
{
lean_object* v___x_1221_; uint64_t v___x_1222_; uint64_t v___x_1223_; uint64_t v___x_1224_; uint64_t v_fold_1225_; uint64_t v___x_1226_; uint64_t v___x_1227_; uint64_t v___x_1228_; size_t v___x_1229_; size_t v___x_1230_; size_t v___x_1231_; size_t v___x_1232_; size_t v___x_1233_; lean_object* v_bkt_1234_; uint8_t v___x_1235_; 
v___x_1221_ = lean_array_get_size(v_buckets_1217_);
v___x_1222_ = l_Lean_ExprStructEq_hash(v_a_1214_);
v___x_1223_ = 32ULL;
v___x_1224_ = lean_uint64_shift_right(v___x_1222_, v___x_1223_);
v_fold_1225_ = lean_uint64_xor(v___x_1222_, v___x_1224_);
v___x_1226_ = 16ULL;
v___x_1227_ = lean_uint64_shift_right(v_fold_1225_, v___x_1226_);
v___x_1228_ = lean_uint64_xor(v_fold_1225_, v___x_1227_);
v___x_1229_ = lean_uint64_to_usize(v___x_1228_);
v___x_1230_ = lean_usize_of_nat(v___x_1221_);
v___x_1231_ = ((size_t)1ULL);
v___x_1232_ = lean_usize_sub(v___x_1230_, v___x_1231_);
v___x_1233_ = lean_usize_land(v___x_1229_, v___x_1232_);
v_bkt_1234_ = lean_array_uget_borrowed(v_buckets_1217_, v___x_1233_);
v___x_1235_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg(v_a_1214_, v_bkt_1234_);
if (v___x_1235_ == 0)
{
lean_object* v___x_1236_; lean_object* v_size_x27_1237_; lean_object* v___x_1238_; lean_object* v_buckets_x27_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; uint8_t v___x_1245_; 
v___x_1236_ = lean_unsigned_to_nat(1u);
v_size_x27_1237_ = lean_nat_add(v_size_1216_, v___x_1236_);
lean_dec(v_size_1216_);
lean_inc(v_bkt_1234_);
v___x_1238_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1238_, 0, v_a_1214_);
lean_ctor_set(v___x_1238_, 1, v_b_1215_);
lean_ctor_set(v___x_1238_, 2, v_bkt_1234_);
v_buckets_x27_1239_ = lean_array_uset(v_buckets_1217_, v___x_1233_, v___x_1238_);
v___x_1240_ = lean_unsigned_to_nat(4u);
v___x_1241_ = lean_nat_mul(v_size_x27_1237_, v___x_1240_);
v___x_1242_ = lean_unsigned_to_nat(3u);
v___x_1243_ = lean_nat_div(v___x_1241_, v___x_1242_);
lean_dec(v___x_1241_);
v___x_1244_ = lean_array_get_size(v_buckets_x27_1239_);
v___x_1245_ = lean_nat_dec_le(v___x_1243_, v___x_1244_);
lean_dec(v___x_1243_);
if (v___x_1245_ == 0)
{
lean_object* v_val_1246_; lean_object* v___x_1248_; 
v_val_1246_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24___redArg(v_buckets_x27_1239_);
if (v_isShared_1220_ == 0)
{
lean_ctor_set(v___x_1219_, 1, v_val_1246_);
lean_ctor_set(v___x_1219_, 0, v_size_x27_1237_);
v___x_1248_ = v___x_1219_;
goto v_reusejp_1247_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v_size_x27_1237_);
lean_ctor_set(v_reuseFailAlloc_1249_, 1, v_val_1246_);
v___x_1248_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1247_;
}
v_reusejp_1247_:
{
return v___x_1248_;
}
}
else
{
lean_object* v___x_1251_; 
if (v_isShared_1220_ == 0)
{
lean_ctor_set(v___x_1219_, 1, v_buckets_x27_1239_);
lean_ctor_set(v___x_1219_, 0, v_size_x27_1237_);
v___x_1251_ = v___x_1219_;
goto v_reusejp_1250_;
}
else
{
lean_object* v_reuseFailAlloc_1252_; 
v_reuseFailAlloc_1252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1252_, 0, v_size_x27_1237_);
lean_ctor_set(v_reuseFailAlloc_1252_, 1, v_buckets_x27_1239_);
v___x_1251_ = v_reuseFailAlloc_1252_;
goto v_reusejp_1250_;
}
v_reusejp_1250_:
{
return v___x_1251_;
}
}
}
else
{
lean_object* v___x_1253_; lean_object* v_buckets_x27_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1258_; 
lean_inc(v_bkt_1234_);
v___x_1253_ = lean_box(0);
v_buckets_x27_1254_ = lean_array_uset(v_buckets_1217_, v___x_1233_, v___x_1253_);
v___x_1255_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25___redArg(v_a_1214_, v_b_1215_, v_bkt_1234_);
v___x_1256_ = lean_array_uset(v_buckets_x27_1254_, v___x_1233_, v___x_1255_);
if (v_isShared_1220_ == 0)
{
lean_ctor_set(v___x_1219_, 1, v___x_1256_);
v___x_1258_ = v___x_1219_;
goto v_reusejp_1257_;
}
else
{
lean_object* v_reuseFailAlloc_1259_; 
v_reuseFailAlloc_1259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1259_, 0, v_size_1216_);
lean_ctor_set(v_reuseFailAlloc_1259_, 1, v___x_1256_);
v___x_1258_ = v_reuseFailAlloc_1259_;
goto v_reusejp_1257_;
}
v_reusejp_1257_:
{
return v___x_1258_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__2(lean_object* v_a_1261_, lean_object* v_e_1262_, lean_object* v_a_1263_){
_start:
{
lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; 
v___x_1265_ = lean_st_ref_take(v_a_1261_);
v___x_1266_ = lean_box(0);
v___x_1267_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17___redArg(v___x_1265_, v_e_1262_, v_a_1263_);
v___x_1268_ = lean_st_ref_put(v_a_1261_, v___x_1267_);
return v___x_1266_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__2___boxed(lean_object* v_a_1269_, lean_object* v_e_1270_, lean_object* v_a_1271_, lean_object* v___y_1272_){
_start:
{
lean_object* v_res_1273_; 
v_res_1273_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__2(v_a_1269_, v_e_1270_, v_a_1271_);
lean_dec(v_a_1269_);
return v_res_1273_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__2(lean_object* v___x_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_){
_start:
{
uint8_t v_tag_1280_; 
v_tag_1280_ = 0;
struct lean_results_1 _res = {v___x_1274_, v_tag_1280_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__2___boxed(lean_object* v___x_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_){
_start:
{
lean_object* v_res_1287_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__2(v___x_1281_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_);
v_res_1287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1287_, 0, _res.v0);
}
lean_dec(v___y_1285_);
lean_dec_ref(v___y_1284_);
lean_dec(v___y_1283_);
lean_dec_ref(v___y_1282_);
return v_res_1287_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0(lean_object* v_k_1288_, lean_object* v___y_1289_, lean_object* v_b_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_){
_start:
{
lean_object* v___x_1296_; 
lean_inc(v___y_1294_);
lean_inc_ref(v___y_1293_);
lean_inc(v___y_1292_);
lean_inc_ref(v___y_1291_);
lean_inc(v___y_1289_);
v___x_1296_ = lean_apply_7(v_k_1288_, v_b_1290_, v___y_1289_, v___y_1291_, v___y_1292_, v___y_1293_, v___y_1294_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1296_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1296_);
lean_dec_ref(v___x_1296_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0___boxed(lean_object* v_k_1297_, lean_object* v___y_1298_, lean_object* v_b_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_){
_start:
{
lean_object* v_res_1305_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0(v_k_1297_, v___y_1298_, v_b_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_);
v_res_1305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1305_, 0, _res.v0);
}
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec(v___y_1301_);
lean_dec_ref(v___y_1300_);
lean_dec(v___y_1298_);
return v_res_1305_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(lean_object* v_name_1306_, uint8_t v_bi_1307_, lean_object* v_type_1308_, lean_object* v_k_1309_, uint8_t v_kind_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_){
_start:
{
lean_object* v___f_1317_; lean_object* v___y_1318_; uint8_t v___y_1319_; 
lean_inc(v___y_1311_);
v___f_1317_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1317_, 0, v_k_1309_);
lean_closure_set(v___f_1317_, 1, v___y_1311_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1306_, v_bi_1307_, v_type_1308_, v___f_1317_, v_kind_1310_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_);
v___y_1318_ = _res.v0;
v___y_1319_ = _res.v1;
}
if (v___y_1319_ == 0)
{
struct lean_results_1 _res = {v___y_1318_, v___y_1319_};
return _res;
}
else
{
uint8_t v_tag_1320_; 
v_tag_1320_ = 1;
struct lean_results_1 _res = {v___y_1318_, v_tag_1320_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___boxed(lean_object* v_name_1321_, lean_object* v_bi_1322_, lean_object* v_type_1323_, lean_object* v_k_1324_, lean_object* v_kind_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_){
_start:
{
uint8_t v_bi_boxed_1332_; uint8_t v_kind_boxed_1333_; lean_object* v_res_1334_; 
v_bi_boxed_1332_ = lean_unbox(v_bi_1322_);
v_kind_boxed_1333_ = lean_unbox(v_kind_1325_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(v_name_1321_, v_bi_boxed_1332_, v_type_1323_, v_k_1324_, v_kind_boxed_1333_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_);
v_res_1334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1334_, 0, _res.v0);
}
lean_dec(v___y_1330_);
lean_dec_ref(v___y_1329_);
lean_dec(v___y_1328_);
lean_dec_ref(v___y_1327_);
lean_dec(v___y_1326_);
return v_res_1334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg(lean_object* v_name_1335_, lean_object* v_type_1336_, lean_object* v_val_1337_, lean_object* v_k_1338_, uint8_t v_nondep_1339_, uint8_t v_kind_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_){
_start:
{
lean_object* v___f_1347_; lean_object* v___y_1348_; uint8_t v___y_1349_; 
lean_inc(v___y_1341_);
v___f_1347_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1347_, 0, v_k_1338_);
lean_closure_set(v___f_1347_, 1, v___y_1341_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_1335_, v_type_1336_, v_val_1337_, v___f_1347_, v_nondep_1339_, v_kind_1340_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_);
v___y_1348_ = _res.v0;
v___y_1349_ = _res.v1;
}
if (v___y_1349_ == 0)
{
struct lean_results_1 _res = {v___y_1348_, v___y_1349_};
return _res;
}
else
{
uint8_t v_tag_1350_; 
v_tag_1350_ = 1;
struct lean_results_1 _res = {v___y_1348_, v_tag_1350_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg___boxed(lean_object* v_name_1351_, lean_object* v_type_1352_, lean_object* v_val_1353_, lean_object* v_k_1354_, lean_object* v_nondep_1355_, lean_object* v_kind_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_){
_start:
{
uint8_t v_nondep_boxed_1363_; uint8_t v_kind_boxed_1364_; lean_object* v_res_1365_; 
v_nondep_boxed_1363_ = lean_unbox(v_nondep_1355_);
v_kind_boxed_1364_ = lean_unbox(v_kind_1356_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg(v_name_1351_, v_type_1352_, v_val_1353_, v_k_1354_, v_nondep_boxed_1363_, v_kind_boxed_1364_, v___y_1357_, v___y_1358_, v___y_1359_, v___y_1360_, v___y_1361_);
v_res_1365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1365_, 0, _res.v0);
}
lean_dec(v___y_1361_);
lean_dec_ref(v___y_1360_);
lean_dec(v___y_1359_);
lean_dec_ref(v___y_1358_);
lean_dec(v___y_1357_);
return v_res_1365_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___lam__0___boxed(lean_object* v_fvars_1366_, lean_object* v_pre_1367_, lean_object* v_post_1368_, lean_object* v_usedLetOnly_1369_, lean_object* v_skipConstInApp_1370_, lean_object* v_skipInstances_1371_, lean_object* v_body_1372_, lean_object* v_x_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_){
_start:
{
uint8_t v_usedLetOnly_boxed_1380_; uint8_t v_skipConstInApp_boxed_1381_; uint8_t v_skipInstances_boxed_1382_; lean_object* v_res_1383_; 
v_usedLetOnly_boxed_1380_ = lean_unbox(v_usedLetOnly_1369_);
v_skipConstInApp_boxed_1381_ = lean_unbox(v_skipConstInApp_1370_);
v_skipInstances_boxed_1382_ = lean_unbox(v_skipInstances_1371_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___lam__0(v_fvars_1366_, v_pre_1367_, v_post_1368_, v_usedLetOnly_boxed_1380_, v_skipConstInApp_boxed_1381_, v_skipInstances_boxed_1382_, v_body_1372_, v_x_1373_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_);
v_res_1383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1383_, 0, _res.v0);
}
lean_dec(v___y_1378_);
lean_dec_ref(v___y_1377_);
lean_dec(v___y_1376_);
lean_dec_ref(v___y_1375_);
lean_dec(v___y_1374_);
return v_res_1383_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__10(lean_object* v_pre_1385_, lean_object* v_post_1386_, uint8_t v_usedLetOnly_1387_, uint8_t v_skipConstInApp_1388_, uint8_t v_skipInstances_1389_, size_t v_sz_1390_, size_t v_i_1391_, lean_object* v_bs_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_){
_start:
{
uint8_t v___x_1399_; 
v___x_1399_ = lean_usize_dec_lt(v_i_1391_, v_sz_1390_);
if (v___x_1399_ == 0)
{
uint8_t v_tag_1400_; 
lean_dec_ref(v_post_1386_);
lean_dec_ref(v_pre_1385_);
v_tag_1400_ = 0;
struct lean_results_1 _res = {v_bs_1392_, v_tag_1400_};
return _res;
}
else
{
lean_object* v_v_1401_; lean_object* v___x_1402_; lean_object* v_bs_x27_1403_; lean_object* v___y_1404_; uint8_t v___y_1405_; 
v_v_1401_ = lean_array_uget(v_bs_1392_, v_i_1391_);
v___x_1402_ = lean_unsigned_to_nat(0u);
v_bs_x27_1403_ = lean_array_uset(v_bs_1392_, v_i_1391_, v___x_1402_);
lean_inc_ref(v_post_1386_);
lean_inc_ref(v_pre_1385_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1385_, v_post_1386_, v_usedLetOnly_1387_, v_skipConstInApp_1388_, v_skipInstances_1389_, v_v_1401_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_);
v___y_1404_ = _res.v0;
v___y_1405_ = _res.v1;
}
if (v___y_1405_ == 0)
{
size_t v___x_1406_; size_t v___x_1407_; lean_object* v___x_1408_; 
v___x_1406_ = ((size_t)1ULL);
v___x_1407_ = lean_usize_add(v_i_1391_, v___x_1406_);
v___x_1408_ = lean_array_uset(v_bs_x27_1403_, v_i_1391_, v___y_1404_);
v_i_1391_ = v___x_1407_;
v_bs_1392_ = v___x_1408_;
goto _start;
}
else
{
uint8_t v_tag_1411_; 
lean_dec_ref(v_bs_x27_1403_);
lean_dec_ref(v_post_1386_);
lean_dec_ref(v_pre_1385_);
v_tag_1411_ = 1;
struct lean_results_1 _res = {v___y_1404_, v_tag_1411_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(lean_object* v_pre_1412_, lean_object* v_post_1413_, uint8_t v_usedLetOnly_1414_, uint8_t v_skipConstInApp_1415_, uint8_t v_skipInstances_1416_, lean_object* v_e_1417_, lean_object* v_a_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_){
_start:
{
lean_object* v___x_1424_; 
lean_inc_ref(v_post_1413_);
lean_inc(v___y_1422_);
lean_inc_ref(v___y_1421_);
lean_inc(v___y_1420_);
lean_inc_ref(v___y_1419_);
lean_inc_ref(v_e_1417_);
v___x_1424_ = lean_apply_6(v_post_1413_, v_e_1417_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, lean_box(0));
if (lean_ptr_tag(v___x_1424_) == 0)
{
lean_object* v_a_1425_; 
v_a_1425_ = lean_ctor_get(v___x_1424_, 0);
lean_inc(v_a_1425_);
lean_dec_ref_known(v___x_1424_, 1);
switch(lean_obj_tag(v_a_1425_))
{
case 0:
{
lean_object* v_e_1426_; uint8_t v_tag_1427_; 
lean_dec_ref(v_e_1417_);
lean_dec_ref(v_post_1413_);
lean_dec_ref(v_pre_1412_);
v_e_1426_ = lean_ctor_get(v_a_1425_, 0);
lean_inc_ref(v_e_1426_);
lean_dec_ref_known(v_a_1425_, 1);
v_tag_1427_ = 0;
struct lean_results_1 _res = {v_e_1426_, v_tag_1427_};
return _res;
}
case 1:
{
lean_object* v_e_1428_; 
lean_dec_ref(v_e_1417_);
v_e_1428_ = lean_ctor_get(v_a_1425_, 0);
lean_inc_ref(v_e_1428_);
lean_dec_ref_known(v_a_1425_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1412_, v_post_1413_, v_usedLetOnly_1414_, v_skipConstInApp_1415_, v_skipInstances_1416_, v_e_1428_, v_a_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_);
}
case 2:
{
lean_object* v_e_x3f_1431_; 
lean_dec_ref(v_post_1413_);
lean_dec_ref(v_pre_1412_);
v_e_x3f_1431_ = lean_ctor_get(v_a_1425_, 0);
lean_inc(v_e_x3f_1431_);
lean_dec_ref_known(v_a_1425_, 1);
if (!lean_is_scalar(v_e_x3f_1431_))
{
lean_object* v_val_1433_; uint8_t v_tag_1434_; 
lean_dec_ref(v_e_1417_);
v_val_1433_ = lean_ctor_get(v_e_x3f_1431_, 0);
lean_inc(v_val_1433_);
lean_dec_ref_known(v_e_x3f_1431_, 1);
v_tag_1434_ = 0;
struct lean_results_1 _res = {v_val_1433_, v_tag_1434_};
return _res;
}
else
{
uint8_t v_tag_1432_; 
v_tag_1432_ = 0;
struct lean_results_1 _res = {v_e_1417_, v_tag_1432_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_1435_; uint8_t v_tag_1436_; 
lean_dec_ref(v_e_1417_);
lean_dec_ref(v_post_1413_);
lean_dec_ref(v_pre_1412_);
v_a_1435_ = lean_ctor_get(v___x_1424_, 0);
lean_inc(v_a_1435_);
lean_dec_ref_known(v___x_1424_, 1);
v_tag_1436_ = 1;
struct lean_results_1 _res = {v_a_1435_, v_tag_1436_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0(lean_object* v_pre_1437_, lean_object* v_post_1438_, uint8_t v_usedLetOnly_1439_, uint8_t v_skipConstInApp_1440_, uint8_t v_skipInstances_1441_, lean_object* v___x_1442_, lean_object* v___y_1443_, lean_object* v_b_1444_, lean_object* v_a_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
lean_object* v___y_1451_; uint8_t v___y_1452_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1437_, v_post_1438_, v_usedLetOnly_1439_, v_skipConstInApp_1440_, v_skipInstances_1441_, v___x_1442_, v___y_1443_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
v___y_1451_ = _res.v0;
v___y_1452_ = _res.v1;
}
if (v___y_1452_ == 0)
{
lean_object* v___x_1453_; lean_object* v___x_1454_; uint8_t v_tag_1455_; 
v___x_1453_ = lean_array_fset(v_b_1444_, v_a_1445_, v___y_1451_);
v___x_1454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1454_, 0, v___x_1453_);
v_tag_1455_ = 0;
struct lean_results_1 _res = {v___x_1454_, v_tag_1455_};
return _res;
}
else
{
uint8_t v_tag_1456_; 
lean_dec_ref(v_b_1444_);
v_tag_1456_ = 1;
struct lean_results_1 _res = {v___y_1451_, v_tag_1456_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0___boxed(lean_object* v_pre_1457_, lean_object* v_post_1458_, lean_object* v_usedLetOnly_1459_, lean_object* v_skipConstInApp_1460_, lean_object* v_skipInstances_1461_, lean_object* v___x_1462_, lean_object* v___y_1463_, lean_object* v_b_1464_, lean_object* v_a_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_){
_start:
{
uint8_t v_usedLetOnly_boxed_1471_; uint8_t v_skipConstInApp_boxed_1472_; uint8_t v_skipInstances_boxed_1473_; lean_object* v_res_1474_; 
v_usedLetOnly_boxed_1471_ = lean_unbox(v_usedLetOnly_1459_);
v_skipConstInApp_boxed_1472_ = lean_unbox(v_skipConstInApp_1460_);
v_skipInstances_boxed_1473_ = lean_unbox(v_skipInstances_1461_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0(v_pre_1457_, v_post_1458_, v_usedLetOnly_boxed_1471_, v_skipConstInApp_boxed_1472_, v_skipInstances_boxed_1473_, v___x_1462_, v___y_1463_, v_b_1464_, v_a_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_);
v_res_1474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1474_, 0, _res.v0);
}
lean_dec(v___y_1469_);
lean_dec_ref(v___y_1468_);
lean_dec(v___y_1467_);
lean_dec_ref(v___y_1466_);
lean_dec(v_a_1465_);
lean_dec(v___y_1463_);
return v_res_1474_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg(lean_object* v_upperBound_1475_, lean_object* v___x_1476_, lean_object* v_pre_1477_, lean_object* v_post_1478_, uint8_t v_usedLetOnly_1479_, uint8_t v_skipConstInApp_1480_, uint8_t v_skipInstances_1481_, lean_object* v_a_1482_, lean_object* v_b_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_){
_start:
{
lean_object* v___y_1491_; uint8_t v___x_1503_; 
v___x_1503_ = lean_nat_dec_lt(v_a_1482_, v_upperBound_1475_);
if (v___x_1503_ == 0)
{
uint8_t v_tag_1504_; 
lean_dec(v_a_1482_);
lean_dec_ref(v_post_1478_);
lean_dec_ref(v_pre_1477_);
v_tag_1504_ = 0;
struct lean_results_1 _res = {v_b_1483_, v_tag_1504_};
return _res;
}
else
{
lean_object* v___x_1505_; lean_object* v___x_1506_; uint8_t v___x_1507_; 
v___x_1505_ = lean_array_fget_borrowed(v_b_1483_, v_a_1482_);
v___x_1506_ = lean_array_get_size(v___x_1476_);
v___x_1507_ = lean_nat_dec_lt(v_a_1482_, v___x_1506_);
if (v___x_1507_ == 0)
{
lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___f_1511_; 
lean_inc(v___x_1505_);
v___x_1508_ = lean_box(v_usedLetOnly_1479_);
v___x_1509_ = lean_box(v_skipConstInApp_1480_);
v___x_1510_ = lean_box(v_skipInstances_1481_);
lean_inc(v_a_1482_);
lean_inc(v___y_1484_);
lean_inc_ref(v_post_1478_);
lean_inc_ref(v_pre_1477_);
v___f_1511_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_1511_, 0, v_pre_1477_);
lean_closure_set(v___f_1511_, 1, v_post_1478_);
lean_closure_set(v___f_1511_, 2, v___x_1508_);
lean_closure_set(v___f_1511_, 3, v___x_1509_);
lean_closure_set(v___f_1511_, 4, v___x_1510_);
lean_closure_set(v___f_1511_, 5, v___x_1505_);
lean_closure_set(v___f_1511_, 6, v___y_1484_);
lean_closure_set(v___f_1511_, 7, v_b_1483_);
lean_closure_set(v___f_1511_, 8, v_a_1482_);
v___y_1491_ = v___f_1511_;
goto v___jp_1490_;
}
else
{
lean_object* v___x_1512_; uint8_t v_isInstance_1513_; 
v___x_1512_ = lean_array_fget_borrowed(v___x_1476_, v_a_1482_);
v_isInstance_1513_ = lean_ctor_get_uint8(v___x_1512_, sizeof(void*)*1 + 4);
if (v_isInstance_1513_ == 0)
{
lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___f_1517_; 
lean_inc(v___x_1505_);
v___x_1514_ = lean_box(v_usedLetOnly_1479_);
v___x_1515_ = lean_box(v_skipConstInApp_1480_);
v___x_1516_ = lean_box(v_skipInstances_1481_);
lean_inc(v_a_1482_);
lean_inc(v___y_1484_);
lean_inc_ref(v_post_1478_);
lean_inc_ref(v_pre_1477_);
v___f_1517_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_1517_, 0, v_pre_1477_);
lean_closure_set(v___f_1517_, 1, v_post_1478_);
lean_closure_set(v___f_1517_, 2, v___x_1514_);
lean_closure_set(v___f_1517_, 3, v___x_1515_);
lean_closure_set(v___f_1517_, 4, v___x_1516_);
lean_closure_set(v___f_1517_, 5, v___x_1505_);
lean_closure_set(v___f_1517_, 6, v___y_1484_);
lean_closure_set(v___f_1517_, 7, v_b_1483_);
lean_closure_set(v___f_1517_, 8, v_a_1482_);
v___y_1491_ = v___f_1517_;
goto v___jp_1490_;
}
else
{
lean_object* v___x_1518_; lean_object* v___f_1519_; 
v___x_1518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1518_, 0, v_b_1483_);
v___f_1519_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__2___boxed), 6, 1);
lean_closure_set(v___f_1519_, 0, v___x_1518_);
v___y_1491_ = v___f_1519_;
goto v___jp_1490_;
}
}
}
v___jp_1490_:
{
lean_object* v___x_1492_; 
lean_inc(v___y_1488_);
lean_inc_ref(v___y_1487_);
lean_inc(v___y_1486_);
lean_inc_ref(v___y_1485_);
v___x_1492_ = lean_apply_5(v___y_1491_, v___y_1485_, v___y_1486_, v___y_1487_, v___y_1488_, lean_box(0));
if (lean_ptr_tag(v___x_1492_) == 0)
{
lean_object* v_a_1493_; 
v_a_1493_ = lean_ctor_get(v___x_1492_, 0);
lean_inc(v_a_1493_);
lean_dec_ref_known(v___x_1492_, 1);
if (lean_obj_tag(v_a_1493_) == 0)
{
lean_object* v_a_1494_; uint8_t v_tag_1495_; 
lean_dec(v_a_1482_);
lean_dec_ref(v_post_1478_);
lean_dec_ref(v_pre_1477_);
v_a_1494_ = lean_ctor_get(v_a_1493_, 0);
lean_inc(v_a_1494_);
lean_dec_ref_known(v_a_1493_, 1);
v_tag_1495_ = 0;
struct lean_results_1 _res = {v_a_1494_, v_tag_1495_};
return _res;
}
else
{
lean_object* v_a_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; 
v_a_1496_ = lean_ctor_get(v_a_1493_, 0);
lean_inc(v_a_1496_);
lean_dec_ref_known(v_a_1493_, 1);
v___x_1497_ = lean_unsigned_to_nat(1u);
v___x_1498_ = lean_nat_add(v_a_1482_, v___x_1497_);
lean_dec(v_a_1482_);
v_a_1482_ = v___x_1498_;
v_b_1483_ = v_a_1496_;
goto _start;
}
}
else
{
lean_object* v_a_1501_; uint8_t v_tag_1502_; 
lean_dec(v_a_1482_);
lean_dec_ref(v_post_1478_);
lean_dec_ref(v_pre_1477_);
v_a_1501_ = lean_ctor_get(v___x_1492_, 0);
lean_inc(v_a_1501_);
lean_dec_ref_known(v___x_1492_, 1);
v_tag_1502_ = 1;
struct lean_results_1 _res = {v_a_1501_, v_tag_1502_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___lam__0(lean_object* v_fvars_1522_, lean_object* v_pre_1523_, lean_object* v_post_1524_, uint8_t v_usedLetOnly_1525_, uint8_t v_skipConstInApp_1526_, uint8_t v_skipInstances_1527_, lean_object* v_body_1528_, lean_object* v_x_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_){
_start:
{
lean_object* v___x_1536_; 
v___x_1536_ = lean_array_push(v_fvars_1522_, v_x_1529_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14(v_pre_1523_, v_post_1524_, v_usedLetOnly_1525_, v_skipConstInApp_1526_, v_skipInstances_1527_, v___x_1536_, v_body_1528_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___lam__0___boxed(lean_object* v_fvars_1539_, lean_object* v_pre_1540_, lean_object* v_post_1541_, lean_object* v_usedLetOnly_1542_, lean_object* v_skipConstInApp_1543_, lean_object* v_skipInstances_1544_, lean_object* v_body_1545_, lean_object* v_x_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_){
_start:
{
uint8_t v_usedLetOnly_boxed_1553_; uint8_t v_skipConstInApp_boxed_1554_; uint8_t v_skipInstances_boxed_1555_; lean_object* v_res_1556_; 
v_usedLetOnly_boxed_1553_ = lean_unbox(v_usedLetOnly_1542_);
v_skipConstInApp_boxed_1554_ = lean_unbox(v_skipConstInApp_1543_);
v_skipInstances_boxed_1555_ = lean_unbox(v_skipInstances_1544_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___lam__0(v_fvars_1539_, v_pre_1540_, v_post_1541_, v_usedLetOnly_boxed_1553_, v_skipConstInApp_boxed_1554_, v_skipInstances_boxed_1555_, v_body_1545_, v_x_1546_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_, v___y_1551_);
v_res_1556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1556_, 0, _res.v0);
}
lean_dec(v___y_1551_);
lean_dec_ref(v___y_1550_);
lean_dec(v___y_1549_);
lean_dec_ref(v___y_1548_);
lean_dec(v___y_1547_);
return v_res_1556_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14(lean_object* v_pre_1557_, lean_object* v_post_1558_, uint8_t v_usedLetOnly_1559_, uint8_t v_skipConstInApp_1560_, uint8_t v_skipInstances_1561_, lean_object* v_fvars_1562_, lean_object* v_e_1563_, lean_object* v_a_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_){
_start:
{
if (lean_ptr_tag(v_e_1563_) == 6)
{
lean_object* v_binderName_1570_; lean_object* v_binderType_1571_; lean_object* v_body_1572_; uint8_t v_binderInfo_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___f_1577_; lean_object* v___x_1578_; lean_object* v___y_1579_; uint8_t v___y_1580_; 
v_binderName_1570_ = lean_ctor_get(v_e_1563_, 0);
lean_inc(v_binderName_1570_);
v_binderType_1571_ = lean_ctor_get(v_e_1563_, 1);
lean_inc_ref(v_binderType_1571_);
v_body_1572_ = lean_ctor_get(v_e_1563_, 2);
lean_inc_ref(v_body_1572_);
v_binderInfo_1573_ = lean_ctor_get_uint8(v_e_1563_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1563_, 3);
v___x_1574_ = lean_box(v_usedLetOnly_1559_);
v___x_1575_ = lean_box(v_skipConstInApp_1560_);
v___x_1576_ = lean_box(v_skipInstances_1561_);
lean_inc_ref(v_post_1558_);
lean_inc_ref(v_pre_1557_);
lean_inc_ref(v_fvars_1562_);
v___f_1577_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___lam__0___boxed), 14, 7);
lean_closure_set(v___f_1577_, 0, v_fvars_1562_);
lean_closure_set(v___f_1577_, 1, v_pre_1557_);
lean_closure_set(v___f_1577_, 2, v_post_1558_);
lean_closure_set(v___f_1577_, 3, v___x_1574_);
lean_closure_set(v___f_1577_, 4, v___x_1575_);
lean_closure_set(v___f_1577_, 5, v___x_1576_);
lean_closure_set(v___f_1577_, 6, v_body_1572_);
v___x_1578_ = lean_expr_instantiate_rev(v_binderType_1571_, v_fvars_1562_);
lean_dec_ref(v_fvars_1562_);
lean_dec_ref(v_binderType_1571_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1557_, v_post_1558_, v_usedLetOnly_1559_, v_skipConstInApp_1560_, v_skipInstances_1561_, v___x_1578_, v_a_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_);
v___y_1579_ = _res.v0;
v___y_1580_ = _res.v1;
}
if (v___y_1580_ == 0)
{
uint8_t v___x_1581_; 
v___x_1581_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(v_binderName_1570_, v_binderInfo_1573_, v___y_1579_, v___f_1577_, v___x_1581_, v_a_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_);
}
else
{
lean_dec_ref(v___f_1577_);
lean_dec(v_binderName_1570_);
struct lean_results_1 _res = {v___y_1579_, v___y_1580_};
return _res;
}
}
else
{
lean_object* v___x_1584_; lean_object* v___y_1585_; uint8_t v___y_1586_; 
v___x_1584_ = lean_expr_instantiate_rev(v_e_1563_, v_fvars_1562_);
lean_dec_ref(v_e_1563_);
lean_inc_ref(v_post_1558_);
lean_inc_ref(v_pre_1557_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1557_, v_post_1558_, v_usedLetOnly_1559_, v_skipConstInApp_1560_, v_skipInstances_1561_, v___x_1584_, v_a_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_);
v___y_1585_ = _res.v0;
v___y_1586_ = _res.v1;
}
if (v___y_1586_ == 0)
{
uint8_t v___x_1587_; uint8_t v___x_1588_; uint8_t v___x_1589_; lean_object* v___y_1590_; uint8_t v___y_1591_; 
v___x_1587_ = 0;
v___x_1588_ = 1;
v___x_1589_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_fvars_1562_, v___y_1585_, v___x_1587_, v_usedLetOnly_1559_, v___x_1587_, v___x_1588_, v___x_1589_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_);
v___y_1590_ = _res.v0;
v___y_1591_ = _res.v1;
}
lean_dec_ref(v_fvars_1562_);
if (v___y_1591_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1557_, v_post_1558_, v_usedLetOnly_1559_, v_skipConstInApp_1560_, v_skipInstances_1561_, v___y_1590_, v_a_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_);
}
else
{
lean_dec_ref(v_post_1558_);
lean_dec_ref(v_pre_1557_);
struct lean_results_1 _res = {v___y_1590_, v___y_1591_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_1562_);
lean_dec_ref(v_post_1558_);
lean_dec_ref(v_pre_1557_);
struct lean_results_1 _res = {v___y_1585_, v___y_1586_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___lam__0(lean_object* v_fvars_1594_, lean_object* v_pre_1595_, lean_object* v_post_1596_, uint8_t v_usedLetOnly_1597_, uint8_t v_skipConstInApp_1598_, uint8_t v_skipInstances_1599_, lean_object* v_body_1600_, lean_object* v_x_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_){
_start:
{
lean_object* v___x_1608_; 
v___x_1608_ = lean_array_push(v_fvars_1594_, v_x_1601_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15(v_pre_1595_, v_post_1596_, v_usedLetOnly_1597_, v_skipConstInApp_1598_, v_skipInstances_1599_, v___x_1608_, v_body_1600_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___lam__0___boxed(lean_object* v_fvars_1611_, lean_object* v_pre_1612_, lean_object* v_post_1613_, lean_object* v_usedLetOnly_1614_, lean_object* v_skipConstInApp_1615_, lean_object* v_skipInstances_1616_, lean_object* v_body_1617_, lean_object* v_x_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_){
_start:
{
uint8_t v_usedLetOnly_boxed_1625_; uint8_t v_skipConstInApp_boxed_1626_; uint8_t v_skipInstances_boxed_1627_; lean_object* v_res_1628_; 
v_usedLetOnly_boxed_1625_ = lean_unbox(v_usedLetOnly_1614_);
v_skipConstInApp_boxed_1626_ = lean_unbox(v_skipConstInApp_1615_);
v_skipInstances_boxed_1627_ = lean_unbox(v_skipInstances_1616_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___lam__0(v_fvars_1611_, v_pre_1612_, v_post_1613_, v_usedLetOnly_boxed_1625_, v_skipConstInApp_boxed_1626_, v_skipInstances_boxed_1627_, v_body_1617_, v_x_1618_, v___y_1619_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_);
v_res_1628_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1628_, 0, _res.v0);
}
lean_dec(v___y_1623_);
lean_dec_ref(v___y_1622_);
lean_dec(v___y_1621_);
lean_dec_ref(v___y_1620_);
lean_dec(v___y_1619_);
return v_res_1628_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15(lean_object* v_pre_1629_, lean_object* v_post_1630_, uint8_t v_usedLetOnly_1631_, uint8_t v_skipConstInApp_1632_, uint8_t v_skipInstances_1633_, lean_object* v_fvars_1634_, lean_object* v_e_1635_, lean_object* v_a_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_){
_start:
{
if (lean_ptr_tag(v_e_1635_) == 8)
{
lean_object* v_declName_1642_; lean_object* v_type_1643_; lean_object* v_value_1644_; lean_object* v_body_1645_; uint8_t v_nondep_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___f_1650_; lean_object* v___x_1651_; lean_object* v___y_1652_; uint8_t v___y_1653_; 
v_declName_1642_ = lean_ctor_get(v_e_1635_, 0);
lean_inc(v_declName_1642_);
v_type_1643_ = lean_ctor_get(v_e_1635_, 1);
lean_inc_ref(v_type_1643_);
v_value_1644_ = lean_ctor_get(v_e_1635_, 2);
lean_inc_ref(v_value_1644_);
v_body_1645_ = lean_ctor_get(v_e_1635_, 3);
lean_inc_ref(v_body_1645_);
v_nondep_1646_ = lean_ctor_get_uint8(v_e_1635_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_1635_, 4);
v___x_1647_ = lean_box(v_usedLetOnly_1631_);
v___x_1648_ = lean_box(v_skipConstInApp_1632_);
v___x_1649_ = lean_box(v_skipInstances_1633_);
lean_inc_ref_n(v_post_1630_, 2);
lean_inc_ref_n(v_pre_1629_, 2);
lean_inc_ref(v_fvars_1634_);
v___f_1650_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___lam__0___boxed), 14, 7);
lean_closure_set(v___f_1650_, 0, v_fvars_1634_);
lean_closure_set(v___f_1650_, 1, v_pre_1629_);
lean_closure_set(v___f_1650_, 2, v_post_1630_);
lean_closure_set(v___f_1650_, 3, v___x_1647_);
lean_closure_set(v___f_1650_, 4, v___x_1648_);
lean_closure_set(v___f_1650_, 5, v___x_1649_);
lean_closure_set(v___f_1650_, 6, v_body_1645_);
v___x_1651_ = lean_expr_instantiate_rev(v_type_1643_, v_fvars_1634_);
lean_dec_ref(v_type_1643_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1629_, v_post_1630_, v_usedLetOnly_1631_, v_skipConstInApp_1632_, v_skipInstances_1633_, v___x_1651_, v_a_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_);
v___y_1652_ = _res.v0;
v___y_1653_ = _res.v1;
}
if (v___y_1653_ == 0)
{
lean_object* v___x_1654_; lean_object* v___y_1655_; uint8_t v___y_1656_; 
v___x_1654_ = lean_expr_instantiate_rev(v_value_1644_, v_fvars_1634_);
lean_dec_ref(v_fvars_1634_);
lean_dec_ref(v_value_1644_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1629_, v_post_1630_, v_usedLetOnly_1631_, v_skipConstInApp_1632_, v_skipInstances_1633_, v___x_1654_, v_a_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_);
v___y_1655_ = _res.v0;
v___y_1656_ = _res.v1;
}
if (v___y_1656_ == 0)
{
uint8_t v___x_1657_; 
v___x_1657_ = 0;
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg(v_declName_1642_, v___y_1652_, v___y_1655_, v___f_1650_, v_nondep_1646_, v___x_1657_, v_a_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_);
}
else
{
lean_dec(v___y_1652_);
lean_dec_ref(v___f_1650_);
lean_dec(v_declName_1642_);
struct lean_results_1 _res = {v___y_1655_, v___y_1656_};
return _res;
}
}
else
{
lean_dec_ref(v___f_1650_);
lean_dec_ref(v_value_1644_);
lean_dec(v_declName_1642_);
lean_dec_ref(v_fvars_1634_);
lean_dec_ref(v_post_1630_);
lean_dec_ref(v_pre_1629_);
struct lean_results_1 _res = {v___y_1652_, v___y_1653_};
return _res;
}
}
else
{
lean_object* v___x_1660_; lean_object* v___y_1661_; uint8_t v___y_1662_; 
v___x_1660_ = lean_expr_instantiate_rev(v_e_1635_, v_fvars_1634_);
lean_dec_ref(v_e_1635_);
lean_inc_ref(v_post_1630_);
lean_inc_ref(v_pre_1629_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1629_, v_post_1630_, v_usedLetOnly_1631_, v_skipConstInApp_1632_, v_skipInstances_1633_, v___x_1660_, v_a_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_);
v___y_1661_ = _res.v0;
v___y_1662_ = _res.v1;
}
if (v___y_1662_ == 0)
{
uint8_t v___x_1663_; uint8_t v___x_1664_; lean_object* v___y_1665_; uint8_t v___y_1666_; 
v___x_1663_ = 0;
v___x_1664_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v_fvars_1634_, v___y_1661_, v_usedLetOnly_1631_, v___x_1663_, v___x_1664_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_);
v___y_1665_ = _res.v0;
v___y_1666_ = _res.v1;
}
lean_dec_ref(v_fvars_1634_);
if (v___y_1666_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1629_, v_post_1630_, v_usedLetOnly_1631_, v_skipConstInApp_1632_, v_skipInstances_1633_, v___y_1665_, v_a_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_);
}
else
{
lean_dec_ref(v_post_1630_);
lean_dec_ref(v_pre_1629_);
struct lean_results_1 _res = {v___y_1665_, v___y_1666_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_1634_);
lean_dec_ref(v_post_1630_);
lean_dec_ref(v_pre_1629_);
struct lean_results_1 _res = {v___y_1661_, v___y_1662_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1(uint8_t v_skipInstances_1669_, lean_object* v_pre_1670_, lean_object* v_post_1671_, uint8_t v_usedLetOnly_1672_, uint8_t v_skipConstInApp_1673_, lean_object* v___x_1674_, lean_object* v_e_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_){
_start:
{
lean_object* v___y_1683_; lean_object* v_f_1684_; lean_object* v___y_1685_; lean_object* v___y_1706_; uint8_t v___y_1707_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_1674_, v___y_1679_, v___y_1680_);
v___y_1706_ = _res.v0;
v___y_1707_ = _res.v1;
}
if (v___y_1707_ == 0)
{
lean_object* v___x_1708_; 
lean_dec(v___y_1706_);
lean_inc_ref(v_pre_1670_);
lean_inc(v___y_1680_);
lean_inc_ref(v___y_1679_);
lean_inc(v___y_1678_);
lean_inc_ref(v___y_1677_);
lean_inc_ref(v_e_1675_);
v___x_1708_ = lean_apply_6(v_pre_1670_, v_e_1675_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_, lean_box(0));
if (lean_ptr_tag(v___x_1708_) == 0)
{
lean_object* v_a_1709_; lean_object* v___y_1711_; lean_object* v___y_1712_; lean_object* v___y_1713_; lean_object* v_f_1717_; lean_object* v_args_1718_; lean_object* v___y_1719_; lean_object* v___y_1722_; 
v_a_1709_ = lean_ctor_get(v___x_1708_, 0);
lean_inc(v_a_1709_);
lean_dec_ref_known(v___x_1708_, 1);
switch(lean_obj_tag(v_a_1709_))
{
case 0:
{
lean_object* v_e_1764_; uint8_t v_tag_1765_; 
lean_dec_ref(v_e_1675_);
lean_dec_ref(v_post_1671_);
lean_dec_ref(v_pre_1670_);
v_e_1764_ = lean_ctor_get(v_a_1709_, 0);
lean_inc_ref(v_e_1764_);
lean_dec_ref_known(v_a_1709_, 1);
v_tag_1765_ = 0;
struct lean_results_1 _res = {v_e_1764_, v_tag_1765_};
return _res;
}
case 1:
{
lean_object* v_e_1766_; 
lean_dec_ref(v_e_1675_);
v_e_1766_ = lean_ctor_get(v_a_1709_, 0);
lean_inc_ref(v_e_1766_);
lean_dec_ref_known(v_a_1709_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1670_, v_post_1671_, v_usedLetOnly_1672_, v_skipConstInApp_1673_, v_skipInstances_1669_, v_e_1766_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
}
case 2:
{
lean_object* v_e_x3f_1769_; 
v_e_x3f_1769_ = lean_ctor_get(v_a_1709_, 0);
lean_inc(v_e_x3f_1769_);
lean_dec_ref_known(v_a_1709_, 1);
if (!lean_is_scalar(v_e_x3f_1769_))
{
lean_object* v_val_1770_; 
lean_dec_ref(v_e_1675_);
v_val_1770_ = lean_ctor_get(v_e_x3f_1769_, 0);
lean_inc(v_val_1770_);
lean_dec_ref_known(v_e_x3f_1769_, 1);
v___y_1722_ = v_val_1770_;
goto v___jp_1721_;
}
else
{
v___y_1722_ = v_e_1675_;
goto v___jp_1721_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1710_:
{
lean_object* v___y_1714_; uint8_t v___y_1715_; 
lean_inc_ref(v_post_1671_);
lean_inc_ref(v_pre_1670_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1670_, v_post_1671_, v_usedLetOnly_1672_, v_skipConstInApp_1673_, v_skipInstances_1669_, v___y_1712_, v___y_1713_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
v___y_1714_ = _res.v0;
v___y_1715_ = _res.v1;
}
if (v___y_1715_ == 0)
{
v___y_1683_ = v___y_1711_;
v_f_1684_ = v___y_1714_;
v___y_1685_ = v___y_1713_;
goto v___jp_1682_;
}
else
{
lean_dec_ref(v___y_1711_);
lean_dec_ref(v_post_1671_);
lean_dec_ref(v_pre_1670_);
struct lean_results_1 _res = {v___y_1714_, v___y_1715_};
return _res;
}
}
v___jp_1716_:
{
if (v_skipConstInApp_1673_ == 0)
{
v___y_1711_ = v_args_1718_;
v___y_1712_ = v_f_1717_;
v___y_1713_ = v___y_1719_;
goto v___jp_1710_;
}
else
{
uint8_t v___x_1720_; 
v___x_1720_ = l_Lean_Expr_isConst(v_f_1717_);
if (v___x_1720_ == 0)
{
v___y_1711_ = v_args_1718_;
v___y_1712_ = v_f_1717_;
v___y_1713_ = v___y_1719_;
goto v___jp_1710_;
}
else
{
v___y_1683_ = v_args_1718_;
v_f_1684_ = v_f_1717_;
v___y_1685_ = v___y_1719_;
goto v___jp_1682_;
}
}
}
v___jp_1721_:
{
switch(lean_ptr_tag(v___y_1722_))
{
case 7:
{
lean_object* v___x_1723_; 
v___x_1723_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13(v_pre_1670_, v_post_1671_, v_usedLetOnly_1672_, v_skipConstInApp_1673_, v_skipInstances_1669_, v___x_1723_, v___y_1722_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
}
case 6:
{
lean_object* v___x_1726_; 
v___x_1726_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14(v_pre_1670_, v_post_1671_, v_usedLetOnly_1672_, v_skipConstInApp_1673_, v_skipInstances_1669_, v___x_1726_, v___y_1722_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
}
case 8:
{
lean_object* v___x_1729_; 
v___x_1729_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15(v_pre_1670_, v_post_1671_, v_usedLetOnly_1672_, v_skipConstInApp_1673_, v_skipInstances_1669_, v___x_1729_, v___y_1722_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
}
case 5:
{
lean_object* v___x_1732_; uint8_t v___x_1733_; 
v___x_1732_ = l_Lean_Expr_getAppFn(v___y_1722_);
v___x_1733_ = l_Lean_Expr_isApp(v___y_1722_);
if (v___x_1733_ == 0)
{
lean_object* v___x_1734_; 
lean_dec_ref_known(v___y_1722_, 2);
v___x_1734_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0));
v_f_1717_ = v___x_1732_;
v_args_1718_ = v___x_1734_;
v___y_1719_ = v___y_1676_;
goto v___jp_1716_;
}
else
{
lean_object* v___x_1735_; lean_object* v___x_1736_; 
v___x_1735_ = l_Lean_Expr_getAppNumArgs(v___y_1722_);
v___x_1736_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1735_, v___y_1722_);
lean_dec_ref_known(v___y_1722_, 2);
lean_dec(v___x_1735_);
v_f_1717_ = v___x_1732_;
v_args_1718_ = v___x_1736_;
v___y_1719_ = v___y_1676_;
goto v___jp_1716_;
}
}
case 10:
{
lean_object* v_data_1737_; lean_object* v_expr_1738_; lean_object* v___y_1739_; uint8_t v___y_1740_; 
v_data_1737_ = lean_ctor_get(v___y_1722_, 0);
v_expr_1738_ = lean_ctor_get(v___y_1722_, 1);
lean_inc_ref(v_expr_1738_);
lean_inc_ref(v_post_1671_);
lean_inc_ref(v_pre_1670_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1670_, v_post_1671_, v_usedLetOnly_1672_, v_skipConstInApp_1673_, v_skipInstances_1669_, v_expr_1738_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
v___y_1739_ = _res.v0;
v___y_1740_ = _res.v1;
}
if (v___y_1740_ == 0)
{
size_t v___x_1741_; size_t v___x_1742_; uint8_t v___x_1743_; 
v___x_1741_ = lean_ptr_addr(v_expr_1738_);
v___x_1742_ = lean_ptr_addr(v___y_1739_);
v___x_1743_ = lean_usize_dec_eq(v___x_1741_, v___x_1742_);
if (v___x_1743_ == 0)
{
lean_object* v___x_1744_; 
lean_inc(v_data_1737_);
lean_dec_ref_known(v___y_1722_, 2);
v___x_1744_ = l_Lean_Expr_mdata___override(v_data_1737_, v___y_1739_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1670_, v_post_1671_, v_usedLetOnly_1672_, v_skipConstInApp_1673_, v_skipInstances_1669_, v___x_1744_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
}
else
{
lean_dec(v___y_1739_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1670_, v_post_1671_, v_usedLetOnly_1672_, v_skipConstInApp_1673_, v_skipInstances_1669_, v___y_1722_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
}
}
else
{
lean_dec_ref_known(v___y_1722_, 2);
lean_dec_ref(v_post_1671_);
lean_dec_ref(v_pre_1670_);
struct lean_results_1 _res = {v___y_1739_, v___y_1740_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_1749_; lean_object* v_idx_1750_; lean_object* v_struct_1751_; lean_object* v___y_1752_; uint8_t v___y_1753_; 
v_typeName_1749_ = lean_ctor_get(v___y_1722_, 0);
v_idx_1750_ = lean_ctor_get(v___y_1722_, 1);
v_struct_1751_ = lean_ctor_get(v___y_1722_, 2);
lean_inc_ref(v_struct_1751_);
lean_inc_ref(v_post_1671_);
lean_inc_ref(v_pre_1670_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1670_, v_post_1671_, v_usedLetOnly_1672_, v_skipConstInApp_1673_, v_skipInstances_1669_, v_struct_1751_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
v___y_1752_ = _res.v0;
v___y_1753_ = _res.v1;
}
if (v___y_1753_ == 0)
{
size_t v___x_1754_; size_t v___x_1755_; uint8_t v___x_1756_; 
v___x_1754_ = lean_ptr_addr(v_struct_1751_);
v___x_1755_ = lean_ptr_addr(v___y_1752_);
v___x_1756_ = lean_usize_dec_eq(v___x_1754_, v___x_1755_);
if (v___x_1756_ == 0)
{
lean_object* v___x_1757_; 
lean_inc(v_idx_1750_);
lean_inc(v_typeName_1749_);
lean_dec_ref_known(v___y_1722_, 3);
v___x_1757_ = l_Lean_Expr_proj___override(v_typeName_1749_, v_idx_1750_, v___y_1752_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1670_, v_post_1671_, v_usedLetOnly_1672_, v_skipConstInApp_1673_, v_skipInstances_1669_, v___x_1757_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
}
else
{
lean_dec(v___y_1752_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1670_, v_post_1671_, v_usedLetOnly_1672_, v_skipConstInApp_1673_, v_skipInstances_1669_, v___y_1722_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
}
}
else
{
lean_dec_ref_known(v___y_1722_, 3);
lean_dec_ref(v_post_1671_);
lean_dec_ref(v_pre_1670_);
struct lean_results_1 _res = {v___y_1752_, v___y_1753_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1670_, v_post_1671_, v_usedLetOnly_1672_, v_skipConstInApp_1673_, v_skipInstances_1669_, v___y_1722_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
}
}
}
}
else
{
lean_object* v_a_1771_; uint8_t v_tag_1772_; 
lean_dec_ref(v_e_1675_);
lean_dec_ref(v_post_1671_);
lean_dec_ref(v_pre_1670_);
v_a_1771_ = lean_ctor_get(v___x_1708_, 0);
lean_inc(v_a_1771_);
lean_dec_ref_known(v___x_1708_, 1);
v_tag_1772_ = 1;
struct lean_results_1 _res = {v_a_1771_, v_tag_1772_};
return _res;
}
}
else
{
uint8_t v_tag_1773_; 
lean_dec_ref(v_e_1675_);
lean_dec_ref(v_post_1671_);
lean_dec_ref(v_pre_1670_);
v_tag_1773_ = 1;
struct lean_results_1 _res = {v___y_1706_, v_tag_1773_};
return _res;
}
v___jp_1682_:
{
if (v_skipInstances_1669_ == 0)
{
size_t v_sz_1686_; size_t v___x_1687_; lean_object* v___y_1688_; uint8_t v___y_1689_; 
v_sz_1686_ = lean_array_size(v___y_1683_);
v___x_1687_ = ((size_t)0ULL);
lean_inc_ref(v_post_1671_);
lean_inc_ref(v_pre_1670_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__10(v_pre_1670_, v_post_1671_, v_usedLetOnly_1672_, v_skipConstInApp_1673_, v_skipInstances_1669_, v_sz_1686_, v___x_1687_, v___y_1683_, v___y_1685_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
v___y_1688_ = _res.v0;
v___y_1689_ = _res.v1;
}
if (v___y_1689_ == 0)
{
lean_object* v___x_1690_; 
v___x_1690_ = l_Lean_mkAppN(v_f_1684_, v___y_1688_);
lean_dec(v___y_1688_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1670_, v_post_1671_, v_usedLetOnly_1672_, v_skipConstInApp_1673_, v_skipInstances_1669_, v___x_1690_, v___y_1685_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
}
else
{
uint8_t v_tag_1693_; 
lean_dec_ref(v_f_1684_);
lean_dec_ref(v_post_1671_);
lean_dec_ref(v_pre_1670_);
v_tag_1693_ = 1;
struct lean_results_1 _res = {v___y_1688_, v_tag_1693_};
return _res;
}
}
else
{
lean_object* v___x_1694_; lean_object* v___y_1695_; uint8_t v___y_1696_; 
v___x_1694_ = lean_array_get_size(v___y_1683_);
lean_inc_ref(v_f_1684_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v_f_1684_, v___x_1694_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
v___y_1695_ = _res.v0;
v___y_1696_ = _res.v1;
}
if (v___y_1696_ == 0)
{
lean_object* v_paramInfo_1697_; lean_object* v___x_1698_; lean_object* v___y_1699_; uint8_t v___y_1700_; 
v_paramInfo_1697_ = lean_ctor_get(v___y_1695_, 0);
lean_inc_ref(v_paramInfo_1697_);
lean_dec(v___y_1695_);
v___x_1698_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_post_1671_);
lean_inc_ref(v_pre_1670_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg(v___x_1694_, v_paramInfo_1697_, v_pre_1670_, v_post_1671_, v_usedLetOnly_1672_, v_skipConstInApp_1673_, v_skipInstances_1669_, v___x_1698_, v___y_1683_, v___y_1685_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
v___y_1699_ = _res.v0;
v___y_1700_ = _res.v1;
}
lean_dec_ref(v_paramInfo_1697_);
if (v___y_1700_ == 0)
{
lean_object* v___x_1701_; 
v___x_1701_ = l_Lean_mkAppN(v_f_1684_, v___y_1699_);
lean_dec(v___y_1699_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1670_, v_post_1671_, v_usedLetOnly_1672_, v_skipConstInApp_1673_, v_skipInstances_1669_, v___x_1701_, v___y_1685_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
}
else
{
uint8_t v_tag_1704_; 
lean_dec_ref(v_f_1684_);
lean_dec_ref(v_post_1671_);
lean_dec_ref(v_pre_1670_);
v_tag_1704_ = 1;
struct lean_results_1 _res = {v___y_1699_, v_tag_1704_};
return _res;
}
}
else
{
uint8_t v_tag_1705_; 
lean_dec_ref(v_f_1684_);
lean_dec_ref(v___y_1683_);
lean_dec_ref(v_post_1671_);
lean_dec_ref(v_pre_1670_);
v_tag_1705_ = 1;
struct lean_results_1 _res = {v___y_1695_, v_tag_1705_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___boxed(lean_object* v_skipInstances_1774_, lean_object* v_pre_1775_, lean_object* v_post_1776_, lean_object* v_usedLetOnly_1777_, lean_object* v_skipConstInApp_1778_, lean_object* v___x_1779_, lean_object* v_e_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_){
_start:
{
uint8_t v_skipInstances_boxed_1787_; uint8_t v_usedLetOnly_boxed_1788_; uint8_t v_skipConstInApp_boxed_1789_; lean_object* v_res_1790_; 
v_skipInstances_boxed_1787_ = lean_unbox(v_skipInstances_1774_);
v_usedLetOnly_boxed_1788_ = lean_unbox(v_usedLetOnly_1777_);
v_skipConstInApp_boxed_1789_ = lean_unbox(v_skipConstInApp_1778_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1(v_skipInstances_boxed_1787_, v_pre_1775_, v_post_1776_, v_usedLetOnly_boxed_1788_, v_skipConstInApp_boxed_1789_, v___x_1779_, v_e_1780_, v___y_1781_, v___y_1782_, v___y_1783_, v___y_1784_, v___y_1785_);
v_res_1790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1790_, 0, _res.v0);
}
lean_dec(v___y_1785_);
lean_dec_ref(v___y_1784_);
lean_dec(v___y_1783_);
lean_dec_ref(v___y_1782_);
lean_dec(v___y_1781_);
return v_res_1790_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(lean_object* v_pre_1791_, lean_object* v_post_1792_, uint8_t v_usedLetOnly_1793_, uint8_t v_skipConstInApp_1794_, uint8_t v_skipInstances_1795_, lean_object* v_e_1796_, lean_object* v_a_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_){
_start:
{
lean_object* v___x_1803_; lean_object* v___y_1804_; uint8_t v___y_1805_; 
lean_inc(v_a_1797_);
v___x_1803_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1803_, 0, lean_box(0));
lean_closure_set(v___x_1803_, 1, lean_box(0));
lean_closure_set(v___x_1803_, 2, v_a_1797_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0(lean_box(0), v___x_1803_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_);
v___y_1804_ = _res.v0;
v___y_1805_ = _res.v1;
}
if (v___y_1805_ == 0)
{
lean_object* v___x_1806_; 
v___x_1806_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg(v___y_1804_, v_e_1796_);
lean_dec(v___y_1804_);
if (!lean_is_scalar(v___x_1806_))
{
lean_object* v_val_1819_; uint8_t v_tag_1820_; 
lean_dec_ref(v_e_1796_);
lean_dec_ref(v_post_1792_);
lean_dec_ref(v_pre_1791_);
v_val_1819_ = lean_ctor_get(v___x_1806_, 0);
lean_inc(v_val_1819_);
lean_dec_ref_known(v___x_1806_, 1);
v_tag_1820_ = 0;
struct lean_results_1 _res = {v_val_1819_, v_tag_1820_};
return _res;
}
else
{
lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___f_1811_; lean_object* v___y_1812_; uint8_t v___y_1813_; 
v___x_1807_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___closed__0));
v___x_1808_ = lean_box(v_skipInstances_1795_);
v___x_1809_ = lean_box(v_usedLetOnly_1793_);
v___x_1810_ = lean_box(v_skipConstInApp_1794_);
lean_inc_ref(v_e_1796_);
v___f_1811_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___boxed), 13, 7);
lean_closure_set(v___f_1811_, 0, v___x_1808_);
lean_closure_set(v___f_1811_, 1, v_pre_1791_);
lean_closure_set(v___f_1811_, 2, v_post_1792_);
lean_closure_set(v___f_1811_, 3, v___x_1809_);
lean_closure_set(v___f_1811_, 4, v___x_1810_);
lean_closure_set(v___f_1811_, 5, v___x_1807_);
lean_closure_set(v___f_1811_, 6, v_e_1796_);
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg(v___f_1811_, v_a_1797_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_);
v___y_1812_ = _res.v0;
v___y_1813_ = _res.v1;
}
if (v___y_1813_ == 0)
{
lean_object* v___f_1814_; lean_object* v___y_1815_; uint8_t v___y_1816_; 
lean_inc(v___y_1812_);
lean_inc(v_a_1797_);
v___f_1814_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__2___boxed), 4, 3);
lean_closure_set(v___f_1814_, 0, v_a_1797_);
lean_closure_set(v___f_1814_, 1, v_e_1796_);
lean_closure_set(v___f_1814_, 2, v___y_1812_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0(lean_box(0), v___f_1814_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_);
v___y_1815_ = _res.v0;
v___y_1816_ = _res.v1;
}
if (v___y_1816_ == 0)
{
uint8_t v_tag_1817_; 
lean_dec(v___y_1815_);
v_tag_1817_ = 0;
struct lean_results_1 _res = {v___y_1812_, v_tag_1817_};
return _res;
}
else
{
uint8_t v_tag_1818_; 
lean_dec(v___y_1812_);
v_tag_1818_ = 1;
struct lean_results_1 _res = {v___y_1815_, v_tag_1818_};
return _res;
}
}
else
{
lean_dec_ref(v_e_1796_);
struct lean_results_1 _res = {v___y_1812_, v___y_1813_};
return _res;
}
}
}
else
{
uint8_t v_tag_1821_; 
lean_dec_ref(v_e_1796_);
lean_dec_ref(v_post_1792_);
lean_dec_ref(v_pre_1791_);
v_tag_1821_ = 1;
struct lean_results_1 _res = {v___y_1804_, v_tag_1821_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13(lean_object* v_pre_1822_, lean_object* v_post_1823_, uint8_t v_usedLetOnly_1824_, uint8_t v_skipConstInApp_1825_, uint8_t v_skipInstances_1826_, lean_object* v_fvars_1827_, lean_object* v_e_1828_, lean_object* v_a_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_){
_start:
{
if (lean_ptr_tag(v_e_1828_) == 7)
{
lean_object* v_binderName_1835_; lean_object* v_binderType_1836_; lean_object* v_body_1837_; uint8_t v_binderInfo_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___f_1842_; lean_object* v___x_1843_; lean_object* v___y_1844_; uint8_t v___y_1845_; 
v_binderName_1835_ = lean_ctor_get(v_e_1828_, 0);
lean_inc(v_binderName_1835_);
v_binderType_1836_ = lean_ctor_get(v_e_1828_, 1);
lean_inc_ref(v_binderType_1836_);
v_body_1837_ = lean_ctor_get(v_e_1828_, 2);
lean_inc_ref(v_body_1837_);
v_binderInfo_1838_ = lean_ctor_get_uint8(v_e_1828_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1828_, 3);
v___x_1839_ = lean_box(v_usedLetOnly_1824_);
v___x_1840_ = lean_box(v_skipConstInApp_1825_);
v___x_1841_ = lean_box(v_skipInstances_1826_);
lean_inc_ref(v_post_1823_);
lean_inc_ref(v_pre_1822_);
lean_inc_ref(v_fvars_1827_);
v___f_1842_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___lam__0___boxed), 14, 7);
lean_closure_set(v___f_1842_, 0, v_fvars_1827_);
lean_closure_set(v___f_1842_, 1, v_pre_1822_);
lean_closure_set(v___f_1842_, 2, v_post_1823_);
lean_closure_set(v___f_1842_, 3, v___x_1839_);
lean_closure_set(v___f_1842_, 4, v___x_1840_);
lean_closure_set(v___f_1842_, 5, v___x_1841_);
lean_closure_set(v___f_1842_, 6, v_body_1837_);
v___x_1843_ = lean_expr_instantiate_rev(v_binderType_1836_, v_fvars_1827_);
lean_dec_ref(v_fvars_1827_);
lean_dec_ref(v_binderType_1836_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1822_, v_post_1823_, v_usedLetOnly_1824_, v_skipConstInApp_1825_, v_skipInstances_1826_, v___x_1843_, v_a_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
v___y_1844_ = _res.v0;
v___y_1845_ = _res.v1;
}
if (v___y_1845_ == 0)
{
uint8_t v___x_1846_; 
v___x_1846_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(v_binderName_1835_, v_binderInfo_1838_, v___y_1844_, v___f_1842_, v___x_1846_, v_a_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
}
else
{
lean_dec_ref(v___f_1842_);
lean_dec(v_binderName_1835_);
struct lean_results_1 _res = {v___y_1844_, v___y_1845_};
return _res;
}
}
else
{
lean_object* v___x_1849_; lean_object* v___y_1850_; uint8_t v___y_1851_; 
v___x_1849_ = lean_expr_instantiate_rev(v_e_1828_, v_fvars_1827_);
lean_dec_ref(v_e_1828_);
lean_inc_ref(v_post_1823_);
lean_inc_ref(v_pre_1822_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1822_, v_post_1823_, v_usedLetOnly_1824_, v_skipConstInApp_1825_, v_skipInstances_1826_, v___x_1849_, v_a_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
v___y_1850_ = _res.v0;
v___y_1851_ = _res.v1;
}
if (v___y_1851_ == 0)
{
uint8_t v___x_1852_; uint8_t v___x_1853_; uint8_t v___x_1854_; lean_object* v___y_1855_; uint8_t v___y_1856_; 
v___x_1852_ = 0;
v___x_1853_ = 1;
v___x_1854_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_fvars_1827_, v___y_1850_, v___x_1852_, v_usedLetOnly_1824_, v___x_1853_, v___x_1854_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
v___y_1855_ = _res.v0;
v___y_1856_ = _res.v1;
}
lean_dec_ref(v_fvars_1827_);
if (v___y_1856_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1822_, v_post_1823_, v_usedLetOnly_1824_, v_skipConstInApp_1825_, v_skipInstances_1826_, v___y_1855_, v_a_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
}
else
{
lean_dec_ref(v_post_1823_);
lean_dec_ref(v_pre_1822_);
struct lean_results_1 _res = {v___y_1855_, v___y_1856_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_1827_);
lean_dec_ref(v_post_1823_);
lean_dec_ref(v_pre_1822_);
struct lean_results_1 _res = {v___y_1850_, v___y_1851_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___lam__0(lean_object* v_fvars_1859_, lean_object* v_pre_1860_, lean_object* v_post_1861_, uint8_t v_usedLetOnly_1862_, uint8_t v_skipConstInApp_1863_, uint8_t v_skipInstances_1864_, lean_object* v_body_1865_, lean_object* v_x_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_){
_start:
{
lean_object* v___x_1873_; 
v___x_1873_ = lean_array_push(v_fvars_1859_, v_x_1866_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13(v_pre_1860_, v_post_1861_, v_usedLetOnly_1862_, v_skipConstInApp_1863_, v_skipInstances_1864_, v___x_1873_, v_body_1865_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11___boxed(lean_object* v_pre_1876_, lean_object* v_post_1877_, lean_object* v_usedLetOnly_1878_, lean_object* v_skipConstInApp_1879_, lean_object* v_skipInstances_1880_, lean_object* v_e_1881_, lean_object* v_a_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_){
_start:
{
uint8_t v_usedLetOnly_boxed_1888_; uint8_t v_skipConstInApp_boxed_1889_; uint8_t v_skipInstances_boxed_1890_; lean_object* v_res_1891_; 
v_usedLetOnly_boxed_1888_ = lean_unbox(v_usedLetOnly_1878_);
v_skipConstInApp_boxed_1889_ = lean_unbox(v_skipConstInApp_1879_);
v_skipInstances_boxed_1890_ = lean_unbox(v_skipInstances_1880_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1876_, v_post_1877_, v_usedLetOnly_boxed_1888_, v_skipConstInApp_boxed_1889_, v_skipInstances_boxed_1890_, v_e_1881_, v_a_1882_, v___y_1883_, v___y_1884_, v___y_1885_, v___y_1886_);
v_res_1891_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1891_, 0, _res.v0);
}
lean_dec(v___y_1886_);
lean_dec_ref(v___y_1885_);
lean_dec(v___y_1884_);
lean_dec_ref(v___y_1883_);
lean_dec(v_a_1882_);
return v_res_1891_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__10___boxed(lean_object* v_pre_1892_, lean_object* v_post_1893_, lean_object* v_usedLetOnly_1894_, lean_object* v_skipConstInApp_1895_, lean_object* v_skipInstances_1896_, lean_object* v_sz_1897_, lean_object* v_i_1898_, lean_object* v_bs_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_){
_start:
{
uint8_t v_usedLetOnly_boxed_1906_; uint8_t v_skipConstInApp_boxed_1907_; uint8_t v_skipInstances_boxed_1908_; size_t v_sz_boxed_1909_; size_t v_i_boxed_1910_; lean_object* v_res_1911_; 
v_usedLetOnly_boxed_1906_ = lean_unbox(v_usedLetOnly_1894_);
v_skipConstInApp_boxed_1907_ = lean_unbox(v_skipConstInApp_1895_);
v_skipInstances_boxed_1908_ = lean_unbox(v_skipInstances_1896_);
v_sz_boxed_1909_ = lean_unbox_usize(v_sz_1897_);
lean_dec(v_sz_1897_);
v_i_boxed_1910_ = lean_unbox_usize(v_i_1898_);
lean_dec(v_i_1898_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__10(v_pre_1892_, v_post_1893_, v_usedLetOnly_boxed_1906_, v_skipConstInApp_boxed_1907_, v_skipInstances_boxed_1908_, v_sz_boxed_1909_, v_i_boxed_1910_, v_bs_1899_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_);
v_res_1911_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1911_, 0, _res.v0);
}
lean_dec(v___y_1904_);
lean_dec_ref(v___y_1903_);
lean_dec(v___y_1902_);
lean_dec_ref(v___y_1901_);
lean_dec(v___y_1900_);
return v_res_1911_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___boxed(lean_object* v_pre_1912_, lean_object* v_post_1913_, lean_object* v_usedLetOnly_1914_, lean_object* v_skipConstInApp_1915_, lean_object* v_skipInstances_1916_, lean_object* v_e_1917_, lean_object* v_a_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_){
_start:
{
uint8_t v_usedLetOnly_boxed_1924_; uint8_t v_skipConstInApp_boxed_1925_; uint8_t v_skipInstances_boxed_1926_; lean_object* v_res_1927_; 
v_usedLetOnly_boxed_1924_ = lean_unbox(v_usedLetOnly_1914_);
v_skipConstInApp_boxed_1925_ = lean_unbox(v_skipConstInApp_1915_);
v_skipInstances_boxed_1926_ = lean_unbox(v_skipInstances_1916_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1912_, v_post_1913_, v_usedLetOnly_boxed_1924_, v_skipConstInApp_boxed_1925_, v_skipInstances_boxed_1926_, v_e_1917_, v_a_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_);
v_res_1927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1927_, 0, _res.v0);
}
lean_dec(v___y_1922_);
lean_dec_ref(v___y_1921_);
lean_dec(v___y_1920_);
lean_dec_ref(v___y_1919_);
lean_dec(v_a_1918_);
return v_res_1927_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___boxed(lean_object* v_pre_1928_, lean_object* v_post_1929_, lean_object* v_usedLetOnly_1930_, lean_object* v_skipConstInApp_1931_, lean_object* v_skipInstances_1932_, lean_object* v_fvars_1933_, lean_object* v_e_1934_, lean_object* v_a_1935_, lean_object* v___y_1936_, lean_object* v___y_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_){
_start:
{
uint8_t v_usedLetOnly_boxed_1941_; uint8_t v_skipConstInApp_boxed_1942_; uint8_t v_skipInstances_boxed_1943_; lean_object* v_res_1944_; 
v_usedLetOnly_boxed_1941_ = lean_unbox(v_usedLetOnly_1930_);
v_skipConstInApp_boxed_1942_ = lean_unbox(v_skipConstInApp_1931_);
v_skipInstances_boxed_1943_ = lean_unbox(v_skipInstances_1932_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13(v_pre_1928_, v_post_1929_, v_usedLetOnly_boxed_1941_, v_skipConstInApp_boxed_1942_, v_skipInstances_boxed_1943_, v_fvars_1933_, v_e_1934_, v_a_1935_, v___y_1936_, v___y_1937_, v___y_1938_, v___y_1939_);
v_res_1944_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1944_, 0, _res.v0);
}
lean_dec(v___y_1939_);
lean_dec_ref(v___y_1938_);
lean_dec(v___y_1937_);
lean_dec_ref(v___y_1936_);
lean_dec(v_a_1935_);
return v_res_1944_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___boxed(lean_object* v_pre_1945_, lean_object* v_post_1946_, lean_object* v_usedLetOnly_1947_, lean_object* v_skipConstInApp_1948_, lean_object* v_skipInstances_1949_, lean_object* v_fvars_1950_, lean_object* v_e_1951_, lean_object* v_a_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_){
_start:
{
uint8_t v_usedLetOnly_boxed_1958_; uint8_t v_skipConstInApp_boxed_1959_; uint8_t v_skipInstances_boxed_1960_; lean_object* v_res_1961_; 
v_usedLetOnly_boxed_1958_ = lean_unbox(v_usedLetOnly_1947_);
v_skipConstInApp_boxed_1959_ = lean_unbox(v_skipConstInApp_1948_);
v_skipInstances_boxed_1960_ = lean_unbox(v_skipInstances_1949_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14(v_pre_1945_, v_post_1946_, v_usedLetOnly_boxed_1958_, v_skipConstInApp_boxed_1959_, v_skipInstances_boxed_1960_, v_fvars_1950_, v_e_1951_, v_a_1952_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_);
v_res_1961_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1961_, 0, _res.v0);
}
lean_dec(v___y_1956_);
lean_dec_ref(v___y_1955_);
lean_dec(v___y_1954_);
lean_dec_ref(v___y_1953_);
lean_dec(v_a_1952_);
return v_res_1961_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___boxed(lean_object* v_pre_1962_, lean_object* v_post_1963_, lean_object* v_usedLetOnly_1964_, lean_object* v_skipConstInApp_1965_, lean_object* v_skipInstances_1966_, lean_object* v_fvars_1967_, lean_object* v_e_1968_, lean_object* v_a_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_){
_start:
{
uint8_t v_usedLetOnly_boxed_1975_; uint8_t v_skipConstInApp_boxed_1976_; uint8_t v_skipInstances_boxed_1977_; lean_object* v_res_1978_; 
v_usedLetOnly_boxed_1975_ = lean_unbox(v_usedLetOnly_1964_);
v_skipConstInApp_boxed_1976_ = lean_unbox(v_skipConstInApp_1965_);
v_skipInstances_boxed_1977_ = lean_unbox(v_skipInstances_1966_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15(v_pre_1962_, v_post_1963_, v_usedLetOnly_boxed_1975_, v_skipConstInApp_boxed_1976_, v_skipInstances_boxed_1977_, v_fvars_1967_, v_e_1968_, v_a_1969_, v___y_1970_, v___y_1971_, v___y_1972_, v___y_1973_);
v_res_1978_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1978_, 0, _res.v0);
}
lean_dec(v___y_1973_);
lean_dec_ref(v___y_1972_);
lean_dec(v___y_1971_);
lean_dec_ref(v___y_1970_);
lean_dec(v_a_1969_);
return v_res_1978_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___boxed(lean_object* v_upperBound_1979_, lean_object* v___x_1980_, lean_object* v_pre_1981_, lean_object* v_post_1982_, lean_object* v_usedLetOnly_1983_, lean_object* v_skipConstInApp_1984_, lean_object* v_skipInstances_1985_, lean_object* v_a_1986_, lean_object* v_b_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_){
_start:
{
uint8_t v_usedLetOnly_boxed_1994_; uint8_t v_skipConstInApp_boxed_1995_; uint8_t v_skipInstances_boxed_1996_; lean_object* v_res_1997_; 
v_usedLetOnly_boxed_1994_ = lean_unbox(v_usedLetOnly_1983_);
v_skipConstInApp_boxed_1995_ = lean_unbox(v_skipConstInApp_1984_);
v_skipInstances_boxed_1996_ = lean_unbox(v_skipInstances_1985_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg(v_upperBound_1979_, v___x_1980_, v_pre_1981_, v_post_1982_, v_usedLetOnly_boxed_1994_, v_skipConstInApp_boxed_1995_, v_skipInstances_boxed_1996_, v_a_1986_, v_b_1987_, v___y_1988_, v___y_1989_, v___y_1990_, v___y_1991_, v___y_1992_);
v_res_1997_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1997_, 0, _res.v0);
}
lean_dec(v___y_1992_);
lean_dec_ref(v___y_1991_);
lean_dec(v___y_1990_);
lean_dec_ref(v___y_1989_);
lean_dec(v___y_1988_);
lean_dec_ref(v___x_1980_);
lean_dec(v_upperBound_1979_);
return v_res_1997_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___closed__0(void){
_start:
{
lean_object* v___x_1998_; lean_object* v___x_1999_; 
v___x_1998_ = lean_obj_once(&l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2, &l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2_once, _init_l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2);
v___x_1999_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1999_, 0, lean_box(0));
lean_closure_set(v___x_1999_, 1, lean_box(0));
lean_closure_set(v___x_1999_, 2, v___x_1998_);
return v___x_1999_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7(lean_object* v_input_2000_, lean_object* v_pre_2001_, lean_object* v_post_2002_, uint8_t v_usedLetOnly_2003_, uint8_t v_skipConstInApp_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_){
_start:
{
uint8_t v___x_2010_; lean_object* v___x_2011_; lean_object* v___y_2012_; uint8_t v___y_2013_; lean_object* v___y_2014_; uint8_t v___y_2015_; 
v___x_2010_ = 0;
v___x_2011_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___closed__0, &l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___closed__0_once, _init_l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___closed__0);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0(lean_box(0), v___x_2011_, v___y_2005_, v___y_2006_, v___y_2007_, v___y_2008_);
v___y_2012_ = _res.v0;
v___y_2013_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_2001_, v_post_2002_, v_usedLetOnly_2003_, v_skipConstInApp_2004_, v___x_2010_, v_input_2000_, v___y_2012_, v___y_2005_, v___y_2006_, v___y_2007_, v___y_2008_);
v___y_2014_ = _res.v0;
v___y_2015_ = _res.v1;
}
if (v___y_2015_ == 0)
{
lean_object* v___x_2016_; lean_object* v___y_2017_; uint8_t v___y_2018_; uint8_t v_tag_2019_; 
v___x_2016_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2016_, 0, lean_box(0));
lean_closure_set(v___x_2016_, 1, lean_box(0));
lean_closure_set(v___x_2016_, 2, v___y_2012_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0(lean_box(0), v___x_2016_, v___y_2005_, v___y_2006_, v___y_2007_, v___y_2008_);
v___y_2017_ = _res.v0;
v___y_2018_ = _res.v1;
}
lean_dec(v___y_2017_);
v_tag_2019_ = 0;
struct lean_results_1 _res = {v___y_2014_, v_tag_2019_};
return _res;
}
else
{
lean_dec(v___y_2012_);
struct lean_results_1 _res = {v___y_2014_, v___y_2015_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___boxed(lean_object* v_input_2020_, lean_object* v_pre_2021_, lean_object* v_post_2022_, lean_object* v_usedLetOnly_2023_, lean_object* v_skipConstInApp_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_){
_start:
{
uint8_t v_usedLetOnly_boxed_2030_; uint8_t v_skipConstInApp_boxed_2031_; lean_object* v_res_2032_; 
v_usedLetOnly_boxed_2030_ = lean_unbox(v_usedLetOnly_2023_);
v_skipConstInApp_boxed_2031_ = lean_unbox(v_skipConstInApp_2024_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7(v_input_2020_, v_pre_2021_, v_post_2022_, v_usedLetOnly_boxed_2030_, v_skipConstInApp_boxed_2031_, v___y_2025_, v___y_2026_, v___y_2027_, v___y_2028_);
v_res_2032_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2032_, 0, _res.v0);
}
lean_dec(v___y_2028_);
lean_dec_ref(v___y_2027_);
lean_dec(v___y_2026_);
lean_dec_ref(v___y_2025_);
return v_res_2032_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Elab_getFixedParamsInfo_spec__3(lean_object* v___x_2033_, lean_object* v_as_2034_, lean_object* v_j_2035_){
_start:
{
lean_object* v___x_2036_; uint8_t v___x_2037_; 
v___x_2036_ = lean_array_get_size(v_as_2034_);
v___x_2037_ = lean_nat_dec_lt(v_j_2035_, v___x_2036_);
if (v___x_2037_ == 0)
{
lean_object* v___x_2038_; 
lean_dec(v_j_2035_);
v___x_2038_ = lean_box(0);
return v___x_2038_;
}
else
{
lean_object* v___x_2039_; lean_object* v_declName_2040_; uint8_t v___x_2041_; 
v___x_2039_ = lean_array_fget_borrowed(v_as_2034_, v_j_2035_);
v_declName_2040_ = lean_ctor_get(v___x_2039_, 3);
v___x_2041_ = lean_name_eq(v_declName_2040_, v___x_2033_);
if (v___x_2041_ == 0)
{
lean_object* v___x_2042_; lean_object* v___x_2043_; 
v___x_2042_ = lean_unsigned_to_nat(1u);
v___x_2043_ = lean_nat_add(v_j_2035_, v___x_2042_);
lean_dec(v_j_2035_);
v_j_2035_ = v___x_2043_;
goto _start;
}
else
{
lean_object* v___x_2045_; 
v___x_2045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2045_, 0, v_j_2035_);
return v___x_2045_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Elab_getFixedParamsInfo_spec__3___boxed(lean_object* v___x_2046_, lean_object* v_as_2047_, lean_object* v_j_2048_){
_start:
{
lean_object* v_res_2049_; 
v_res_2049_ = l_Array_findIdx_x3f_loop___at___00Lean_Elab_getFixedParamsInfo_spec__3(v___x_2046_, v_as_2047_, v_j_2048_);
lean_dec_ref(v_as_2047_);
lean_dec(v___x_2046_);
return v_res_2049_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2_spec__2(lean_object* v_msgData_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_){
_start:
{
lean_object* v___x_2056_; lean_object* v_env_2057_; uint8_t v___x_2058_; lean_object* v_env_2059_; lean_object* v___x_2060_; lean_object* v_toCold_2061_; lean_object* v_mctx_2062_; lean_object* v_lctx_2063_; lean_object* v_options_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; uint8_t v_tag_2067_; 
v___x_2056_ = lean_st_ref_get(v___y_2054_);
v_env_2057_ = lean_ctor_get(v___x_2056_, 0);
lean_inc_ref(v_env_2057_);
lean_dec(v___x_2056_);
v___x_2058_ = 0;
v_env_2059_ = l_Lean_Environment_setRecordingDeps(v_env_2057_, v___x_2058_);
v___x_2060_ = lean_st_ref_get(v___y_2052_);
v_toCold_2061_ = lean_ctor_get(v___y_2053_, 0);
v_mctx_2062_ = lean_ctor_get(v___x_2060_, 0);
lean_inc_ref(v_mctx_2062_);
lean_dec(v___x_2060_);
v_lctx_2063_ = lean_ctor_get(v___y_2051_, 2);
v_options_2064_ = lean_ctor_get(v_toCold_2061_, 2);
lean_inc_ref(v_options_2064_);
lean_inc_ref(v_lctx_2063_);
v___x_2065_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2065_, 0, v_env_2059_);
lean_ctor_set(v___x_2065_, 1, v_mctx_2062_);
lean_ctor_set(v___x_2065_, 2, v_lctx_2063_);
lean_ctor_set(v___x_2065_, 3, v_options_2064_);
v___x_2066_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2066_, 0, v___x_2065_);
lean_ctor_set(v___x_2066_, 1, v_msgData_2050_);
v_tag_2067_ = 0;
struct lean_results_1 _res = {v___x_2066_, v_tag_2067_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2_spec__2___boxed(lean_object* v_msgData_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_){
_start:
{
lean_object* v_res_2074_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2_spec__2(v_msgData_2068_, v___y_2069_, v___y_2070_, v___y_2071_, v___y_2072_);
v_res_2074_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2074_, 0, _res.v0);
}
lean_dec(v___y_2072_);
lean_dec_ref(v___y_2071_);
lean_dec(v___y_2070_);
lean_dec_ref(v___y_2069_);
return v_res_2074_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(lean_object* v_cls_2078_, lean_object* v_msg_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_){
_start:
{
lean_object* v_ref_2085_; lean_object* v___y_2086_; uint8_t v___y_2087_; lean_object* v___x_2088_; lean_object* v_traceState_2089_; lean_object* v_env_2090_; lean_object* v_nextMacroScope_2091_; lean_object* v_ngen_2092_; lean_object* v_auxDeclNGen_2093_; lean_object* v_cache_2094_; lean_object* v_recordedDeps_2095_; lean_object* v_messages_2096_; lean_object* v_infoState_2097_; lean_object* v_snapshotTasks_2098_; lean_object* v___x_2100_; uint8_t v_isShared_2101_; uint8_t v_isSharedCheck_2126_; 
v_ref_2085_ = lean_ctor_get(v___y_2082_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2_spec__2(v_msg_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_);
v___y_2086_ = _res.v0;
v___y_2087_ = _res.v1;
}
v___x_2088_ = lean_st_ref_take(v___y_2083_);
v_traceState_2089_ = lean_ctor_get(v___x_2088_, 4);
v_env_2090_ = lean_ctor_get(v___x_2088_, 0);
v_nextMacroScope_2091_ = lean_ctor_get(v___x_2088_, 1);
v_ngen_2092_ = lean_ctor_get(v___x_2088_, 2);
v_auxDeclNGen_2093_ = lean_ctor_get(v___x_2088_, 3);
v_cache_2094_ = lean_ctor_get(v___x_2088_, 5);
v_recordedDeps_2095_ = lean_ctor_get(v___x_2088_, 6);
v_messages_2096_ = lean_ctor_get(v___x_2088_, 7);
v_infoState_2097_ = lean_ctor_get(v___x_2088_, 8);
v_snapshotTasks_2098_ = lean_ctor_get(v___x_2088_, 9);
v_isSharedCheck_2126_ = !lean_is_exclusive(v___x_2088_);
if (v_isSharedCheck_2126_ == 0)
{
v___x_2100_ = v___x_2088_;
v_isShared_2101_ = v_isSharedCheck_2126_;
goto v_resetjp_2099_;
}
else
{
lean_inc(v_snapshotTasks_2098_);
lean_inc(v_infoState_2097_);
lean_inc(v_messages_2096_);
lean_inc(v_recordedDeps_2095_);
lean_inc(v_cache_2094_);
lean_inc(v_traceState_2089_);
lean_inc(v_auxDeclNGen_2093_);
lean_inc(v_ngen_2092_);
lean_inc(v_nextMacroScope_2091_);
lean_inc(v_env_2090_);
lean_dec(v___x_2088_);
v___x_2100_ = lean_box(0);
v_isShared_2101_ = v_isSharedCheck_2126_;
goto v_resetjp_2099_;
}
v_resetjp_2099_:
{
uint64_t v_tid_2102_; lean_object* v_traces_2103_; lean_object* v___x_2105_; uint8_t v_isShared_2106_; uint8_t v_isSharedCheck_2125_; 
v_tid_2102_ = lean_ctor_get_uint64(v_traceState_2089_, sizeof(void*)*1);
v_traces_2103_ = lean_ctor_get(v_traceState_2089_, 0);
v_isSharedCheck_2125_ = !lean_is_exclusive(v_traceState_2089_);
if (v_isSharedCheck_2125_ == 0)
{
v___x_2105_ = v_traceState_2089_;
v_isShared_2106_ = v_isSharedCheck_2125_;
goto v_resetjp_2104_;
}
else
{
lean_inc(v_traces_2103_);
lean_dec(v_traceState_2089_);
v___x_2105_ = lean_box(0);
v_isShared_2106_ = v_isSharedCheck_2125_;
goto v_resetjp_2104_;
}
v_resetjp_2104_:
{
lean_object* v___x_2107_; lean_object* v___x_2108_; double v___x_2109_; uint8_t v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2118_; 
v___x_2107_ = lean_box(0);
v___x_2108_ = lean_box(0);
v___x_2109_ = lean_float_of_bits(0ULL);
v___x_2110_ = 0;
v___x_2111_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__0));
v___x_2112_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2112_, 0, v_cls_2078_);
lean_ctor_set(v___x_2112_, 1, v___x_2108_);
lean_ctor_set(v___x_2112_, 2, v___x_2111_);
lean_ctor_set_float(v___x_2112_, sizeof(void*)*3, v___x_2109_);
lean_ctor_set_float(v___x_2112_, sizeof(void*)*3 + 8, v___x_2109_);
lean_ctor_set_uint8(v___x_2112_, sizeof(void*)*3 + 16, v___x_2110_);
v___x_2113_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__1));
v___x_2114_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2114_, 0, v___x_2112_);
lean_ctor_set(v___x_2114_, 1, v___y_2086_);
lean_ctor_set(v___x_2114_, 2, v___x_2113_);
lean_inc(v_ref_2085_);
v___x_2115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2115_, 0, v_ref_2085_);
lean_ctor_set(v___x_2115_, 1, v___x_2114_);
v___x_2116_ = l_Lean_PersistentArray_push___redArg(v_traces_2103_, v___x_2115_);
if (v_isShared_2106_ == 0)
{
lean_ctor_set(v___x_2105_, 0, v___x_2116_);
v___x_2118_ = v___x_2105_;
goto v_reusejp_2117_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v___x_2116_);
lean_ctor_set_uint64(v_reuseFailAlloc_2124_, sizeof(void*)*1, v_tid_2102_);
v___x_2118_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2117_;
}
v_reusejp_2117_:
{
lean_object* v___x_2120_; 
if (v_isShared_2101_ == 0)
{
lean_ctor_set(v___x_2100_, 4, v___x_2118_);
v___x_2120_ = v___x_2100_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2123_; 
v_reuseFailAlloc_2123_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2123_, 0, v_env_2090_);
lean_ctor_set(v_reuseFailAlloc_2123_, 1, v_nextMacroScope_2091_);
lean_ctor_set(v_reuseFailAlloc_2123_, 2, v_ngen_2092_);
lean_ctor_set(v_reuseFailAlloc_2123_, 3, v_auxDeclNGen_2093_);
lean_ctor_set(v_reuseFailAlloc_2123_, 4, v___x_2118_);
lean_ctor_set(v_reuseFailAlloc_2123_, 5, v_cache_2094_);
lean_ctor_set(v_reuseFailAlloc_2123_, 6, v_recordedDeps_2095_);
lean_ctor_set(v_reuseFailAlloc_2123_, 7, v_messages_2096_);
lean_ctor_set(v_reuseFailAlloc_2123_, 8, v_infoState_2097_);
lean_ctor_set(v_reuseFailAlloc_2123_, 9, v_snapshotTasks_2098_);
v___x_2120_ = v_reuseFailAlloc_2123_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
lean_object* v___x_2121_; uint8_t v_tag_2122_; 
v___x_2121_ = lean_st_ref_put(v___y_2083_, v___x_2120_);
v_tag_2122_ = 0;
struct lean_results_1 _res = {v___x_2107_, v_tag_2122_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___boxed(lean_object* v_cls_2127_, lean_object* v_msg_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_){
_start:
{
lean_object* v_res_2134_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(v_cls_2127_, v_msg_2128_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_);
v_res_2134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2134_, 0, _res.v0);
}
lean_dec(v___y_2132_);
lean_dec_ref(v___y_2131_);
lean_dec(v___y_2130_);
lean_dec_ref(v___y_2129_);
return v_res_2134_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0(lean_object* v_val_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_){
_start:
{
lean_object* v___x_2141_; uint8_t v_tag_2142_; 
v___x_2141_ = lean_st_ref_get(v_val_2135_);
v_tag_2142_ = 0;
struct lean_results_1 _res = {v___x_2141_, v_tag_2142_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0___boxed(lean_object* v_val_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_){
_start:
{
lean_object* v_res_2149_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0(v_val_2143_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
v_res_2149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2149_, 0, _res.v0);
}
lean_dec(v___y_2147_);
lean_dec_ref(v___y_2146_);
lean_dec(v___y_2145_);
lean_dec_ref(v___y_2144_);
lean_dec(v_val_2143_);
return v_res_2149_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(lean_object* v_val_2150_, lean_object* v_val_2151_, lean_object* v_a_2152_, lean_object* v___x_2153_, lean_object* v_____r_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_){
_start:
{
lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; uint8_t v_tag_2164_; 
v___x_2160_ = lean_st_ref_take(v_val_2150_);
v___x_2161_ = l_Lean_Elab_FixedParams_Info_setVarying(v_val_2151_, v_a_2152_, v___x_2160_);
v___x_2162_ = lean_st_ref_put(v_val_2150_, v___x_2161_);
v___x_2163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2163_, 0, v___x_2153_);
v_tag_2164_ = 0;
struct lean_results_1 _res = {v___x_2163_, v_tag_2164_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1___boxed(lean_object* v_val_2165_, lean_object* v_val_2166_, lean_object* v_a_2167_, lean_object* v___x_2168_, lean_object* v_____r_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_){
_start:
{
lean_object* v_res_2175_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2165_, v_val_2166_, v_a_2167_, v___x_2168_, v_____r_2169_, v___y_2170_, v___y_2171_, v___y_2172_, v___y_2173_);
v_res_2175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2175_, 0, _res.v0);
}
lean_dec(v___y_2173_);
lean_dec_ref(v___y_2172_);
lean_dec(v___y_2171_);
lean_dec_ref(v___y_2170_);
lean_dec(v_val_2166_);
lean_dec(v_val_2165_);
return v_res_2175_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg(lean_object* v_val_2176_, lean_object* v_val_2177_, lean_object* v_next_2178_, lean_object* v_next_2179_, lean_object* v___x_2180_, lean_object* v___x_2181_, lean_object* v_upperBound_2182_, lean_object* v_params_2183_, lean_object* v___x_2184_, lean_object* v_a_2185_, uint8_t v_b_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_){
_start:
{
uint8_t v_a_2193_; uint8_t v___x_2198_; 
v___x_2198_ = lean_nat_dec_lt(v_a_2185_, v_upperBound_2182_);
if (v___x_2198_ == 0)
{
uint8_t v_tag_2199_; lean_object* v___x_2200_; 
lean_dec(v_a_2185_);
lean_dec_ref(v___x_2184_);
lean_dec(v_next_2178_);
v_tag_2199_ = 0;
v___x_2200_ = lean_box(v_b_2186_);
struct lean_results_1 _res = {v___x_2200_, v_tag_2199_};
return _res;
}
else
{
uint8_t v___x_2201_; lean_object* v___y_2203_; lean_object* v___x_2211_; uint8_t v___x_2212_; 
v___x_2201_ = lean_nat_dec_eq(v___x_2180_, v___x_2181_);
v___x_2211_ = lean_st_ref_get(v_val_2176_);
v___x_2212_ = l_Lean_Elab_FixedParams_Info_mayBeFixed(v_next_2179_, v_a_2185_, v___x_2211_);
lean_dec(v___x_2211_);
if (v___x_2212_ == 0)
{
v_a_2193_ = v_b_2186_;
goto v___jp_2192_;
}
else
{
lean_object* v___x_2213_; uint8_t v_foApprox_2214_; uint8_t v_ctxApprox_2215_; uint8_t v_quasiPatternApprox_2216_; uint8_t v_constApprox_2217_; uint8_t v_isDefEqStuckEx_2218_; uint8_t v_unificationHints_2219_; uint8_t v_assignSyntheticOpaque_2220_; uint8_t v_offsetCnstrs_2221_; uint8_t v_transparency_2222_; uint8_t v_etaStruct_2223_; uint8_t v_univApprox_2224_; uint8_t v_iota_2225_; uint8_t v_beta_2226_; uint8_t v_proj_2227_; uint8_t v_zeta_2228_; uint8_t v_zetaDelta_2229_; uint8_t v_zetaUnused_2230_; uint8_t v_zetaHave_2231_; uint8_t v_canUnfoldPredicateConfig_2232_; uint8_t v_stringLitToCtor_2233_; lean_object* v___x_2235_; uint8_t v_isShared_2236_; uint8_t v_isSharedCheck_2263_; 
v___x_2213_ = l_Lean_Meta_Context_config(v___y_2187_);
v_foApprox_2214_ = lean_ctor_get_uint8(v___x_2213_, 0);
v_ctxApprox_2215_ = lean_ctor_get_uint8(v___x_2213_, 1);
v_quasiPatternApprox_2216_ = lean_ctor_get_uint8(v___x_2213_, 2);
v_constApprox_2217_ = lean_ctor_get_uint8(v___x_2213_, 3);
v_isDefEqStuckEx_2218_ = lean_ctor_get_uint8(v___x_2213_, 4);
v_unificationHints_2219_ = lean_ctor_get_uint8(v___x_2213_, 5);
v_assignSyntheticOpaque_2220_ = lean_ctor_get_uint8(v___x_2213_, 7);
v_offsetCnstrs_2221_ = lean_ctor_get_uint8(v___x_2213_, 8);
v_transparency_2222_ = lean_ctor_get_uint8(v___x_2213_, 9);
v_etaStruct_2223_ = lean_ctor_get_uint8(v___x_2213_, 10);
v_univApprox_2224_ = lean_ctor_get_uint8(v___x_2213_, 11);
v_iota_2225_ = lean_ctor_get_uint8(v___x_2213_, 12);
v_beta_2226_ = lean_ctor_get_uint8(v___x_2213_, 13);
v_proj_2227_ = lean_ctor_get_uint8(v___x_2213_, 14);
v_zeta_2228_ = lean_ctor_get_uint8(v___x_2213_, 15);
v_zetaDelta_2229_ = lean_ctor_get_uint8(v___x_2213_, 16);
v_zetaUnused_2230_ = lean_ctor_get_uint8(v___x_2213_, 17);
v_zetaHave_2231_ = lean_ctor_get_uint8(v___x_2213_, 18);
v_canUnfoldPredicateConfig_2232_ = lean_ctor_get_uint8(v___x_2213_, 19);
v_stringLitToCtor_2233_ = lean_ctor_get_uint8(v___x_2213_, 20);
v_isSharedCheck_2263_ = !lean_is_exclusive(v___x_2213_);
if (v_isSharedCheck_2263_ == 0)
{
v___x_2235_ = v___x_2213_;
v_isShared_2236_ = v_isSharedCheck_2263_;
goto v_resetjp_2234_;
}
else
{
lean_dec(v___x_2213_);
v___x_2235_ = lean_box(0);
v_isShared_2236_ = v_isSharedCheck_2263_;
goto v_resetjp_2234_;
}
v_resetjp_2234_:
{
uint8_t v_trackZetaDelta_2237_; lean_object* v_zetaDeltaSet_2238_; lean_object* v_lctx_2239_; lean_object* v_localInstances_2240_; lean_object* v_defEqCtx_x3f_2241_; lean_object* v_synthPendingDepth_2242_; lean_object* v_customCanUnfoldPredicate_x3f_2243_; uint8_t v_univApprox_2244_; uint8_t v_inTypeClassResolution_2245_; uint8_t v_cacheInferType_2246_; uint8_t v___x_2247_; lean_object* v___x_2249_; 
v_trackZetaDelta_2237_ = lean_ctor_get_uint8(v___y_2187_, sizeof(void*)*7);
v_zetaDeltaSet_2238_ = lean_ctor_get(v___y_2187_, 1);
v_lctx_2239_ = lean_ctor_get(v___y_2187_, 2);
v_localInstances_2240_ = lean_ctor_get(v___y_2187_, 3);
v_defEqCtx_x3f_2241_ = lean_ctor_get(v___y_2187_, 4);
v_synthPendingDepth_2242_ = lean_ctor_get(v___y_2187_, 5);
v_customCanUnfoldPredicate_x3f_2243_ = lean_ctor_get(v___y_2187_, 6);
v_univApprox_2244_ = lean_ctor_get_uint8(v___y_2187_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2245_ = lean_ctor_get_uint8(v___y_2187_, sizeof(void*)*7 + 2);
v_cacheInferType_2246_ = lean_ctor_get_uint8(v___y_2187_, sizeof(void*)*7 + 3);
v___x_2247_ = 0;
if (v_isShared_2236_ == 0)
{
v___x_2249_ = v___x_2235_;
goto v_reusejp_2248_;
}
else
{
lean_object* v_reuseFailAlloc_2262_; 
v_reuseFailAlloc_2262_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 0, v_foApprox_2214_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 1, v_ctxApprox_2215_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 2, v_quasiPatternApprox_2216_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 3, v_constApprox_2217_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 4, v_isDefEqStuckEx_2218_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 5, v_unificationHints_2219_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 7, v_assignSyntheticOpaque_2220_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 8, v_offsetCnstrs_2221_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 9, v_transparency_2222_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 10, v_etaStruct_2223_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 11, v_univApprox_2224_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 12, v_iota_2225_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 13, v_beta_2226_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 14, v_proj_2227_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 15, v_zeta_2228_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 16, v_zetaDelta_2229_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 17, v_zetaUnused_2230_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 18, v_zetaHave_2231_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 19, v_canUnfoldPredicateConfig_2232_);
lean_ctor_set_uint8(v_reuseFailAlloc_2262_, 20, v_stringLitToCtor_2233_);
v___x_2249_ = v_reuseFailAlloc_2262_;
goto v_reusejp_2248_;
}
v_reusejp_2248_:
{
uint64_t v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; uint8_t v_transparency_2254_; lean_object* v___x_2255_; uint8_t v___x_2256_; uint8_t v___x_2257_; 
lean_ctor_set_uint8(v___x_2249_, 6, v___x_2247_);
v___x_2250_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2249_);
v___x_2251_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2251_, 0, v___x_2249_);
lean_ctor_set_uint64(v___x_2251_, sizeof(void*)*1, v___x_2250_);
lean_inc(v_customCanUnfoldPredicate_x3f_2243_);
lean_inc(v_synthPendingDepth_2242_);
lean_inc(v_defEqCtx_x3f_2241_);
lean_inc_ref(v_localInstances_2240_);
lean_inc_ref(v_lctx_2239_);
lean_inc(v_zetaDeltaSet_2238_);
lean_inc_ref(v___x_2251_);
v___x_2252_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2252_, 0, v___x_2251_);
lean_ctor_set(v___x_2252_, 1, v_zetaDeltaSet_2238_);
lean_ctor_set(v___x_2252_, 2, v_lctx_2239_);
lean_ctor_set(v___x_2252_, 3, v_localInstances_2240_);
lean_ctor_set(v___x_2252_, 4, v_defEqCtx_x3f_2241_);
lean_ctor_set(v___x_2252_, 5, v_synthPendingDepth_2242_);
lean_ctor_set(v___x_2252_, 6, v_customCanUnfoldPredicate_x3f_2243_);
lean_ctor_set_uint8(v___x_2252_, sizeof(void*)*7, v_trackZetaDelta_2237_);
lean_ctor_set_uint8(v___x_2252_, sizeof(void*)*7 + 1, v_univApprox_2244_);
lean_ctor_set_uint8(v___x_2252_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2245_);
lean_ctor_set_uint8(v___x_2252_, sizeof(void*)*7 + 3, v_cacheInferType_2246_);
v___x_2253_ = l_Lean_Meta_Context_config(v___x_2252_);
v_transparency_2254_ = lean_ctor_get_uint8(v___x_2253_, 9);
lean_dec_ref(v___x_2253_);
v___x_2255_ = lean_array_fget_borrowed(v_params_2183_, v_a_2185_);
v___x_2256_ = 2;
v___x_2257_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2254_, v___x_2256_);
if (v___x_2257_ == 0)
{
lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; 
lean_dec_ref_known(v___x_2252_, 7);
v___x_2258_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2256_, v___x_2251_);
lean_inc(v_customCanUnfoldPredicate_x3f_2243_);
lean_inc(v_synthPendingDepth_2242_);
lean_inc(v_defEqCtx_x3f_2241_);
lean_inc_ref(v_localInstances_2240_);
lean_inc_ref(v_lctx_2239_);
lean_inc(v_zetaDeltaSet_2238_);
v___x_2259_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2259_, 0, v___x_2258_);
lean_ctor_set(v___x_2259_, 1, v_zetaDeltaSet_2238_);
lean_ctor_set(v___x_2259_, 2, v_lctx_2239_);
lean_ctor_set(v___x_2259_, 3, v_localInstances_2240_);
lean_ctor_set(v___x_2259_, 4, v_defEqCtx_x3f_2241_);
lean_ctor_set(v___x_2259_, 5, v_synthPendingDepth_2242_);
lean_ctor_set(v___x_2259_, 6, v_customCanUnfoldPredicate_x3f_2243_);
lean_ctor_set_uint8(v___x_2259_, sizeof(void*)*7, v_trackZetaDelta_2237_);
lean_ctor_set_uint8(v___x_2259_, sizeof(void*)*7 + 1, v_univApprox_2244_);
lean_ctor_set_uint8(v___x_2259_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2245_);
lean_ctor_set_uint8(v___x_2259_, sizeof(void*)*7 + 3, v_cacheInferType_2246_);
lean_inc_ref(v___x_2184_);
lean_inc(v___x_2255_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_2255_, v___x_2184_, v___x_2259_, v___y_2188_, v___y_2189_, v___y_2190_);
v___x_2260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2260_, 0, _res.v0);
}
lean_dec_ref_known(v___x_2259_, 7);
v___y_2203_ = v___x_2260_;
goto v___jp_2202_;
}
else
{
lean_object* v___x_2261_; 
lean_dec_ref_known(v___x_2251_, 1);
lean_inc_ref(v___x_2184_);
lean_inc(v___x_2255_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_2255_, v___x_2184_, v___x_2252_, v___y_2188_, v___y_2189_, v___y_2190_);
v___x_2261_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2261_, 0, _res.v0);
}
lean_dec_ref_known(v___x_2252_, 7);
v___y_2203_ = v___x_2261_;
goto v___jp_2202_;
}
}
}
}
v___jp_2202_:
{
if (lean_ptr_tag(v___y_2203_) == 0)
{
lean_object* v_a_2204_; uint8_t v___x_2205_; 
v_a_2204_ = lean_ctor_get(v___y_2203_, 0);
lean_inc(v_a_2204_);
lean_dec_ref_known(v___y_2203_, 1);
v___x_2205_ = lean_unbox(v_a_2204_);
lean_dec(v_a_2204_);
if (v___x_2205_ == 0)
{
v_a_2193_ = v_b_2186_;
goto v___jp_2192_;
}
else
{
lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; 
v___x_2206_ = lean_st_ref_take(v_val_2176_);
lean_inc(v_a_2185_);
lean_inc(v_next_2178_);
v___x_2207_ = l_Lean_Elab_FixedParams_Info_setCallerParam(v_val_2177_, v_next_2178_, v_next_2179_, v_a_2185_, v___x_2206_);
v___x_2208_ = lean_st_ref_put(v_val_2176_, v___x_2207_);
v_a_2193_ = v___x_2201_;
goto v___jp_2192_;
}
}
else
{
lean_object* v_a_2209_; uint8_t v_tag_2210_; 
lean_dec(v_a_2185_);
lean_dec_ref(v___x_2184_);
lean_dec(v_next_2178_);
v_a_2209_ = lean_ctor_get(v___y_2203_, 0);
lean_inc(v_a_2209_);
lean_dec_ref_known(v___y_2203_, 1);
v_tag_2210_ = 1;
struct lean_results_1 _res = {v_a_2209_, v_tag_2210_};
return _res;
}
}
}
v___jp_2192_:
{
lean_object* v___x_2194_; lean_object* v___x_2195_; 
v___x_2194_ = lean_unsigned_to_nat(1u);
v___x_2195_ = lean_nat_add(v_a_2185_, v___x_2194_);
lean_dec(v_a_2185_);
v_a_2185_ = v___x_2195_;
v_b_2186_ = v_a_2193_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg___boxed(lean_object* v_val_2264_, lean_object* v_val_2265_, lean_object* v_next_2266_, lean_object* v_next_2267_, lean_object* v___x_2268_, lean_object* v___x_2269_, lean_object* v_upperBound_2270_, lean_object* v_params_2271_, lean_object* v___x_2272_, lean_object* v_a_2273_, lean_object* v_b_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_){
_start:
{
uint8_t v_b_boxed_2280_; lean_object* v_res_2281_; 
v_b_boxed_2280_ = lean_unbox(v_b_2274_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg(v_val_2264_, v_val_2265_, v_next_2266_, v_next_2267_, v___x_2268_, v___x_2269_, v_upperBound_2270_, v_params_2271_, v___x_2272_, v_a_2273_, v_b_boxed_2280_, v___y_2275_, v___y_2276_, v___y_2277_, v___y_2278_);
v_res_2281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2281_, 0, _res.v0);
}
lean_dec(v___y_2278_);
lean_dec_ref(v___y_2277_);
lean_dec(v___y_2276_);
lean_dec_ref(v___y_2275_);
lean_dec_ref(v_params_2271_);
lean_dec(v_upperBound_2270_);
lean_dec(v___x_2269_);
lean_dec(v___x_2268_);
lean_dec(v_next_2267_);
lean_dec(v_val_2265_);
lean_dec(v_val_2264_);
return v_res_2281_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6(void){
_start:
{
lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; 
v___x_2292_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_2293_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__5));
v___x_2294_ = l_Lean_Name_append(v___x_2293_, v___x_2292_);
return v___x_2294_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8(void){
_start:
{
lean_object* v___x_2296_; lean_object* v___x_2297_; 
v___x_2296_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__7));
v___x_2297_ = l_Lean_stringToMessageData(v___x_2296_);
return v___x_2297_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9(void){
_start:
{
lean_object* v___x_2298_; lean_object* v___x_2299_; 
v___x_2298_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__2));
v___x_2299_ = l_Lean_stringToMessageData(v___x_2298_);
return v___x_2299_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11(void){
_start:
{
lean_object* v___x_2301_; lean_object* v___x_2302_; 
v___x_2301_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__10));
v___x_2302_ = l_Lean_stringToMessageData(v___x_2301_);
return v___x_2302_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__13(void){
_start:
{
lean_object* v___x_2304_; lean_object* v___x_2305_; 
v___x_2304_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__12));
v___x_2305_ = l_Lean_stringToMessageData(v___x_2304_);
return v___x_2305_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15(void){
_start:
{
lean_object* v___x_2307_; lean_object* v___x_2308_; 
v___x_2307_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__14));
v___x_2308_ = l_Lean_stringToMessageData(v___x_2307_);
return v___x_2308_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__17(void){
_start:
{
lean_object* v___x_2310_; lean_object* v___x_2311_; 
v___x_2310_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__16));
v___x_2311_ = l_Lean_stringToMessageData(v___x_2310_);
return v___x_2311_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__19(void){
_start:
{
lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2313_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__18));
v___x_2314_ = l_Lean_stringToMessageData(v___x_2313_);
return v___x_2314_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg(lean_object* v_val_2315_, lean_object* v_val_2316_, lean_object* v_upperBound_2317_, lean_object* v_args_2318_, lean_object* v_e_2319_, lean_object* v_next_2320_, lean_object* v_params_2321_, lean_object* v___x_2322_, lean_object* v___x_2323_, lean_object* v_a_2324_, lean_object* v_b_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_, lean_object* v___y_2329_){
_start:
{
lean_object* v_a_2332_; lean_object* v___y_2338_; uint8_t v___x_2345_; 
v___x_2345_ = lean_nat_dec_lt(v_a_2324_, v_upperBound_2317_);
if (v___x_2345_ == 0)
{
uint8_t v_tag_2346_; 
lean_dec(v_a_2324_);
lean_dec_ref(v_e_2319_);
v_tag_2346_ = 0;
struct lean_results_1 _res = {v_b_2325_, v_tag_2346_};
return _res;
}
else
{
lean_object* v___x_2347_; lean_object* v___x_2354_; lean_object* v___y_2355_; uint8_t v___y_2356_; 
v___x_2347_ = lean_box(0);
v___x_2354_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0(v_val_2315_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_);
v___y_2355_ = _res.v0;
v___y_2356_ = _res.v1;
}
if (v___y_2356_ == 0)
{
uint8_t v___x_2357_; 
v___x_2357_ = l_Lean_Elab_FixedParams_Info_mayBeFixed(v_val_2316_, v_a_2324_, v___y_2355_);
lean_dec(v___y_2355_);
if (v___x_2357_ == 0)
{
v_a_2332_ = v___x_2347_;
goto v___jp_2331_;
}
else
{
lean_object* v___x_2358_; uint8_t v___x_2359_; 
v___x_2358_ = lean_array_get_size(v_args_2318_);
v___x_2359_ = lean_nat_dec_lt(v_a_2324_, v___x_2358_);
if (v___x_2359_ == 0)
{
lean_object* v_toCold_2360_; lean_object* v_options_2361_; uint8_t v_hasTrace_2362_; 
v_toCold_2360_ = lean_ctor_get(v___y_2328_, 0);
v_options_2361_ = lean_ctor_get(v_toCold_2360_, 2);
v_hasTrace_2362_ = lean_ctor_get_uint8(v_options_2361_, sizeof(void*)*1);
if (v_hasTrace_2362_ == 0)
{
goto v___jp_2350_;
}
else
{
lean_object* v_inheritedTraceOptions_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; uint8_t v___x_2366_; 
v_inheritedTraceOptions_2363_ = lean_ctor_get(v_toCold_2360_, 11);
v___x_2364_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_2365_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6);
v___x_2366_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2363_, v_options_2361_, v___x_2365_);
if (v___x_2366_ == 0)
{
goto v___jp_2350_;
}
else
{
lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___y_2385_; uint8_t v___y_2386_; 
v___x_2367_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8);
v___x_2368_ = l_Nat_reprFast(v_val_2316_);
v___x_2369_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2369_, 0, v___x_2368_);
v___x_2370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2370_, 0, v___x_2369_);
v___x_2371_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2371_, 0, v___x_2367_);
lean_ctor_set(v___x_2371_, 1, v___x_2370_);
v___x_2372_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9);
v___x_2373_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2373_, 0, v___x_2371_);
lean_ctor_set(v___x_2373_, 1, v___x_2372_);
v___x_2374_ = l_Nat_reprFast(v_a_2324_);
v___x_2375_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2375_, 0, v___x_2374_);
v___x_2376_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2376_, 0, v___x_2375_);
lean_inc_ref(v___x_2376_);
v___x_2377_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2377_, 0, v___x_2373_);
lean_ctor_set(v___x_2377_, 1, v___x_2376_);
v___x_2378_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11);
v___x_2379_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2379_, 0, v___x_2377_);
lean_ctor_set(v___x_2379_, 1, v___x_2378_);
lean_inc_ref(v_e_2319_);
v___x_2380_ = l_Lean_MessageData_ofExpr(v_e_2319_);
v___x_2381_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2381_, 0, v___x_2379_);
lean_ctor_set(v___x_2381_, 1, v___x_2380_);
v___x_2382_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__13, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__13_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__13);
v___x_2383_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2383_, 0, v___x_2381_);
lean_ctor_set(v___x_2383_, 1, v___x_2382_);
v___x_2384_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2384_, 0, v___x_2383_);
lean_ctor_set(v___x_2384_, 1, v___x_2376_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(v___x_2364_, v___x_2384_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_);
v___y_2385_ = _res.v0;
v___y_2386_ = _res.v1;
}
if (v___y_2386_ == 0)
{
lean_object* v___x_2387_; 
lean_inc(v_a_2324_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2315_, v_val_2316_, v_a_2324_, v___x_2347_, v___y_2385_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_);
v___x_2387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2387_, 0, _res.v0);
}
v___y_2338_ = v___x_2387_;
goto v___jp_2337_;
}
else
{
lean_dec(v_a_2324_);
lean_dec_ref(v_e_2319_);
struct lean_results_1 _res = {v___y_2385_, v___y_2386_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2388_; lean_object* v___y_2389_; uint8_t v___y_2390_; 
v___x_2388_ = lean_array_fget_borrowed(v_args_2318_, v_a_2324_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0(v_val_2315_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_);
v___y_2389_ = _res.v0;
v___y_2390_ = _res.v1;
}
if (v___y_2390_ == 0)
{
lean_object* v___x_2391_; 
v___x_2391_ = l_Lean_Elab_FixedParams_Info_getCallerParam_x3f(v_val_2316_, v_a_2324_, v_next_2320_, v___y_2389_);
lean_dec(v___y_2389_);
if (lean_obj_tag(v___x_2391_) == 1)
{
lean_object* v_val_2392_; lean_object* v___x_2394_; uint8_t v_isShared_2395_; uint8_t v_isSharedCheck_2494_; 
v_val_2392_ = lean_ctor_get(v___x_2391_, 0);
v_isSharedCheck_2494_ = !lean_is_exclusive(v___x_2391_);
if (v_isSharedCheck_2494_ == 0)
{
v___x_2394_ = v___x_2391_;
v_isShared_2395_ = v_isSharedCheck_2494_;
goto v_resetjp_2393_;
}
else
{
lean_inc(v_val_2392_);
lean_dec(v___x_2391_);
v___x_2394_ = lean_box(0);
v_isShared_2395_ = v_isSharedCheck_2494_;
goto v_resetjp_2393_;
}
v_resetjp_2393_:
{
lean_object* v___x_2396_; uint8_t v_foApprox_2397_; uint8_t v_ctxApprox_2398_; uint8_t v_quasiPatternApprox_2399_; uint8_t v_constApprox_2400_; uint8_t v_isDefEqStuckEx_2401_; uint8_t v_unificationHints_2402_; uint8_t v_assignSyntheticOpaque_2403_; uint8_t v_offsetCnstrs_2404_; uint8_t v_transparency_2405_; uint8_t v_etaStruct_2406_; uint8_t v_univApprox_2407_; uint8_t v_iota_2408_; uint8_t v_beta_2409_; uint8_t v_proj_2410_; uint8_t v_zeta_2411_; uint8_t v_zetaDelta_2412_; uint8_t v_zetaUnused_2413_; uint8_t v_zetaHave_2414_; uint8_t v_canUnfoldPredicateConfig_2415_; uint8_t v_stringLitToCtor_2416_; lean_object* v___x_2418_; uint8_t v_isShared_2419_; uint8_t v_isSharedCheck_2493_; 
v___x_2396_ = l_Lean_Meta_Context_config(v___y_2326_);
v_foApprox_2397_ = lean_ctor_get_uint8(v___x_2396_, 0);
v_ctxApprox_2398_ = lean_ctor_get_uint8(v___x_2396_, 1);
v_quasiPatternApprox_2399_ = lean_ctor_get_uint8(v___x_2396_, 2);
v_constApprox_2400_ = lean_ctor_get_uint8(v___x_2396_, 3);
v_isDefEqStuckEx_2401_ = lean_ctor_get_uint8(v___x_2396_, 4);
v_unificationHints_2402_ = lean_ctor_get_uint8(v___x_2396_, 5);
v_assignSyntheticOpaque_2403_ = lean_ctor_get_uint8(v___x_2396_, 7);
v_offsetCnstrs_2404_ = lean_ctor_get_uint8(v___x_2396_, 8);
v_transparency_2405_ = lean_ctor_get_uint8(v___x_2396_, 9);
v_etaStruct_2406_ = lean_ctor_get_uint8(v___x_2396_, 10);
v_univApprox_2407_ = lean_ctor_get_uint8(v___x_2396_, 11);
v_iota_2408_ = lean_ctor_get_uint8(v___x_2396_, 12);
v_beta_2409_ = lean_ctor_get_uint8(v___x_2396_, 13);
v_proj_2410_ = lean_ctor_get_uint8(v___x_2396_, 14);
v_zeta_2411_ = lean_ctor_get_uint8(v___x_2396_, 15);
v_zetaDelta_2412_ = lean_ctor_get_uint8(v___x_2396_, 16);
v_zetaUnused_2413_ = lean_ctor_get_uint8(v___x_2396_, 17);
v_zetaHave_2414_ = lean_ctor_get_uint8(v___x_2396_, 18);
v_canUnfoldPredicateConfig_2415_ = lean_ctor_get_uint8(v___x_2396_, 19);
v_stringLitToCtor_2416_ = lean_ctor_get_uint8(v___x_2396_, 20);
v_isSharedCheck_2493_ = !lean_is_exclusive(v___x_2396_);
if (v_isSharedCheck_2493_ == 0)
{
v___x_2418_ = v___x_2396_;
v_isShared_2419_ = v_isSharedCheck_2493_;
goto v_resetjp_2417_;
}
else
{
lean_dec(v___x_2396_);
v___x_2418_ = lean_box(0);
v_isShared_2419_ = v_isSharedCheck_2493_;
goto v_resetjp_2417_;
}
v_resetjp_2417_:
{
uint8_t v_trackZetaDelta_2420_; lean_object* v_zetaDeltaSet_2421_; lean_object* v_lctx_2422_; lean_object* v_localInstances_2423_; lean_object* v_defEqCtx_x3f_2424_; lean_object* v_synthPendingDepth_2425_; lean_object* v_customCanUnfoldPredicate_x3f_2426_; uint8_t v_univApprox_2427_; uint8_t v_inTypeClassResolution_2428_; uint8_t v_cacheInferType_2429_; uint8_t v___x_2430_; lean_object* v___x_2432_; 
v_trackZetaDelta_2420_ = lean_ctor_get_uint8(v___y_2326_, sizeof(void*)*7);
v_zetaDeltaSet_2421_ = lean_ctor_get(v___y_2326_, 1);
v_lctx_2422_ = lean_ctor_get(v___y_2326_, 2);
v_localInstances_2423_ = lean_ctor_get(v___y_2326_, 3);
v_defEqCtx_x3f_2424_ = lean_ctor_get(v___y_2326_, 4);
v_synthPendingDepth_2425_ = lean_ctor_get(v___y_2326_, 5);
v_customCanUnfoldPredicate_x3f_2426_ = lean_ctor_get(v___y_2326_, 6);
v_univApprox_2427_ = lean_ctor_get_uint8(v___y_2326_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2428_ = lean_ctor_get_uint8(v___y_2326_, sizeof(void*)*7 + 2);
v_cacheInferType_2429_ = lean_ctor_get_uint8(v___y_2326_, sizeof(void*)*7 + 3);
v___x_2430_ = 0;
if (v_isShared_2419_ == 0)
{
v___x_2432_ = v___x_2418_;
goto v_reusejp_2431_;
}
else
{
lean_object* v_reuseFailAlloc_2492_; 
v_reuseFailAlloc_2492_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 0, v_foApprox_2397_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 1, v_ctxApprox_2398_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 2, v_quasiPatternApprox_2399_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 3, v_constApprox_2400_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 4, v_isDefEqStuckEx_2401_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 5, v_unificationHints_2402_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 7, v_assignSyntheticOpaque_2403_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 8, v_offsetCnstrs_2404_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 9, v_transparency_2405_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 10, v_etaStruct_2406_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 11, v_univApprox_2407_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 12, v_iota_2408_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 13, v_beta_2409_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 14, v_proj_2410_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 15, v_zeta_2411_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 16, v_zetaDelta_2412_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 17, v_zetaUnused_2413_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 18, v_zetaHave_2414_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 19, v_canUnfoldPredicateConfig_2415_);
lean_ctor_set_uint8(v_reuseFailAlloc_2492_, 20, v_stringLitToCtor_2416_);
v___x_2432_ = v_reuseFailAlloc_2492_;
goto v_reusejp_2431_;
}
v_reusejp_2431_:
{
uint64_t v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; uint8_t v_transparency_2437_; lean_object* v___x_2438_; lean_object* v___y_2440_; uint8_t v___x_2486_; uint8_t v___x_2487_; 
lean_ctor_set_uint8(v___x_2432_, 6, v___x_2430_);
v___x_2433_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2432_);
v___x_2434_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2434_, 0, v___x_2432_);
lean_ctor_set_uint64(v___x_2434_, sizeof(void*)*1, v___x_2433_);
lean_inc(v_customCanUnfoldPredicate_x3f_2426_);
lean_inc(v_synthPendingDepth_2425_);
lean_inc(v_defEqCtx_x3f_2424_);
lean_inc_ref(v_localInstances_2423_);
lean_inc_ref(v_lctx_2422_);
lean_inc(v_zetaDeltaSet_2421_);
lean_inc_ref(v___x_2434_);
v___x_2435_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2435_, 0, v___x_2434_);
lean_ctor_set(v___x_2435_, 1, v_zetaDeltaSet_2421_);
lean_ctor_set(v___x_2435_, 2, v_lctx_2422_);
lean_ctor_set(v___x_2435_, 3, v_localInstances_2423_);
lean_ctor_set(v___x_2435_, 4, v_defEqCtx_x3f_2424_);
lean_ctor_set(v___x_2435_, 5, v_synthPendingDepth_2425_);
lean_ctor_set(v___x_2435_, 6, v_customCanUnfoldPredicate_x3f_2426_);
lean_ctor_set_uint8(v___x_2435_, sizeof(void*)*7, v_trackZetaDelta_2420_);
lean_ctor_set_uint8(v___x_2435_, sizeof(void*)*7 + 1, v_univApprox_2427_);
lean_ctor_set_uint8(v___x_2435_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2428_);
lean_ctor_set_uint8(v___x_2435_, sizeof(void*)*7 + 3, v_cacheInferType_2429_);
v___x_2436_ = l_Lean_Meta_Context_config(v___x_2435_);
v_transparency_2437_ = lean_ctor_get_uint8(v___x_2436_, 9);
lean_dec_ref(v___x_2436_);
v___x_2438_ = lean_array_get_borrowed(v___x_2354_, v_params_2321_, v_val_2392_);
lean_dec(v_val_2392_);
v___x_2486_ = 2;
v___x_2487_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2437_, v___x_2486_);
if (v___x_2487_ == 0)
{
lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; 
lean_dec_ref_known(v___x_2435_, 7);
v___x_2488_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2486_, v___x_2434_);
lean_inc(v_customCanUnfoldPredicate_x3f_2426_);
lean_inc(v_synthPendingDepth_2425_);
lean_inc(v_defEqCtx_x3f_2424_);
lean_inc_ref(v_localInstances_2423_);
lean_inc_ref(v_lctx_2422_);
lean_inc(v_zetaDeltaSet_2421_);
v___x_2489_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2489_, 0, v___x_2488_);
lean_ctor_set(v___x_2489_, 1, v_zetaDeltaSet_2421_);
lean_ctor_set(v___x_2489_, 2, v_lctx_2422_);
lean_ctor_set(v___x_2489_, 3, v_localInstances_2423_);
lean_ctor_set(v___x_2489_, 4, v_defEqCtx_x3f_2424_);
lean_ctor_set(v___x_2489_, 5, v_synthPendingDepth_2425_);
lean_ctor_set(v___x_2489_, 6, v_customCanUnfoldPredicate_x3f_2426_);
lean_ctor_set_uint8(v___x_2489_, sizeof(void*)*7, v_trackZetaDelta_2420_);
lean_ctor_set_uint8(v___x_2489_, sizeof(void*)*7 + 1, v_univApprox_2427_);
lean_ctor_set_uint8(v___x_2489_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2428_);
lean_ctor_set_uint8(v___x_2489_, sizeof(void*)*7 + 3, v_cacheInferType_2429_);
lean_inc(v___x_2388_);
lean_inc(v___x_2438_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_2438_, v___x_2388_, v___x_2489_, v___y_2327_, v___y_2328_, v___y_2329_);
v___x_2490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2490_, 0, _res.v0);
}
lean_dec_ref_known(v___x_2489_, 7);
v___y_2440_ = v___x_2490_;
goto v___jp_2439_;
}
else
{
lean_object* v___x_2491_; 
lean_dec_ref_known(v___x_2434_, 1);
lean_inc(v___x_2388_);
lean_inc(v___x_2438_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_2438_, v___x_2388_, v___x_2435_, v___y_2327_, v___y_2328_, v___y_2329_);
v___x_2491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2491_, 0, _res.v0);
}
lean_dec_ref_known(v___x_2435_, 7);
v___y_2440_ = v___x_2491_;
goto v___jp_2439_;
}
v___jp_2439_:
{
if (lean_ptr_tag(v___y_2440_) == 0)
{
lean_object* v_a_2441_; lean_object* v___x_2443_; uint8_t v_isShared_2444_; uint8_t v_isSharedCheck_2483_; 
v_a_2441_ = lean_ctor_get(v___y_2440_, 0);
v_isSharedCheck_2483_ = !lean_is_exclusive(v___y_2440_);
if (v_isSharedCheck_2483_ == 0)
{
v___x_2443_ = v___y_2440_;
v_isShared_2444_ = v_isSharedCheck_2483_;
goto v_resetjp_2442_;
}
else
{
lean_inc(v_a_2441_);
lean_dec(v___y_2440_);
v___x_2443_ = lean_box(0);
v_isShared_2444_ = v_isSharedCheck_2483_;
goto v_resetjp_2442_;
}
v_resetjp_2442_:
{
uint8_t v___x_2445_; 
v___x_2445_ = lean_unbox(v_a_2441_);
lean_dec(v_a_2441_);
if (v___x_2445_ == 0)
{
lean_object* v_toCold_2446_; lean_object* v_options_2447_; uint8_t v_hasTrace_2448_; 
v_toCold_2446_ = lean_ctor_get(v___y_2328_, 0);
v_options_2447_ = lean_ctor_get(v_toCold_2446_, 2);
v_hasTrace_2448_ = lean_ctor_get_uint8(v_options_2447_, sizeof(void*)*1);
if (v_hasTrace_2448_ == 0)
{
lean_del_object(v___x_2443_);
lean_del_object(v___x_2394_);
goto v___jp_2352_;
}
else
{
lean_object* v_inheritedTraceOptions_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; uint8_t v___x_2452_; 
v_inheritedTraceOptions_2449_ = lean_ctor_get(v_toCold_2446_, 11);
v___x_2450_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_2451_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6);
v___x_2452_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2449_, v_options_2447_, v___x_2451_);
if (v___x_2452_ == 0)
{
lean_del_object(v___x_2443_);
lean_del_object(v___x_2394_);
goto v___jp_2352_;
}
else
{
lean_object* v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2456_; 
v___x_2453_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8);
v___x_2454_ = l_Nat_reprFast(v_val_2316_);
if (v_isShared_2444_ == 0)
{
lean_ctor_set_tag(v___x_2443_, 3);
lean_ctor_set(v___x_2443_, 0, v___x_2454_);
v___x_2456_ = v___x_2443_;
goto v_reusejp_2455_;
}
else
{
lean_object* v_reuseFailAlloc_2482_; 
v_reuseFailAlloc_2482_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2482_, 0, v___x_2454_);
v___x_2456_ = v_reuseFailAlloc_2482_;
goto v_reusejp_2455_;
}
v_reusejp_2455_:
{
lean_object* v___x_2458_; 
if (v_isShared_2395_ == 0)
{
lean_ctor_set_tag(v___x_2394_, 0);
lean_ctor_set(v___x_2394_, 0, v___x_2456_);
v___x_2458_ = v___x_2394_;
goto v_reusejp_2457_;
}
else
{
lean_object* v_reuseFailAlloc_2481_; 
v_reuseFailAlloc_2481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2481_, 0, v___x_2456_);
v___x_2458_ = v_reuseFailAlloc_2481_;
goto v_reusejp_2457_;
}
v_reusejp_2457_:
{
lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___y_2478_; uint8_t v___y_2479_; 
v___x_2459_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2459_, 0, v___x_2453_);
lean_ctor_set(v___x_2459_, 1, v___x_2458_);
v___x_2460_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9);
v___x_2461_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2461_, 0, v___x_2459_);
lean_ctor_set(v___x_2461_, 1, v___x_2460_);
v___x_2462_ = l_Nat_reprFast(v_a_2324_);
v___x_2463_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2463_, 0, v___x_2462_);
v___x_2464_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2464_, 0, v___x_2463_);
v___x_2465_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2465_, 0, v___x_2461_);
lean_ctor_set(v___x_2465_, 1, v___x_2464_);
v___x_2466_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11);
v___x_2467_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2467_, 0, v___x_2465_);
lean_ctor_set(v___x_2467_, 1, v___x_2466_);
lean_inc_ref(v_e_2319_);
v___x_2468_ = l_Lean_MessageData_ofExpr(v_e_2319_);
v___x_2469_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2469_, 0, v___x_2467_);
lean_ctor_set(v___x_2469_, 1, v___x_2468_);
v___x_2470_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15);
v___x_2471_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2471_, 0, v___x_2469_);
lean_ctor_set(v___x_2471_, 1, v___x_2470_);
lean_inc(v___x_2438_);
v___x_2472_ = l_Lean_MessageData_ofExpr(v___x_2438_);
v___x_2473_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2473_, 0, v___x_2471_);
lean_ctor_set(v___x_2473_, 1, v___x_2472_);
v___x_2474_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__17, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__17_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__17);
v___x_2475_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2475_, 0, v___x_2473_);
lean_ctor_set(v___x_2475_, 1, v___x_2474_);
lean_inc(v___x_2388_);
v___x_2476_ = l_Lean_MessageData_ofExpr(v___x_2388_);
v___x_2477_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2477_, 0, v___x_2475_);
lean_ctor_set(v___x_2477_, 1, v___x_2476_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(v___x_2450_, v___x_2477_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_);
v___y_2478_ = _res.v0;
v___y_2479_ = _res.v1;
}
if (v___y_2479_ == 0)
{
lean_object* v___x_2480_; 
lean_inc(v_a_2324_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2315_, v_val_2316_, v_a_2324_, v___x_2347_, v___y_2478_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_);
v___x_2480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2480_, 0, _res.v0);
}
v___y_2338_ = v___x_2480_;
goto v___jp_2337_;
}
else
{
lean_dec(v_a_2324_);
lean_dec_ref(v_e_2319_);
struct lean_results_1 _res = {v___y_2478_, v___y_2479_};
return _res;
}
}
}
}
}
}
else
{
lean_del_object(v___x_2443_);
lean_del_object(v___x_2394_);
v_a_2332_ = v___x_2347_;
goto v___jp_2331_;
}
}
}
else
{
lean_object* v_a_2484_; uint8_t v_tag_2485_; 
lean_del_object(v___x_2394_);
lean_dec(v_a_2324_);
lean_dec_ref(v_e_2319_);
v_a_2484_ = lean_ctor_get(v___y_2440_, 0);
lean_inc(v_a_2484_);
lean_dec_ref_known(v___y_2440_, 1);
v_tag_2485_ = 1;
struct lean_results_1 _res = {v_a_2484_, v_tag_2485_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_2495_; uint8_t v___x_2496_; lean_object* v___y_2497_; uint8_t v___y_2498_; 
lean_dec(v___x_2391_);
v___x_2495_ = lean_unsigned_to_nat(0u);
v___x_2496_ = 0;
lean_inc(v___x_2388_);
lean_inc(v_a_2324_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg(v_val_2315_, v_val_2316_, v_a_2324_, v_next_2320_, v___x_2322_, v___x_2323_, v___x_2322_, v_params_2321_, v___x_2388_, v___x_2495_, v___x_2496_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_);
v___y_2497_ = _res.v0;
v___y_2498_ = _res.v1;
}
if (v___y_2498_ == 0)
{
uint8_t v___x_2499_; 
v___x_2499_ = lean_unbox(v___y_2497_);
lean_dec(v___y_2497_);
if (v___x_2499_ == 0)
{
lean_object* v_toCold_2500_; lean_object* v_options_2501_; uint8_t v_hasTrace_2502_; 
v_toCold_2500_ = lean_ctor_get(v___y_2328_, 0);
v_options_2501_ = lean_ctor_get(v_toCold_2500_, 2);
v_hasTrace_2502_ = lean_ctor_get_uint8(v_options_2501_, sizeof(void*)*1);
if (v_hasTrace_2502_ == 0)
{
goto v___jp_2348_;
}
else
{
lean_object* v_inheritedTraceOptions_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; uint8_t v___x_2506_; 
v_inheritedTraceOptions_2503_ = lean_ctor_get(v_toCold_2500_, 11);
v___x_2504_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_2505_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6);
v___x_2506_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2503_, v_options_2501_, v___x_2505_);
if (v___x_2506_ == 0)
{
goto v___jp_2348_;
}
else
{
lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___y_2528_; uint8_t v___y_2529_; 
v___x_2507_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8);
v___x_2508_ = l_Nat_reprFast(v_val_2316_);
v___x_2509_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2509_, 0, v___x_2508_);
v___x_2510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2510_, 0, v___x_2509_);
v___x_2511_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2511_, 0, v___x_2507_);
lean_ctor_set(v___x_2511_, 1, v___x_2510_);
v___x_2512_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9);
v___x_2513_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2513_, 0, v___x_2511_);
lean_ctor_set(v___x_2513_, 1, v___x_2512_);
v___x_2514_ = l_Nat_reprFast(v_a_2324_);
v___x_2515_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2515_, 0, v___x_2514_);
v___x_2516_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2516_, 0, v___x_2515_);
v___x_2517_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2517_, 0, v___x_2513_);
lean_ctor_set(v___x_2517_, 1, v___x_2516_);
v___x_2518_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11);
v___x_2519_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2519_, 0, v___x_2517_);
lean_ctor_set(v___x_2519_, 1, v___x_2518_);
lean_inc_ref(v_e_2319_);
v___x_2520_ = l_Lean_MessageData_ofExpr(v_e_2319_);
v___x_2521_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2521_, 0, v___x_2519_);
lean_ctor_set(v___x_2521_, 1, v___x_2520_);
v___x_2522_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15);
v___x_2523_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2523_, 0, v___x_2521_);
lean_ctor_set(v___x_2523_, 1, v___x_2522_);
lean_inc(v___x_2388_);
v___x_2524_ = l_Lean_MessageData_ofExpr(v___x_2388_);
v___x_2525_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2525_, 0, v___x_2523_);
lean_ctor_set(v___x_2525_, 1, v___x_2524_);
v___x_2526_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__19, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__19_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__19);
v___x_2527_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2527_, 0, v___x_2525_);
lean_ctor_set(v___x_2527_, 1, v___x_2526_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(v___x_2504_, v___x_2527_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_);
v___y_2528_ = _res.v0;
v___y_2529_ = _res.v1;
}
if (v___y_2529_ == 0)
{
lean_object* v___x_2530_; 
lean_inc(v_a_2324_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2315_, v_val_2316_, v_a_2324_, v___x_2347_, v___y_2528_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_);
v___x_2530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2530_, 0, _res.v0);
}
v___y_2338_ = v___x_2530_;
goto v___jp_2337_;
}
else
{
lean_dec(v_a_2324_);
lean_dec_ref(v_e_2319_);
struct lean_results_1 _res = {v___y_2528_, v___y_2529_};
return _res;
}
}
}
}
else
{
v_a_2332_ = v___x_2347_;
goto v___jp_2331_;
}
}
else
{
uint8_t v_tag_2531_; 
lean_dec(v_a_2324_);
lean_dec_ref(v_e_2319_);
v_tag_2531_ = 1;
struct lean_results_1 _res = {v___y_2497_, v_tag_2531_};
return _res;
}
}
}
else
{
uint8_t v_tag_2532_; 
lean_dec(v_a_2324_);
lean_dec_ref(v_e_2319_);
v_tag_2532_ = 1;
struct lean_results_1 _res = {v___y_2389_, v_tag_2532_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2533_; 
lean_dec(v_a_2324_);
lean_dec_ref(v_e_2319_);
v_tag_2533_ = 1;
struct lean_results_1 _res = {v___y_2355_, v_tag_2533_};
return _res;
}
v___jp_2348_:
{
lean_object* v___x_2349_; 
lean_inc(v_a_2324_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2315_, v_val_2316_, v_a_2324_, v___x_2347_, v___x_2347_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_);
v___x_2349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2349_, 0, _res.v0);
}
v___y_2338_ = v___x_2349_;
goto v___jp_2337_;
}
v___jp_2350_:
{
lean_object* v___x_2351_; 
lean_inc(v_a_2324_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2315_, v_val_2316_, v_a_2324_, v___x_2347_, v___x_2347_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_);
v___x_2351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2351_, 0, _res.v0);
}
v___y_2338_ = v___x_2351_;
goto v___jp_2337_;
}
v___jp_2352_:
{
lean_object* v___x_2353_; 
lean_inc(v_a_2324_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2315_, v_val_2316_, v_a_2324_, v___x_2347_, v___x_2347_, v___y_2326_, v___y_2327_, v___y_2328_, v___y_2329_);
v___x_2353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2353_, 0, _res.v0);
}
v___y_2338_ = v___x_2353_;
goto v___jp_2337_;
}
}
v___jp_2331_:
{
lean_object* v___x_2333_; lean_object* v___x_2334_; 
v___x_2333_ = lean_unsigned_to_nat(1u);
v___x_2334_ = lean_nat_add(v_a_2324_, v___x_2333_);
lean_dec(v_a_2324_);
v_a_2324_ = v___x_2334_;
v_b_2325_ = v_a_2332_;
goto _start;
}
v___jp_2337_:
{
if (lean_ptr_tag(v___y_2338_) == 0)
{
lean_object* v_a_2339_; 
v_a_2339_ = lean_ctor_get(v___y_2338_, 0);
lean_inc(v_a_2339_);
lean_dec_ref_known(v___y_2338_, 1);
if (lean_obj_tag(v_a_2339_) == 0)
{
lean_object* v_a_2340_; uint8_t v_tag_2341_; 
lean_dec(v_a_2324_);
lean_dec_ref(v_e_2319_);
v_a_2340_ = lean_ctor_get(v_a_2339_, 0);
lean_inc(v_a_2340_);
lean_dec_ref_known(v_a_2339_, 1);
v_tag_2341_ = 0;
struct lean_results_1 _res = {v_a_2340_, v_tag_2341_};
return _res;
}
else
{
lean_object* v_a_2342_; 
v_a_2342_ = lean_ctor_get(v_a_2339_, 0);
lean_inc(v_a_2342_);
lean_dec_ref_known(v_a_2339_, 1);
v_a_2332_ = v_a_2342_;
goto v___jp_2331_;
}
}
else
{
lean_object* v_a_2343_; uint8_t v_tag_2344_; 
lean_dec(v_a_2324_);
lean_dec_ref(v_e_2319_);
v_a_2343_ = lean_ctor_get(v___y_2338_, 0);
lean_inc(v_a_2343_);
lean_dec_ref_known(v___y_2338_, 1);
v_tag_2344_ = 1;
struct lean_results_1 _res = {v_a_2343_, v_tag_2344_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___boxed(lean_object* v_val_2534_, lean_object* v_val_2535_, lean_object* v_upperBound_2536_, lean_object* v_args_2537_, lean_object* v_e_2538_, lean_object* v_next_2539_, lean_object* v_params_2540_, lean_object* v___x_2541_, lean_object* v___x_2542_, lean_object* v_a_2543_, lean_object* v_b_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_){
_start:
{
lean_object* v_res_2550_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg(v_val_2534_, v_val_2535_, v_upperBound_2536_, v_args_2537_, v_e_2538_, v_next_2539_, v_params_2540_, v___x_2541_, v___x_2542_, v_a_2543_, v_b_2544_, v___y_2545_, v___y_2546_, v___y_2547_, v___y_2548_);
v_res_2550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2550_, 0, _res.v0);
}
lean_dec(v___y_2548_);
lean_dec_ref(v___y_2547_);
lean_dec(v___y_2546_);
lean_dec_ref(v___y_2545_);
lean_dec(v___x_2542_);
lean_dec(v___x_2541_);
lean_dec_ref(v_params_2540_);
lean_dec(v_next_2539_);
lean_dec_ref(v_args_2537_);
lean_dec(v_upperBound_2536_);
lean_dec(v_val_2535_);
lean_dec(v_val_2534_);
return v_res_2550_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1(lean_object* v_preDefs_2553_, lean_object* v___x_2554_, lean_object* v___x_2555_, lean_object* v_val_2556_, lean_object* v_a_2557_, lean_object* v_params_2558_, lean_object* v___x_2559_, lean_object* v___x_2560_, lean_object* v___x_2561_, lean_object* v_e_2562_, lean_object* v___y_2563_, lean_object* v___y_2564_, lean_object* v___y_2565_, lean_object* v___y_2566_){
_start:
{
lean_object* v_f_2569_; lean_object* v_args_2570_; lean_object* v___x_2586_; uint8_t v___x_2587_; 
v___x_2586_ = l_Lean_Expr_getAppFn(v_e_2562_);
v___x_2587_ = l_Lean_Expr_isApp(v_e_2562_);
if (v___x_2587_ == 0)
{
lean_object* v___x_2588_; 
v___x_2588_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0));
v_f_2569_ = v___x_2586_;
v_args_2570_ = v___x_2588_;
goto v___jp_2568_;
}
else
{
lean_object* v___x_2589_; lean_object* v___x_2590_; 
v___x_2589_ = l_Lean_Expr_getAppNumArgs(v_e_2562_);
v___x_2590_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2589_, v_e_2562_);
lean_dec(v___x_2589_);
v_f_2569_ = v___x_2586_;
v_args_2570_ = v___x_2590_;
goto v___jp_2568_;
}
v___jp_2568_:
{
uint8_t v___x_2571_; 
v___x_2571_ = l_Lean_Expr_isConst(v_f_2569_);
if (v___x_2571_ == 0)
{
lean_object* v___x_2572_; uint8_t v_tag_2573_; 
lean_dec_ref(v_args_2570_);
lean_dec_ref(v_f_2569_);
lean_dec_ref(v_e_2562_);
v___x_2572_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___closed__0));
v_tag_2573_ = 0;
struct lean_results_1 _res = {v___x_2572_, v_tag_2573_};
return _res;
}
else
{
lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; 
v___x_2574_ = l_Lean_Expr_constName_x21(v_f_2569_);
lean_dec_ref(v_f_2569_);
v___x_2575_ = lean_unsigned_to_nat(0u);
v___x_2576_ = l_Array_findIdx_x3f_loop___at___00Lean_Elab_getFixedParamsInfo_spec__3(v___x_2574_, v_preDefs_2553_, v___x_2575_);
lean_dec(v___x_2574_);
if (lean_obj_tag(v___x_2576_) == 1)
{
lean_object* v_val_2577_; lean_object* v___x_2578_; lean_object* v___y_2579_; uint8_t v___y_2580_; 
v_val_2577_ = lean_ctor_get(v___x_2576_, 0);
lean_inc(v_val_2577_);
lean_dec_ref_known(v___x_2576_, 1);
v___x_2578_ = lean_array_get_borrowed(v___x_2554_, v___x_2555_, v_val_2577_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg(v_val_2556_, v_val_2577_, v___x_2578_, v_args_2570_, v_e_2562_, v_a_2557_, v_params_2558_, v___x_2559_, v___x_2560_, v___x_2575_, v___x_2561_, v___y_2563_, v___y_2564_, v___y_2565_, v___y_2566_);
v___y_2579_ = _res.v0;
v___y_2580_ = _res.v1;
}
lean_dec_ref(v_args_2570_);
lean_dec(v_val_2577_);
if (v___y_2580_ == 0)
{
lean_object* v___x_2581_; uint8_t v_tag_2582_; 
lean_dec(v___y_2579_);
v___x_2581_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___closed__0));
v_tag_2582_ = 0;
struct lean_results_1 _res = {v___x_2581_, v_tag_2582_};
return _res;
}
else
{
uint8_t v_tag_2583_; 
v_tag_2583_ = 1;
struct lean_results_1 _res = {v___y_2579_, v_tag_2583_};
return _res;
}
}
else
{
lean_object* v___x_2584_; uint8_t v_tag_2585_; 
lean_dec(v___x_2576_);
lean_dec_ref(v_args_2570_);
lean_dec_ref(v_e_2562_);
v___x_2584_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___closed__0));
v_tag_2585_ = 0;
struct lean_results_1 _res = {v___x_2584_, v_tag_2585_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___boxed(lean_object* v_preDefs_2591_, lean_object* v___x_2592_, lean_object* v___x_2593_, lean_object* v_val_2594_, lean_object* v_a_2595_, lean_object* v_params_2596_, lean_object* v___x_2597_, lean_object* v___x_2598_, lean_object* v___x_2599_, lean_object* v_e_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_){
_start:
{
lean_object* v_res_2606_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1(v_preDefs_2591_, v___x_2592_, v___x_2593_, v_val_2594_, v_a_2595_, v_params_2596_, v___x_2597_, v___x_2598_, v___x_2599_, v_e_2600_, v___y_2601_, v___y_2602_, v___y_2603_, v___y_2604_);
v_res_2606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2606_, 0, _res.v0);
}
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2603_);
lean_dec(v___y_2602_);
lean_dec_ref(v___y_2601_);
lean_dec(v___x_2598_);
lean_dec(v___x_2597_);
lean_dec_ref(v_params_2596_);
lean_dec(v_a_2595_);
lean_dec(v_val_2594_);
lean_dec_ref(v___x_2593_);
lean_dec(v___x_2592_);
lean_dec_ref(v_preDefs_2591_);
return v_res_2606_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__3(void){
_start:
{
lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; 
v___x_2610_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__2));
v___x_2611_ = lean_unsigned_to_nat(6u);
v___x_2612_ = lean_unsigned_to_nat(201u);
v___x_2613_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__1));
v___x_2614_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_2615_ = l_mkPanicMessageWithDecl(v___x_2614_, v___x_2613_, v___x_2612_, v___x_2611_, v___x_2610_);
return v___x_2615_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2(lean_object* v___x_2616_, lean_object* v___x_2617_, lean_object* v_a_2618_, lean_object* v_preDefs_2619_, lean_object* v_val_2620_, lean_object* v___x_2621_, lean_object* v___f_2622_, lean_object* v_params_2623_, lean_object* v_body_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_){
_start:
{
lean_object* v___x_2630_; lean_object* v___x_2631_; uint8_t v___x_2632_; 
v___x_2630_ = lean_array_get_size(v_params_2623_);
v___x_2631_ = lean_array_get(v___x_2616_, v___x_2617_, v_a_2618_);
v___x_2632_ = lean_nat_dec_eq(v___x_2630_, v___x_2631_);
if (v___x_2632_ == 0)
{
lean_object* v___x_2633_; 
lean_dec(v___x_2631_);
lean_dec_ref(v_body_2624_);
lean_dec_ref(v_params_2623_);
lean_dec_ref(v___f_2622_);
lean_dec(v_val_2620_);
lean_dec_ref(v_preDefs_2619_);
lean_dec(v_a_2618_);
lean_dec_ref(v___x_2617_);
lean_dec(v___x_2616_);
v___x_2633_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__3, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__3);
return l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6(v___x_2633_, v___y_2625_, v___y_2626_, v___y_2627_, v___y_2628_);
}
else
{
lean_object* v___f_2636_; uint8_t v___x_2637_; lean_object* v___y_2638_; uint8_t v___y_2639_; 
v___f_2636_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___boxed), 15, 9);
lean_closure_set(v___f_2636_, 0, v_preDefs_2619_);
lean_closure_set(v___f_2636_, 1, v___x_2616_);
lean_closure_set(v___f_2636_, 2, v___x_2617_);
lean_closure_set(v___f_2636_, 3, v_val_2620_);
lean_closure_set(v___f_2636_, 4, v_a_2618_);
lean_closure_set(v___f_2636_, 5, v_params_2623_);
lean_closure_set(v___f_2636_, 6, v___x_2630_);
lean_closure_set(v___f_2636_, 7, v___x_2631_);
lean_closure_set(v___f_2636_, 8, v___x_2621_);
v___x_2637_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7(v_body_2624_, v___f_2636_, v___f_2622_, v___x_2637_, v___x_2632_, v___y_2625_, v___y_2626_, v___y_2627_, v___y_2628_);
v___y_2638_ = _res.v0;
v___y_2639_ = _res.v1;
}
if (v___y_2639_ == 0)
{
uint8_t v_tag_2640_; 
lean_dec(v___y_2638_);
v_tag_2640_ = 0;
struct lean_results_1 _res = {v___x_2621_, v_tag_2640_};
return _res;
}
else
{
uint8_t v_tag_2641_; 
v_tag_2641_ = 1;
struct lean_results_1 _res = {v___y_2638_, v_tag_2641_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___boxed(lean_object* v___x_2642_, lean_object* v___x_2643_, lean_object* v_a_2644_, lean_object* v_preDefs_2645_, lean_object* v_val_2646_, lean_object* v___x_2647_, lean_object* v___f_2648_, lean_object* v_params_2649_, lean_object* v_body_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_){
_start:
{
lean_object* v_res_2656_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2(v___x_2642_, v___x_2643_, v_a_2644_, v_preDefs_2645_, v_val_2646_, v___x_2647_, v___f_2648_, v_params_2649_, v_body_2650_, v___y_2651_, v___y_2652_, v___y_2653_, v___y_2654_);
v_res_2656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2656_, 0, _res.v0);
}
lean_dec(v___y_2654_);
lean_dec_ref(v___y_2653_);
lean_dec(v___y_2652_);
lean_dec_ref(v___y_2651_);
return v_res_2656_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg(lean_object* v___x_2658_, lean_object* v_preDefs_2659_, lean_object* v_val_2660_, lean_object* v_upperBound_2661_, lean_object* v_a_2662_, lean_object* v_b_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_){
_start:
{
uint8_t v___x_2669_; 
v___x_2669_ = lean_nat_dec_lt(v_a_2662_, v_upperBound_2661_);
if (v___x_2669_ == 0)
{
uint8_t v_tag_2670_; 
lean_dec(v_a_2662_);
lean_dec(v_val_2660_);
lean_dec_ref(v_preDefs_2659_);
lean_dec_ref(v___x_2658_);
v_tag_2670_ = 0;
struct lean_results_1 _res = {v_b_2663_, v_tag_2670_};
return _res;
}
else
{
lean_object* v___x_2671_; lean_object* v_value_2672_; lean_object* v___f_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___f_2676_; uint8_t v___x_2677_; lean_object* v___y_2678_; uint8_t v___y_2679_; 
v___x_2671_ = lean_array_fget_borrowed(v_preDefs_2659_, v_a_2662_);
v_value_2672_ = lean_ctor_get(v___x_2671_, 7);
v___f_2673_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___closed__0));
v___x_2674_ = lean_unsigned_to_nat(0u);
v___x_2675_ = lean_box(0);
lean_inc(v_val_2660_);
lean_inc_ref(v_preDefs_2659_);
lean_inc(v_a_2662_);
lean_inc_ref(v___x_2658_);
v___f_2676_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___boxed), 14, 7);
lean_closure_set(v___f_2676_, 0, v___x_2674_);
lean_closure_set(v___f_2676_, 1, v___x_2658_);
lean_closure_set(v___f_2676_, 2, v_a_2662_);
lean_closure_set(v___f_2676_, 3, v_preDefs_2659_);
lean_closure_set(v___f_2676_, 4, v_val_2660_);
lean_closure_set(v___f_2676_, 5, v___x_2675_);
lean_closure_set(v___f_2676_, 6, v___f_2673_);
v___x_2677_ = 0;
lean_inc_ref(v_value_2672_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(v_value_2672_, v___f_2676_, v___x_2677_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_);
v___y_2678_ = _res.v0;
v___y_2679_ = _res.v1;
}
if (v___y_2679_ == 0)
{
lean_object* v___x_2680_; lean_object* v___x_2681_; 
lean_dec(v___y_2678_);
v___x_2680_ = lean_unsigned_to_nat(1u);
v___x_2681_ = lean_nat_add(v_a_2662_, v___x_2680_);
lean_dec(v_a_2662_);
v_a_2662_ = v___x_2681_;
v_b_2663_ = v___x_2675_;
goto _start;
}
else
{
lean_dec(v_a_2662_);
lean_dec(v_val_2660_);
lean_dec_ref(v_preDefs_2659_);
lean_dec_ref(v___x_2658_);
struct lean_results_1 _res = {v___y_2678_, v___y_2679_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___boxed(lean_object* v___x_2684_, lean_object* v_preDefs_2685_, lean_object* v_val_2686_, lean_object* v_upperBound_2687_, lean_object* v_a_2688_, lean_object* v_b_2689_, lean_object* v___y_2690_, lean_object* v___y_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_){
_start:
{
lean_object* v_res_2695_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg(v___x_2684_, v_preDefs_2685_, v_val_2686_, v_upperBound_2687_, v_a_2688_, v_b_2689_, v___y_2690_, v___y_2691_, v___y_2692_, v___y_2693_);
v_res_2695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2695_, 0, _res.v0);
}
lean_dec(v___y_2693_);
lean_dec_ref(v___y_2692_);
lean_dec(v___y_2691_);
lean_dec_ref(v___y_2690_);
lean_dec(v_upperBound_2687_);
return v_res_2695_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__1(size_t v_sz_2696_, size_t v_i_2697_, lean_object* v_bs_2698_){
_start:
{
uint8_t v___x_2699_; 
v___x_2699_ = lean_usize_dec_lt(v_i_2697_, v_sz_2696_);
if (v___x_2699_ == 0)
{
return v_bs_2698_;
}
else
{
lean_object* v_v_2700_; lean_object* v___x_2701_; lean_object* v_bs_x27_2702_; lean_object* v___x_2703_; size_t v___x_2704_; size_t v___x_2705_; lean_object* v___x_2706_; 
v_v_2700_ = lean_array_uget(v_bs_2698_, v_i_2697_);
v___x_2701_ = lean_unsigned_to_nat(0u);
v_bs_x27_2702_ = lean_array_uset(v_bs_2698_, v_i_2697_, v___x_2701_);
v___x_2703_ = lean_array_get_size(v_v_2700_);
lean_dec(v_v_2700_);
v___x_2704_ = ((size_t)1ULL);
v___x_2705_ = lean_usize_add(v_i_2697_, v___x_2704_);
v___x_2706_ = lean_array_uset(v_bs_x27_2702_, v_i_2697_, v___x_2703_);
v_i_2697_ = v___x_2705_;
v_bs_2698_ = v___x_2706_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__1___boxed(lean_object* v_sz_2708_, lean_object* v_i_2709_, lean_object* v_bs_2710_){
_start:
{
size_t v_sz_boxed_2711_; size_t v_i_boxed_2712_; lean_object* v_res_2713_; 
v_sz_boxed_2711_ = lean_unbox_usize(v_sz_2708_);
lean_dec(v_sz_2708_);
v_i_boxed_2712_ = lean_unbox_usize(v_i_2709_);
lean_dec(v_i_2709_);
v_res_2713_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__1(v_sz_boxed_2711_, v_i_boxed_2712_, v_bs_2710_);
return v_res_2713_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__0(size_t v_sz_2714_, size_t v_i_2715_, lean_object* v_bs_2716_, lean_object* v___y_2717_, lean_object* v___y_2718_, lean_object* v___y_2719_, lean_object* v___y_2720_){
_start:
{
uint8_t v___x_2722_; 
v___x_2722_ = lean_usize_dec_lt(v_i_2715_, v_sz_2714_);
if (v___x_2722_ == 0)
{
uint8_t v_tag_2723_; 
v_tag_2723_ = 0;
struct lean_results_1 _res = {v_bs_2716_, v_tag_2723_};
return _res;
}
else
{
lean_object* v_v_2724_; lean_object* v_value_2725_; lean_object* v___x_2726_; lean_object* v_bs_x27_2727_; lean_object* v___y_2728_; uint8_t v___y_2729_; 
v_v_2724_ = lean_array_uget_borrowed(v_bs_2716_, v_i_2715_);
v_value_2725_ = lean_ctor_get(v_v_2724_, 7);
lean_inc_ref(v_value_2725_);
v___x_2726_ = lean_unsigned_to_nat(0u);
v_bs_x27_2727_ = lean_array_uset(v_bs_2716_, v_i_2715_, v___x_2726_);
{
struct lean_results_1 _res = l_Lean_Elab_getParamRevDeps(v_value_2725_, v___y_2717_, v___y_2718_, v___y_2719_, v___y_2720_);
v___y_2728_ = _res.v0;
v___y_2729_ = _res.v1;
}
if (v___y_2729_ == 0)
{
size_t v___x_2730_; size_t v___x_2731_; lean_object* v___x_2732_; 
v___x_2730_ = ((size_t)1ULL);
v___x_2731_ = lean_usize_add(v_i_2715_, v___x_2730_);
v___x_2732_ = lean_array_uset(v_bs_x27_2727_, v_i_2715_, v___y_2728_);
v_i_2715_ = v___x_2731_;
v_bs_2716_ = v___x_2732_;
goto _start;
}
else
{
uint8_t v_tag_2735_; 
lean_dec_ref(v_bs_x27_2727_);
v_tag_2735_ = 1;
struct lean_results_1 _res = {v___y_2728_, v_tag_2735_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__0___boxed(lean_object* v_sz_2736_, lean_object* v_i_2737_, lean_object* v_bs_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_){
_start:
{
size_t v_sz_boxed_2744_; size_t v_i_boxed_2745_; lean_object* v_res_2746_; 
v_sz_boxed_2744_ = lean_unbox_usize(v_sz_2736_);
lean_dec(v_sz_2736_);
v_i_boxed_2745_ = lean_unbox_usize(v_i_2737_);
lean_dec(v_i_2737_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__0(v_sz_boxed_2744_, v_i_boxed_2745_, v_bs_2738_, v___y_2739_, v___y_2740_, v___y_2741_, v___y_2742_);
v_res_2746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2746_, 0, _res.v0);
}
lean_dec(v___y_2742_);
lean_dec_ref(v___y_2741_);
lean_dec(v___y_2740_);
lean_dec_ref(v___y_2739_);
return v_res_2746_;
}
}
static lean_object* _init_l_Lean_Elab_getFixedParamsInfo___closed__1(void){
_start:
{
lean_object* v___x_2748_; lean_object* v___x_2749_; 
v___x_2748_ = ((lean_object*)(l_Lean_Elab_getFixedParamsInfo___closed__0));
v___x_2749_ = l_Lean_stringToMessageData(v___x_2748_);
return v___x_2749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getFixedParamsInfo(lean_object* v_preDefs_2750_, lean_object* v_a_2751_, lean_object* v_a_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_){
_start:
{
size_t v_sz_2756_; size_t v___x_2757_; lean_object* v___y_2758_; uint8_t v___y_2759_; 
v_sz_2756_ = lean_array_size(v_preDefs_2750_);
v___x_2757_ = ((size_t)0ULL);
lean_inc_ref(v_preDefs_2750_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__0(v_sz_2756_, v___x_2757_, v_preDefs_2750_, v_a_2751_, v_a_2752_, v_a_2753_, v_a_2754_);
v___y_2758_ = _res.v0;
v___y_2759_ = _res.v1;
}
if (v___y_2759_ == 0)
{
size_t v_sz_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v___y_2770_; uint8_t v___y_2771_; 
v_sz_2760_ = lean_array_size(v___y_2758_);
lean_inc(v___y_2758_);
v___x_2761_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__1(v_sz_2760_, v___x_2757_, v___y_2758_);
v___x_2762_ = l_Lean_Elab_FixedParams_Info_init(v___y_2758_);
v___x_2763_ = lean_st_mk_ref(v___x_2762_);
v___x_2764_ = lean_st_ref_take(v___x_2763_);
v___x_2765_ = l_Lean_Elab_FixedParams_Info_addSelfCalls(v___x_2764_);
v___x_2766_ = lean_st_ref_put(v___x_2763_, v___x_2765_);
v___x_2767_ = lean_array_get_size(v_preDefs_2750_);
v___x_2768_ = lean_unsigned_to_nat(0u);
v___x_2769_ = lean_box(0);
lean_inc(v___x_2763_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg(v___x_2761_, v_preDefs_2750_, v___x_2763_, v___x_2767_, v___x_2768_, v___x_2769_, v_a_2751_, v_a_2752_, v_a_2753_, v_a_2754_);
v___y_2770_ = _res.v0;
v___y_2771_ = _res.v1;
}
if (v___y_2771_ == 0)
{
lean_object* v___x_2772_; lean_object* v_toCold_2773_; lean_object* v_options_2774_; uint8_t v_hasTrace_2775_; 
lean_dec(v___y_2770_);
v___x_2772_ = lean_st_ref_get(v___x_2763_);
lean_dec(v___x_2763_);
v_toCold_2773_ = lean_ctor_get(v_a_2753_, 0);
v_options_2774_ = lean_ctor_get(v_toCold_2773_, 2);
v_hasTrace_2775_ = lean_ctor_get_uint8(v_options_2774_, sizeof(void*)*1);
if (v_hasTrace_2775_ == 0)
{
uint8_t v_tag_2776_; 
v_tag_2776_ = 0;
struct lean_results_1 _res = {v___x_2772_, v_tag_2776_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; uint8_t v___x_2780_; 
v_inheritedTraceOptions_2777_ = lean_ctor_get(v_toCold_2773_, 11);
v___x_2778_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_2779_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6);
v___x_2780_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2777_, v_options_2774_, v___x_2779_);
if (v___x_2780_ == 0)
{
uint8_t v_tag_2781_; 
v_tag_2781_ = 0;
struct lean_results_1 _res = {v___x_2772_, v_tag_2781_};
return _res;
}
else
{
lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___y_2787_; uint8_t v___y_2788_; 
v___x_2782_ = lean_obj_once(&l_Lean_Elab_getFixedParamsInfo___closed__1, &l_Lean_Elab_getFixedParamsInfo___closed__1_once, _init_l_Lean_Elab_getFixedParamsInfo___closed__1);
lean_inc(v___x_2772_);
v___x_2783_ = l_Lean_Elab_FixedParams_Info_format(v___x_2772_);
v___x_2784_ = l_Std_Format_indentD(v___x_2783_);
v___x_2785_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2785_, 0, v___x_2784_);
v___x_2786_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2786_, 0, v___x_2782_);
lean_ctor_set(v___x_2786_, 1, v___x_2785_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(v___x_2778_, v___x_2786_, v_a_2751_, v_a_2752_, v_a_2753_, v_a_2754_);
v___y_2787_ = _res.v0;
v___y_2788_ = _res.v1;
}
if (v___y_2788_ == 0)
{
uint8_t v_tag_2789_; 
lean_dec(v___y_2787_);
v_tag_2789_ = 0;
struct lean_results_1 _res = {v___x_2772_, v_tag_2789_};
return _res;
}
else
{
uint8_t v_tag_2790_; 
lean_dec(v___x_2772_);
v_tag_2790_ = 1;
struct lean_results_1 _res = {v___y_2787_, v_tag_2790_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2791_; 
lean_dec(v___x_2763_);
v_tag_2791_ = 1;
struct lean_results_1 _res = {v___y_2770_, v_tag_2791_};
return _res;
}
}
else
{
uint8_t v_tag_2792_; 
lean_dec_ref(v_preDefs_2750_);
v_tag_2792_ = 1;
struct lean_results_1 _res = {v___y_2758_, v_tag_2792_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamsInfo___boxed(lean_object* v_preDefs_2793_, lean_object* v_a_2794_, lean_object* v_a_2795_, lean_object* v_a_2796_, lean_object* v_a_2797_, lean_object* v_a_2798_){
_start:
{
lean_object* v_res_2799_; 
{
struct lean_results_1 _res = l_Lean_Elab_getFixedParamsInfo(v_preDefs_2793_, v_a_2794_, v_a_2795_, v_a_2796_, v_a_2797_);
v_res_2799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2799_, 0, _res.v0);
}
lean_dec(v_a_2797_);
lean_dec_ref(v_a_2796_);
lean_dec(v_a_2795_);
lean_dec_ref(v_a_2794_);
return v_res_2799_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4(lean_object* v_val_2800_, lean_object* v_val_2801_, lean_object* v_next_2802_, lean_object* v_next_2803_, lean_object* v___x_2804_, lean_object* v___x_2805_, lean_object* v_upperBound_2806_, lean_object* v_params_2807_, lean_object* v___x_2808_, lean_object* v_inst_2809_, lean_object* v_R_2810_, lean_object* v_a_2811_, uint8_t v_b_2812_, lean_object* v_c_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg(v_val_2800_, v_val_2801_, v_next_2802_, v_next_2803_, v___x_2804_, v___x_2805_, v_upperBound_2806_, v_params_2807_, v___x_2808_, v_a_2811_, v_b_2812_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___boxed(lean_object** _args){
lean_object* v_val_2821_ = _args[0];
lean_object* v_val_2822_ = _args[1];
lean_object* v_next_2823_ = _args[2];
lean_object* v_next_2824_ = _args[3];
lean_object* v___x_2825_ = _args[4];
lean_object* v___x_2826_ = _args[5];
lean_object* v_upperBound_2827_ = _args[6];
lean_object* v_params_2828_ = _args[7];
lean_object* v___x_2829_ = _args[8];
lean_object* v_inst_2830_ = _args[9];
lean_object* v_R_2831_ = _args[10];
lean_object* v_a_2832_ = _args[11];
lean_object* v_b_2833_ = _args[12];
lean_object* v_c_2834_ = _args[13];
lean_object* v___y_2835_ = _args[14];
lean_object* v___y_2836_ = _args[15];
lean_object* v___y_2837_ = _args[16];
lean_object* v___y_2838_ = _args[17];
lean_object* v___y_2839_ = _args[18];
_start:
{
uint8_t v_b_boxed_2840_; lean_object* v_res_2841_; 
v_b_boxed_2840_ = lean_unbox(v_b_2833_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4(v_val_2821_, v_val_2822_, v_next_2823_, v_next_2824_, v___x_2825_, v___x_2826_, v_upperBound_2827_, v_params_2828_, v___x_2829_, v_inst_2830_, v_R_2831_, v_a_2832_, v_b_boxed_2840_, v_c_2834_, v___y_2835_, v___y_2836_, v___y_2837_, v___y_2838_);
v_res_2841_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2841_, 0, _res.v0);
}
lean_dec(v___y_2838_);
lean_dec_ref(v___y_2837_);
lean_dec(v___y_2836_);
lean_dec_ref(v___y_2835_);
lean_dec_ref(v_params_2828_);
lean_dec(v_upperBound_2827_);
lean_dec(v___x_2826_);
lean_dec(v___x_2825_);
lean_dec(v_next_2824_);
lean_dec(v_val_2822_);
lean_dec(v_val_2821_);
return v_res_2841_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5(lean_object* v_val_2842_, lean_object* v_val_2843_, lean_object* v_upperBound_2844_, lean_object* v_args_2845_, lean_object* v_e_2846_, lean_object* v_next_2847_, lean_object* v_params_2848_, lean_object* v___x_2849_, lean_object* v___x_2850_, lean_object* v_inst_2851_, lean_object* v_R_2852_, lean_object* v_a_2853_, lean_object* v_b_2854_, lean_object* v_c_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg(v_val_2842_, v_val_2843_, v_upperBound_2844_, v_args_2845_, v_e_2846_, v_next_2847_, v_params_2848_, v___x_2849_, v___x_2850_, v_a_2853_, v_b_2854_, v___y_2856_, v___y_2857_, v___y_2858_, v___y_2859_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___boxed(lean_object** _args){
lean_object* v_val_2863_ = _args[0];
lean_object* v_val_2864_ = _args[1];
lean_object* v_upperBound_2865_ = _args[2];
lean_object* v_args_2866_ = _args[3];
lean_object* v_e_2867_ = _args[4];
lean_object* v_next_2868_ = _args[5];
lean_object* v_params_2869_ = _args[6];
lean_object* v___x_2870_ = _args[7];
lean_object* v___x_2871_ = _args[8];
lean_object* v_inst_2872_ = _args[9];
lean_object* v_R_2873_ = _args[10];
lean_object* v_a_2874_ = _args[11];
lean_object* v_b_2875_ = _args[12];
lean_object* v_c_2876_ = _args[13];
lean_object* v___y_2877_ = _args[14];
lean_object* v___y_2878_ = _args[15];
lean_object* v___y_2879_ = _args[16];
lean_object* v___y_2880_ = _args[17];
lean_object* v___y_2881_ = _args[18];
_start:
{
lean_object* v_res_2882_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5(v_val_2863_, v_val_2864_, v_upperBound_2865_, v_args_2866_, v_e_2867_, v_next_2868_, v_params_2869_, v___x_2870_, v___x_2871_, v_inst_2872_, v_R_2873_, v_a_2874_, v_b_2875_, v_c_2876_, v___y_2877_, v___y_2878_, v___y_2879_, v___y_2880_);
v_res_2882_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2882_, 0, _res.v0);
}
lean_dec(v___y_2880_);
lean_dec_ref(v___y_2879_);
lean_dec(v___y_2878_);
lean_dec_ref(v___y_2877_);
lean_dec(v___x_2871_);
lean_dec(v___x_2870_);
lean_dec_ref(v_params_2869_);
lean_dec(v_next_2868_);
lean_dec_ref(v_args_2866_);
lean_dec(v_upperBound_2865_);
lean_dec(v_val_2864_);
lean_dec(v_val_2863_);
return v_res_2882_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8(lean_object* v___x_2883_, lean_object* v_preDefs_2884_, lean_object* v_val_2885_, lean_object* v_upperBound_2886_, lean_object* v_inst_2887_, lean_object* v_R_2888_, lean_object* v_a_2889_, lean_object* v_b_2890_, lean_object* v_c_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg(v___x_2883_, v_preDefs_2884_, v_val_2885_, v_upperBound_2886_, v_a_2889_, v_b_2890_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___boxed(lean_object* v___x_2899_, lean_object* v_preDefs_2900_, lean_object* v_val_2901_, lean_object* v_upperBound_2902_, lean_object* v_inst_2903_, lean_object* v_R_2904_, lean_object* v_a_2905_, lean_object* v_b_2906_, lean_object* v_c_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_){
_start:
{
lean_object* v_res_2913_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8(v___x_2899_, v_preDefs_2900_, v_val_2901_, v_upperBound_2902_, v_inst_2903_, v_R_2904_, v_a_2905_, v_b_2906_, v_c_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v_res_2913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2913_, 0, _res.v0);
}
lean_dec(v___y_2911_);
lean_dec_ref(v___y_2910_);
lean_dec(v___y_2909_);
lean_dec_ref(v___y_2908_);
lean_dec(v_upperBound_2902_);
return v_res_2913_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9(lean_object* v_00_u03b2_2914_, lean_object* v_m_2915_, lean_object* v_a_2916_){
_start:
{
lean_object* v___x_2917_; 
v___x_2917_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg(v_m_2915_, v_a_2916_);
return v___x_2917_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___boxed(lean_object* v_00_u03b2_2918_, lean_object* v_m_2919_, lean_object* v_a_2920_){
_start:
{
lean_object* v_res_2921_; 
v_res_2921_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9(v_00_u03b2_2918_, v_m_2919_, v_a_2920_);
lean_dec_ref(v_a_2920_);
lean_dec_ref(v_m_2919_);
return v_res_2921_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12(lean_object* v_upperBound_2922_, lean_object* v___x_2923_, lean_object* v_pre_2924_, lean_object* v_post_2925_, uint8_t v_usedLetOnly_2926_, uint8_t v_skipConstInApp_2927_, uint8_t v_skipInstances_2928_, lean_object* v___x_2929_, lean_object* v_inst_2930_, lean_object* v_R_2931_, lean_object* v_a_2932_, lean_object* v_b_2933_, lean_object* v_c_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg(v_upperBound_2922_, v___x_2923_, v_pre_2924_, v_post_2925_, v_usedLetOnly_2926_, v_skipConstInApp_2927_, v_skipInstances_2928_, v_a_2932_, v_b_2933_, v___y_2935_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___boxed(lean_object** _args){
lean_object* v_upperBound_2943_ = _args[0];
lean_object* v___x_2944_ = _args[1];
lean_object* v_pre_2945_ = _args[2];
lean_object* v_post_2946_ = _args[3];
lean_object* v_usedLetOnly_2947_ = _args[4];
lean_object* v_skipConstInApp_2948_ = _args[5];
lean_object* v_skipInstances_2949_ = _args[6];
lean_object* v___x_2950_ = _args[7];
lean_object* v_inst_2951_ = _args[8];
lean_object* v_R_2952_ = _args[9];
lean_object* v_a_2953_ = _args[10];
lean_object* v_b_2954_ = _args[11];
lean_object* v_c_2955_ = _args[12];
lean_object* v___y_2956_ = _args[13];
lean_object* v___y_2957_ = _args[14];
lean_object* v___y_2958_ = _args[15];
lean_object* v___y_2959_ = _args[16];
lean_object* v___y_2960_ = _args[17];
lean_object* v___y_2961_ = _args[18];
_start:
{
uint8_t v_usedLetOnly_boxed_2962_; uint8_t v_skipConstInApp_boxed_2963_; uint8_t v_skipInstances_boxed_2964_; lean_object* v_res_2965_; 
v_usedLetOnly_boxed_2962_ = lean_unbox(v_usedLetOnly_2947_);
v_skipConstInApp_boxed_2963_ = lean_unbox(v_skipConstInApp_2948_);
v_skipInstances_boxed_2964_ = lean_unbox(v_skipInstances_2949_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12(v_upperBound_2943_, v___x_2944_, v_pre_2945_, v_post_2946_, v_usedLetOnly_boxed_2962_, v_skipConstInApp_boxed_2963_, v_skipInstances_boxed_2964_, v___x_2950_, v_inst_2951_, v_R_2952_, v_a_2953_, v_b_2954_, v_c_2955_, v___y_2956_, v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_);
v_res_2965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2965_, 0, _res.v0);
}
lean_dec(v___y_2960_);
lean_dec_ref(v___y_2959_);
lean_dec(v___y_2958_);
lean_dec_ref(v___y_2957_);
lean_dec(v___y_2956_);
lean_dec(v___x_2950_);
lean_dec_ref(v___x_2944_);
lean_dec(v_upperBound_2943_);
return v_res_2965_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16(lean_object* v_00_u03b1_2966_, lean_object* v_name_2967_, uint8_t v_bi_2968_, lean_object* v_type_2969_, lean_object* v_k_2970_, uint8_t v_kind_2971_, lean_object* v___y_2972_, lean_object* v___y_2973_, lean_object* v___y_2974_, lean_object* v___y_2975_, lean_object* v___y_2976_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(v_name_2967_, v_bi_2968_, v_type_2969_, v_k_2970_, v_kind_2971_, v___y_2972_, v___y_2973_, v___y_2974_, v___y_2975_, v___y_2976_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___boxed(lean_object* v_00_u03b1_2980_, lean_object* v_name_2981_, lean_object* v_bi_2982_, lean_object* v_type_2983_, lean_object* v_k_2984_, lean_object* v_kind_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_){
_start:
{
uint8_t v_bi_boxed_2992_; uint8_t v_kind_boxed_2993_; lean_object* v_res_2994_; 
v_bi_boxed_2992_ = lean_unbox(v_bi_2982_);
v_kind_boxed_2993_ = lean_unbox(v_kind_2985_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16(v_00_u03b1_2980_, v_name_2981_, v_bi_boxed_2992_, v_type_2983_, v_k_2984_, v_kind_boxed_2993_, v___y_2986_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_);
v_res_2994_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2994_, 0, _res.v0);
}
lean_dec(v___y_2990_);
lean_dec_ref(v___y_2989_);
lean_dec(v___y_2988_);
lean_dec_ref(v___y_2987_);
lean_dec(v___y_2986_);
return v_res_2994_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19(lean_object* v_00_u03b1_2995_, lean_object* v_name_2996_, lean_object* v_type_2997_, lean_object* v_val_2998_, lean_object* v_k_2999_, uint8_t v_nondep_3000_, uint8_t v_kind_3001_, lean_object* v___y_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg(v_name_2996_, v_type_2997_, v_val_2998_, v_k_2999_, v_nondep_3000_, v_kind_3001_, v___y_3002_, v___y_3003_, v___y_3004_, v___y_3005_, v___y_3006_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___boxed(lean_object* v_00_u03b1_3010_, lean_object* v_name_3011_, lean_object* v_type_3012_, lean_object* v_val_3013_, lean_object* v_k_3014_, lean_object* v_nondep_3015_, lean_object* v_kind_3016_, lean_object* v___y_3017_, lean_object* v___y_3018_, lean_object* v___y_3019_, lean_object* v___y_3020_, lean_object* v___y_3021_, lean_object* v___y_3022_){
_start:
{
uint8_t v_nondep_boxed_3023_; uint8_t v_kind_boxed_3024_; lean_object* v_res_3025_; 
v_nondep_boxed_3023_ = lean_unbox(v_nondep_3015_);
v_kind_boxed_3024_ = lean_unbox(v_kind_3016_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19(v_00_u03b1_3010_, v_name_3011_, v_type_3012_, v_val_3013_, v_k_3014_, v_nondep_boxed_3023_, v_kind_boxed_3024_, v___y_3017_, v___y_3018_, v___y_3019_, v___y_3020_, v___y_3021_);
v_res_3025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3025_, 0, _res.v0);
}
lean_dec(v___y_3021_);
lean_dec_ref(v___y_3020_);
lean_dec(v___y_3019_);
lean_dec_ref(v___y_3018_);
lean_dec(v___y_3017_);
return v_res_3025_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21(lean_object* v_00_u03b1_3026_, lean_object* v_ref_3027_, lean_object* v___y_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg(v_ref_3027_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___boxed(lean_object* v_00_u03b1_3035_, lean_object* v_ref_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_){
_start:
{
lean_object* v_res_3042_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21(v_00_u03b1_3035_, v_ref_3036_, v___y_3037_, v___y_3038_, v___y_3039_, v___y_3040_);
v_res_3042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3042_, 0, _res.v0);
}
lean_dec(v___y_3040_);
lean_dec_ref(v___y_3039_);
lean_dec(v___y_3038_);
lean_dec_ref(v___y_3037_);
return v_res_3042_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16(lean_object* v_00_u03b1_3043_, lean_object* v_x_3044_, lean_object* v___y_3045_, lean_object* v___y_3046_, lean_object* v___y_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_){
_start:
{
return l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg(v_x_3044_, v___y_3045_, v___y_3046_, v___y_3047_, v___y_3048_, v___y_3049_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___boxed(lean_object* v_00_u03b1_3053_, lean_object* v_x_3054_, lean_object* v___y_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_, lean_object* v___y_3060_){
_start:
{
lean_object* v_res_3061_; 
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16(v_00_u03b1_3053_, v_x_3054_, v___y_3055_, v___y_3056_, v___y_3057_, v___y_3058_, v___y_3059_);
v_res_3061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3061_, 0, _res.v0);
}
lean_dec(v___y_3059_);
lean_dec_ref(v___y_3058_);
lean_dec(v___y_3057_);
lean_dec_ref(v___y_3056_);
lean_dec(v___y_3055_);
return v_res_3061_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17(lean_object* v_00_u03b2_3062_, lean_object* v_m_3063_, lean_object* v_a_3064_, lean_object* v_b_3065_){
_start:
{
lean_object* v___x_3066_; 
v___x_3066_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17___redArg(v_m_3063_, v_a_3064_, v_b_3065_);
return v___x_3066_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11(lean_object* v_00_u03b2_3067_, lean_object* v_a_3068_, lean_object* v_x_3069_){
_start:
{
lean_object* v___x_3070_; 
v___x_3070_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg(v_a_3068_, v_x_3069_);
return v___x_3070_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___boxed(lean_object* v_00_u03b2_3071_, lean_object* v_a_3072_, lean_object* v_x_3073_){
_start:
{
lean_object* v_res_3074_; 
v_res_3074_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11(v_00_u03b2_3071_, v_a_3072_, v_x_3073_);
lean_dec(v_x_3073_);
lean_dec_ref(v_a_3072_);
return v_res_3074_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23(lean_object* v_00_u03b2_3075_, lean_object* v_a_3076_, lean_object* v_x_3077_){
_start:
{
uint8_t v___x_3078_; 
v___x_3078_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg(v_a_3076_, v_x_3077_);
return v___x_3078_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___boxed(lean_object* v_00_u03b2_3079_, lean_object* v_a_3080_, lean_object* v_x_3081_){
_start:
{
uint8_t v_res_3082_; lean_object* v_r_3083_; 
v_res_3082_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23(v_00_u03b2_3079_, v_a_3080_, v_x_3081_);
lean_dec(v_x_3081_);
lean_dec_ref(v_a_3080_);
v_r_3083_ = lean_box(v_res_3082_);
return v_r_3083_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24(lean_object* v_00_u03b2_3084_, lean_object* v_data_3085_){
_start:
{
lean_object* v___x_3086_; 
v___x_3086_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24___redArg(v_data_3085_);
return v___x_3086_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25(lean_object* v_00_u03b2_3087_, lean_object* v_a_3088_, lean_object* v_b_3089_, lean_object* v_x_3090_){
_start:
{
lean_object* v___x_3091_; 
v___x_3091_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25___redArg(v_a_3088_, v_b_3089_, v_x_3090_);
return v___x_3091_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25(lean_object* v_00_u03b2_3092_, lean_object* v_i_3093_, lean_object* v_source_3094_, lean_object* v_target_3095_){
_start:
{
lean_object* v___x_3096_; 
v___x_3096_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25___redArg(v_i_3093_, v_source_3094_, v_target_3095_);
return v___x_3096_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25_spec__26(lean_object* v_00_u03b2_3097_, lean_object* v_x_3098_, lean_object* v_x_3099_){
_start:
{
lean_object* v___x_3100_; 
v___x_3100_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25_spec__26___redArg(v_x_3098_, v_x_3099_);
return v___x_3100_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1(lean_object* v_x_3114_, lean_object* v_x_3115_){
_start:
{
if (!lean_is_scalar(v_x_3114_))
{
lean_object* v_val_3117_; lean_object* v___x_3119_; uint8_t v_isShared_3120_; uint8_t v_isSharedCheck_3128_; 
v_val_3117_ = lean_ctor_get(v_x_3114_, 0);
v_isSharedCheck_3128_ = !lean_is_exclusive(v_x_3114_);
if (v_isSharedCheck_3128_ == 0)
{
v___x_3119_ = v_x_3114_;
v_isShared_3120_ = v_isSharedCheck_3128_;
goto v_resetjp_3118_;
}
else
{
lean_inc(v_val_3117_);
lean_dec(v_x_3114_);
v___x_3119_ = lean_box(0);
v_isShared_3120_ = v_isSharedCheck_3128_;
goto v_resetjp_3118_;
}
v_resetjp_3118_:
{
lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3124_; 
v___x_3121_ = ((lean_object*)(l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__3));
v___x_3122_ = l_Nat_reprFast(v_val_3117_);
lean_dec(v_val_3117_);
if (v_isShared_3120_ == 0)
{
lean_ctor_set_tag(v___x_3119_, 3);
lean_ctor_set(v___x_3119_, 0, v___x_3122_);
v___x_3124_ = v___x_3119_;
goto v_reusejp_3123_;
}
else
{
lean_object* v_reuseFailAlloc_3127_; 
v_reuseFailAlloc_3127_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3127_, 0, v___x_3122_);
v___x_3124_ = v_reuseFailAlloc_3127_;
goto v_reusejp_3123_;
}
v_reusejp_3123_:
{
lean_object* v___x_3125_; lean_object* v___x_3126_; 
v___x_3125_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3125_, 0, v___x_3121_);
lean_ctor_set(v___x_3125_, 1, v___x_3124_);
v___x_3126_ = l_Repr_addAppParen(v___x_3125_, v_x_3115_);
return v___x_3126_;
}
}
}
else
{
lean_object* v___x_3116_; 
v___x_3116_ = ((lean_object*)(l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__1));
return v___x_3116_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___boxed(lean_object* v_x_3129_, lean_object* v_x_3130_){
_start:
{
lean_object* v_res_3131_; 
v_res_3131_ = l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1(v_x_3129_, v_x_3130_);
lean_dec(v_x_3130_);
return v_res_3131_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2_spec__4_spec__8(lean_object* v_x_3132_, lean_object* v_x_3133_, lean_object* v_x_3134_){
_start:
{
if (!lean_is_scalar(v_x_3134_))
{
lean_object* v_head_3135_; lean_object* v_tail_3136_; lean_object* v___x_3138_; uint8_t v_isShared_3139_; uint8_t v_isSharedCheck_3147_; 
v_head_3135_ = lean_ctor_get(v_x_3134_, 0);
v_tail_3136_ = lean_ctor_get(v_x_3134_, 1);
v_isSharedCheck_3147_ = !lean_is_exclusive(v_x_3134_);
if (v_isSharedCheck_3147_ == 0)
{
v___x_3138_ = v_x_3134_;
v_isShared_3139_ = v_isSharedCheck_3147_;
goto v_resetjp_3137_;
}
else
{
lean_inc(v_tail_3136_);
lean_inc(v_head_3135_);
lean_dec(v_x_3134_);
v___x_3138_ = lean_box(0);
v_isShared_3139_ = v_isSharedCheck_3147_;
goto v_resetjp_3137_;
}
v_resetjp_3137_:
{
lean_object* v___x_3141_; 
lean_inc(v_x_3132_);
if (v_isShared_3139_ == 0)
{
lean_ctor_set_tag(v___x_3138_, 5);
lean_ctor_set(v___x_3138_, 1, v_x_3132_);
lean_ctor_set(v___x_3138_, 0, v_x_3133_);
v___x_3141_ = v___x_3138_;
goto v_reusejp_3140_;
}
else
{
lean_object* v_reuseFailAlloc_3146_; 
v_reuseFailAlloc_3146_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3146_, 0, v_x_3133_);
lean_ctor_set(v_reuseFailAlloc_3146_, 1, v_x_3132_);
v___x_3141_ = v_reuseFailAlloc_3146_;
goto v_reusejp_3140_;
}
v_reusejp_3140_:
{
lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; 
v___x_3142_ = lean_unsigned_to_nat(0u);
v___x_3143_ = l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1(v_head_3135_, v___x_3142_);
v___x_3144_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3144_, 0, v___x_3141_);
lean_ctor_set(v___x_3144_, 1, v___x_3143_);
v_x_3133_ = v___x_3144_;
v_x_3134_ = v_tail_3136_;
goto _start;
}
}
}
else
{
lean_dec(v_x_3132_);
return v_x_3133_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2_spec__4(lean_object* v_x_3148_, lean_object* v_x_3149_, lean_object* v_x_3150_){
_start:
{
if (!lean_is_scalar(v_x_3150_))
{
lean_object* v_head_3151_; lean_object* v_tail_3152_; lean_object* v___x_3154_; uint8_t v_isShared_3155_; uint8_t v_isSharedCheck_3163_; 
v_head_3151_ = lean_ctor_get(v_x_3150_, 0);
v_tail_3152_ = lean_ctor_get(v_x_3150_, 1);
v_isSharedCheck_3163_ = !lean_is_exclusive(v_x_3150_);
if (v_isSharedCheck_3163_ == 0)
{
v___x_3154_ = v_x_3150_;
v_isShared_3155_ = v_isSharedCheck_3163_;
goto v_resetjp_3153_;
}
else
{
lean_inc(v_tail_3152_);
lean_inc(v_head_3151_);
lean_dec(v_x_3150_);
v___x_3154_ = lean_box(0);
v_isShared_3155_ = v_isSharedCheck_3163_;
goto v_resetjp_3153_;
}
v_resetjp_3153_:
{
lean_object* v___x_3157_; 
lean_inc(v_x_3148_);
if (v_isShared_3155_ == 0)
{
lean_ctor_set_tag(v___x_3154_, 5);
lean_ctor_set(v___x_3154_, 1, v_x_3148_);
lean_ctor_set(v___x_3154_, 0, v_x_3149_);
v___x_3157_ = v___x_3154_;
goto v_reusejp_3156_;
}
else
{
lean_object* v_reuseFailAlloc_3162_; 
v_reuseFailAlloc_3162_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3162_, 0, v_x_3149_);
lean_ctor_set(v_reuseFailAlloc_3162_, 1, v_x_3148_);
v___x_3157_ = v_reuseFailAlloc_3162_;
goto v_reusejp_3156_;
}
v_reusejp_3156_:
{
lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; 
v___x_3158_ = lean_unsigned_to_nat(0u);
v___x_3159_ = l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1(v_head_3151_, v___x_3158_);
v___x_3160_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3160_, 0, v___x_3157_);
lean_ctor_set(v___x_3160_, 1, v___x_3159_);
v___x_3161_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2_spec__4_spec__8(v_x_3148_, v___x_3160_, v_tail_3152_);
return v___x_3161_;
}
}
}
else
{
lean_dec(v_x_3148_);
return v_x_3149_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2___lam__0(lean_object* v___y_3164_){
_start:
{
lean_object* v___x_3165_; lean_object* v___x_3166_; 
v___x_3165_ = lean_unsigned_to_nat(0u);
v___x_3166_ = l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1(v___y_3164_, v___x_3165_);
return v___x_3166_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2(lean_object* v_x_3167_, lean_object* v_x_3168_){
_start:
{
if (!lean_is_scalar(v_x_3167_))
{
lean_object* v_tail_3170_; 
v_tail_3170_ = lean_ctor_get(v_x_3167_, 1);
if (!lean_is_scalar(v_tail_3170_))
{
lean_object* v_head_3173_; lean_object* v___x_3174_; lean_object* v___x_3175_; 
lean_inc_ref(v_tail_3170_);
v_head_3173_ = lean_ctor_get(v_x_3167_, 0);
lean_inc(v_head_3173_);
lean_dec_ref_known(v_x_3167_, 2);
v___x_3174_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2___lam__0(v_head_3173_);
v___x_3175_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2_spec__4(v_x_3168_, v___x_3174_, v_tail_3170_);
return v___x_3175_;
}
else
{
lean_object* v_head_3171_; lean_object* v___x_3172_; 
lean_dec(v_x_3168_);
v_head_3171_ = lean_ctor_get(v_x_3167_, 0);
lean_inc(v_head_3171_);
lean_dec_ref_known(v_x_3167_, 2);
v___x_3172_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2___lam__0(v_head_3171_);
return v___x_3172_;
}
}
else
{
lean_object* v___x_3169_; 
lean_dec(v_x_3168_);
v___x_3169_ = lean_box(0);
return v___x_3169_;
}
}
}
static lean_object* _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_3183_; lean_object* v___x_3184_; 
v___x_3183_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__0));
v___x_3184_ = lean_string_length(v___x_3183_);
return v___x_3184_;
}
}
static lean_object* _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_3185_; lean_object* v___x_3186_; 
v___x_3185_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__4, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__4_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__4);
v___x_3186_ = lean_nat_to_int(v___x_3185_);
return v___x_3186_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0(lean_object* v_xs_3192_){
_start:
{
lean_object* v___x_3193_; lean_object* v___x_3194_; uint8_t v___x_3195_; 
v___x_3193_ = lean_array_get_size(v_xs_3192_);
v___x_3194_ = lean_unsigned_to_nat(0u);
v___x_3195_ = lean_nat_dec_eq(v___x_3193_, v___x_3194_);
if (v___x_3195_ == 0)
{
lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; lean_object* v___x_3205_; 
v___x_3196_ = lean_array_to_list(v_xs_3192_);
v___x_3197_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3));
v___x_3198_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2(v___x_3196_, v___x_3197_);
v___x_3199_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5);
v___x_3200_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6));
v___x_3201_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3201_, 0, v___x_3200_);
lean_ctor_set(v___x_3201_, 1, v___x_3198_);
v___x_3202_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_3203_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3203_, 0, v___x_3201_);
lean_ctor_set(v___x_3203_, 1, v___x_3202_);
v___x_3204_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3204_, 0, v___x_3199_);
lean_ctor_set(v___x_3204_, 1, v___x_3203_);
v___x_3205_ = l_Std_Format_fill(v___x_3204_);
return v___x_3205_;
}
else
{
lean_object* v___x_3206_; 
lean_dec_ref(v_xs_3192_);
v___x_3206_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8));
return v___x_3206_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__1_spec__4(lean_object* v_x_3207_, lean_object* v_x_3208_, lean_object* v_x_3209_){
_start:
{
if (!lean_is_scalar(v_x_3209_))
{
lean_object* v_head_3210_; lean_object* v_tail_3211_; lean_object* v___x_3213_; uint8_t v_isShared_3214_; uint8_t v_isSharedCheck_3221_; 
v_head_3210_ = lean_ctor_get(v_x_3209_, 0);
v_tail_3211_ = lean_ctor_get(v_x_3209_, 1);
v_isSharedCheck_3221_ = !lean_is_exclusive(v_x_3209_);
if (v_isSharedCheck_3221_ == 0)
{
v___x_3213_ = v_x_3209_;
v_isShared_3214_ = v_isSharedCheck_3221_;
goto v_resetjp_3212_;
}
else
{
lean_inc(v_tail_3211_);
lean_inc(v_head_3210_);
lean_dec(v_x_3209_);
v___x_3213_ = lean_box(0);
v_isShared_3214_ = v_isSharedCheck_3221_;
goto v_resetjp_3212_;
}
v_resetjp_3212_:
{
lean_object* v___x_3216_; 
lean_inc(v_x_3207_);
if (v_isShared_3214_ == 0)
{
lean_ctor_set_tag(v___x_3213_, 5);
lean_ctor_set(v___x_3213_, 1, v_x_3207_);
lean_ctor_set(v___x_3213_, 0, v_x_3208_);
v___x_3216_ = v___x_3213_;
goto v_reusejp_3215_;
}
else
{
lean_object* v_reuseFailAlloc_3220_; 
v_reuseFailAlloc_3220_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3220_, 0, v_x_3208_);
lean_ctor_set(v_reuseFailAlloc_3220_, 1, v_x_3207_);
v___x_3216_ = v_reuseFailAlloc_3220_;
goto v_reusejp_3215_;
}
v_reusejp_3215_:
{
lean_object* v___x_3217_; lean_object* v___x_3218_; 
v___x_3217_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0(v_head_3210_);
v___x_3218_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3218_, 0, v___x_3216_);
lean_ctor_set(v___x_3218_, 1, v___x_3217_);
v_x_3208_ = v___x_3218_;
v_x_3209_ = v_tail_3211_;
goto _start;
}
}
}
else
{
lean_dec(v_x_3207_);
return v_x_3208_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__1(lean_object* v_x_3222_, lean_object* v_x_3223_){
_start:
{
if (!lean_is_scalar(v_x_3222_))
{
lean_object* v_tail_3225_; 
v_tail_3225_ = lean_ctor_get(v_x_3222_, 1);
if (!lean_is_scalar(v_tail_3225_))
{
lean_object* v_head_3228_; lean_object* v___x_3229_; lean_object* v___x_3230_; 
lean_inc_ref(v_tail_3225_);
v_head_3228_ = lean_ctor_get(v_x_3222_, 0);
lean_inc(v_head_3228_);
lean_dec_ref_known(v_x_3222_, 2);
v___x_3229_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0(v_head_3228_);
v___x_3230_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__1_spec__4(v_x_3223_, v___x_3229_, v_tail_3225_);
return v___x_3230_;
}
else
{
lean_object* v_head_3226_; lean_object* v___x_3227_; 
lean_dec(v_x_3223_);
v_head_3226_ = lean_ctor_get(v_x_3222_, 0);
lean_inc(v_head_3226_);
lean_dec_ref_known(v_x_3222_, 2);
v___x_3227_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0(v_head_3226_);
return v___x_3227_;
}
}
else
{
lean_object* v___x_3224_; 
lean_dec(v_x_3223_);
v___x_3224_ = lean_box(0);
return v___x_3224_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0(lean_object* v_xs_3231_){
_start:
{
lean_object* v___x_3232_; lean_object* v___x_3233_; uint8_t v___x_3234_; 
v___x_3232_ = lean_array_get_size(v_xs_3231_);
v___x_3233_ = lean_unsigned_to_nat(0u);
v___x_3234_ = lean_nat_dec_eq(v___x_3232_, v___x_3233_);
if (v___x_3234_ == 0)
{
lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; 
v___x_3235_ = lean_array_to_list(v_xs_3231_);
v___x_3236_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3));
v___x_3237_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__1(v___x_3235_, v___x_3236_);
v___x_3238_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5);
v___x_3239_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6));
v___x_3240_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3240_, 0, v___x_3239_);
lean_ctor_set(v___x_3240_, 1, v___x_3237_);
v___x_3241_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_3242_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3242_, 0, v___x_3240_);
lean_ctor_set(v___x_3242_, 1, v___x_3241_);
v___x_3243_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3243_, 0, v___x_3238_);
lean_ctor_set(v___x_3243_, 1, v___x_3242_);
v___x_3244_ = l_Std_Format_fill(v___x_3243_);
return v___x_3244_;
}
else
{
lean_object* v___x_3245_; 
lean_dec_ref(v_xs_3231_);
v___x_3245_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8));
return v___x_3245_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9_spec__12_spec__15(lean_object* v_x_3246_, lean_object* v_x_3247_, lean_object* v_x_3248_){
_start:
{
if (!lean_is_scalar(v_x_3248_))
{
lean_object* v_head_3249_; lean_object* v_tail_3250_; lean_object* v___x_3252_; uint8_t v_isShared_3253_; uint8_t v_isSharedCheck_3261_; 
v_head_3249_ = lean_ctor_get(v_x_3248_, 0);
v_tail_3250_ = lean_ctor_get(v_x_3248_, 1);
v_isSharedCheck_3261_ = !lean_is_exclusive(v_x_3248_);
if (v_isSharedCheck_3261_ == 0)
{
v___x_3252_ = v_x_3248_;
v_isShared_3253_ = v_isSharedCheck_3261_;
goto v_resetjp_3251_;
}
else
{
lean_inc(v_tail_3250_);
lean_inc(v_head_3249_);
lean_dec(v_x_3248_);
v___x_3252_ = lean_box(0);
v_isShared_3253_ = v_isSharedCheck_3261_;
goto v_resetjp_3251_;
}
v_resetjp_3251_:
{
lean_object* v___x_3255_; 
lean_inc(v_x_3246_);
if (v_isShared_3253_ == 0)
{
lean_ctor_set_tag(v___x_3252_, 5);
lean_ctor_set(v___x_3252_, 1, v_x_3246_);
lean_ctor_set(v___x_3252_, 0, v_x_3247_);
v___x_3255_ = v___x_3252_;
goto v_reusejp_3254_;
}
else
{
lean_object* v_reuseFailAlloc_3260_; 
v_reuseFailAlloc_3260_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3260_, 0, v_x_3247_);
lean_ctor_set(v_reuseFailAlloc_3260_, 1, v_x_3246_);
v___x_3255_ = v_reuseFailAlloc_3260_;
goto v_reusejp_3254_;
}
v_reusejp_3254_:
{
lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; 
v___x_3256_ = l_Nat_reprFast(v_head_3249_);
lean_dec(v_head_3249_);
v___x_3257_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3257_, 0, v___x_3256_);
v___x_3258_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3258_, 0, v___x_3255_);
lean_ctor_set(v___x_3258_, 1, v___x_3257_);
v_x_3247_ = v___x_3258_;
v_x_3248_ = v_tail_3250_;
goto _start;
}
}
}
else
{
lean_dec(v_x_3246_);
return v_x_3247_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9_spec__12(lean_object* v_x_3262_, lean_object* v_x_3263_, lean_object* v_x_3264_){
_start:
{
if (!lean_is_scalar(v_x_3264_))
{
lean_object* v_head_3265_; lean_object* v_tail_3266_; lean_object* v___x_3268_; uint8_t v_isShared_3269_; uint8_t v_isSharedCheck_3277_; 
v_head_3265_ = lean_ctor_get(v_x_3264_, 0);
v_tail_3266_ = lean_ctor_get(v_x_3264_, 1);
v_isSharedCheck_3277_ = !lean_is_exclusive(v_x_3264_);
if (v_isSharedCheck_3277_ == 0)
{
v___x_3268_ = v_x_3264_;
v_isShared_3269_ = v_isSharedCheck_3277_;
goto v_resetjp_3267_;
}
else
{
lean_inc(v_tail_3266_);
lean_inc(v_head_3265_);
lean_dec(v_x_3264_);
v___x_3268_ = lean_box(0);
v_isShared_3269_ = v_isSharedCheck_3277_;
goto v_resetjp_3267_;
}
v_resetjp_3267_:
{
lean_object* v___x_3271_; 
lean_inc(v_x_3262_);
if (v_isShared_3269_ == 0)
{
lean_ctor_set_tag(v___x_3268_, 5);
lean_ctor_set(v___x_3268_, 1, v_x_3262_);
lean_ctor_set(v___x_3268_, 0, v_x_3263_);
v___x_3271_ = v___x_3268_;
goto v_reusejp_3270_;
}
else
{
lean_object* v_reuseFailAlloc_3276_; 
v_reuseFailAlloc_3276_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3276_, 0, v_x_3263_);
lean_ctor_set(v_reuseFailAlloc_3276_, 1, v_x_3262_);
v___x_3271_ = v_reuseFailAlloc_3276_;
goto v_reusejp_3270_;
}
v_reusejp_3270_:
{
lean_object* v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; 
v___x_3272_ = l_Nat_reprFast(v_head_3265_);
lean_dec(v_head_3265_);
v___x_3273_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3273_, 0, v___x_3272_);
v___x_3274_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3274_, 0, v___x_3271_);
lean_ctor_set(v___x_3274_, 1, v___x_3273_);
v___x_3275_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9_spec__12_spec__15(v_x_3262_, v___x_3274_, v_tail_3266_);
return v___x_3275_;
}
}
}
else
{
lean_dec(v_x_3262_);
return v_x_3263_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0(lean_object* v___y_3278_){
_start:
{
lean_object* v___x_3279_; lean_object* v___x_3280_; 
v___x_3279_ = l_Nat_reprFast(v___y_3278_);
v___x_3280_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3280_, 0, v___x_3279_);
return v___x_3280_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0___boxed(lean_object* v___y_3281_){
_start:
{
lean_object* v_res_3282_; 
v_res_3282_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0(v___y_3281_);
lean_dec(v___y_3281_);
return v_res_3282_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9(lean_object* v_x_3283_, lean_object* v_x_3284_){
_start:
{
if (!lean_is_scalar(v_x_3283_))
{
lean_object* v_tail_3286_; 
v_tail_3286_ = lean_ctor_get(v_x_3283_, 1);
if (!lean_is_scalar(v_tail_3286_))
{
lean_object* v_head_3289_; lean_object* v___x_3290_; lean_object* v___x_3291_; 
lean_inc_ref(v_tail_3286_);
v_head_3289_ = lean_ctor_get(v_x_3283_, 0);
lean_inc(v_head_3289_);
lean_dec_ref_known(v_x_3283_, 2);
v___x_3290_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0(v_head_3289_);
lean_dec(v_head_3289_);
v___x_3291_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9_spec__12(v_x_3284_, v___x_3290_, v_tail_3286_);
return v___x_3291_;
}
else
{
lean_object* v_head_3287_; lean_object* v___x_3288_; 
lean_dec(v_x_3284_);
v_head_3287_ = lean_ctor_get(v_x_3283_, 0);
lean_inc(v_head_3287_);
lean_dec_ref_known(v_x_3283_, 2);
v___x_3288_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0(v_head_3287_);
lean_dec(v_head_3287_);
return v___x_3288_;
}
}
else
{
lean_object* v___x_3285_; 
lean_dec(v_x_3284_);
v___x_3285_ = lean_box(0);
return v___x_3285_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7(lean_object* v_xs_3292_){
_start:
{
lean_object* v___x_3293_; lean_object* v___x_3294_; uint8_t v___x_3295_; 
v___x_3293_ = lean_array_get_size(v_xs_3292_);
v___x_3294_ = lean_unsigned_to_nat(0u);
v___x_3295_ = lean_nat_dec_eq(v___x_3293_, v___x_3294_);
if (v___x_3295_ == 0)
{
lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; lean_object* v___x_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v___x_3305_; 
v___x_3296_ = lean_array_to_list(v_xs_3292_);
v___x_3297_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3));
v___x_3298_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9(v___x_3296_, v___x_3297_);
v___x_3299_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5);
v___x_3300_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6));
v___x_3301_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3301_, 0, v___x_3300_);
lean_ctor_set(v___x_3301_, 1, v___x_3298_);
v___x_3302_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_3303_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3303_, 0, v___x_3301_);
lean_ctor_set(v___x_3303_, 1, v___x_3302_);
v___x_3304_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3304_, 0, v___x_3299_);
lean_ctor_set(v___x_3304_, 1, v___x_3303_);
v___x_3305_ = l_Std_Format_fill(v___x_3304_);
return v___x_3305_;
}
else
{
lean_object* v___x_3306_; 
lean_dec_ref(v_xs_3292_);
v___x_3306_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8));
return v___x_3306_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__8_spec__11(lean_object* v_x_3307_, lean_object* v_x_3308_, lean_object* v_x_3309_){
_start:
{
if (!lean_is_scalar(v_x_3309_))
{
lean_object* v_head_3310_; lean_object* v_tail_3311_; lean_object* v___x_3313_; uint8_t v_isShared_3314_; uint8_t v_isSharedCheck_3321_; 
v_head_3310_ = lean_ctor_get(v_x_3309_, 0);
v_tail_3311_ = lean_ctor_get(v_x_3309_, 1);
v_isSharedCheck_3321_ = !lean_is_exclusive(v_x_3309_);
if (v_isSharedCheck_3321_ == 0)
{
v___x_3313_ = v_x_3309_;
v_isShared_3314_ = v_isSharedCheck_3321_;
goto v_resetjp_3312_;
}
else
{
lean_inc(v_tail_3311_);
lean_inc(v_head_3310_);
lean_dec(v_x_3309_);
v___x_3313_ = lean_box(0);
v_isShared_3314_ = v_isSharedCheck_3321_;
goto v_resetjp_3312_;
}
v_resetjp_3312_:
{
lean_object* v___x_3316_; 
lean_inc(v_x_3307_);
if (v_isShared_3314_ == 0)
{
lean_ctor_set_tag(v___x_3313_, 5);
lean_ctor_set(v___x_3313_, 1, v_x_3307_);
lean_ctor_set(v___x_3313_, 0, v_x_3308_);
v___x_3316_ = v___x_3313_;
goto v_reusejp_3315_;
}
else
{
lean_object* v_reuseFailAlloc_3320_; 
v_reuseFailAlloc_3320_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3320_, 0, v_x_3308_);
lean_ctor_set(v_reuseFailAlloc_3320_, 1, v_x_3307_);
v___x_3316_ = v_reuseFailAlloc_3320_;
goto v_reusejp_3315_;
}
v_reusejp_3315_:
{
lean_object* v___x_3317_; lean_object* v___x_3318_; 
v___x_3317_ = l_Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7(v_head_3310_);
v___x_3318_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3318_, 0, v___x_3316_);
lean_ctor_set(v___x_3318_, 1, v___x_3317_);
v_x_3308_ = v___x_3318_;
v_x_3309_ = v_tail_3311_;
goto _start;
}
}
}
else
{
lean_dec(v_x_3307_);
return v_x_3308_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__8(lean_object* v_x_3322_, lean_object* v_x_3323_){
_start:
{
if (!lean_is_scalar(v_x_3322_))
{
lean_object* v_tail_3325_; 
v_tail_3325_ = lean_ctor_get(v_x_3322_, 1);
if (!lean_is_scalar(v_tail_3325_))
{
lean_object* v_head_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; 
lean_inc_ref(v_tail_3325_);
v_head_3328_ = lean_ctor_get(v_x_3322_, 0);
lean_inc(v_head_3328_);
lean_dec_ref_known(v_x_3322_, 2);
v___x_3329_ = l_Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7(v_head_3328_);
v___x_3330_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__8_spec__11(v_x_3323_, v___x_3329_, v_tail_3325_);
return v___x_3330_;
}
else
{
lean_object* v_head_3326_; lean_object* v___x_3327_; 
lean_dec(v_x_3323_);
v_head_3326_ = lean_ctor_get(v_x_3322_, 0);
lean_inc(v_head_3326_);
lean_dec_ref_known(v_x_3322_, 2);
v___x_3327_ = l_Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7(v_head_3326_);
return v___x_3327_;
}
}
else
{
lean_object* v___x_3324_; 
lean_dec(v_x_3323_);
v___x_3324_ = lean_box(0);
return v___x_3324_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3(lean_object* v_xs_3331_){
_start:
{
lean_object* v___x_3332_; lean_object* v___x_3333_; uint8_t v___x_3334_; 
v___x_3332_ = lean_array_get_size(v_xs_3331_);
v___x_3333_ = lean_unsigned_to_nat(0u);
v___x_3334_ = lean_nat_dec_eq(v___x_3332_, v___x_3333_);
if (v___x_3334_ == 0)
{
lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; 
v___x_3335_ = lean_array_to_list(v_xs_3331_);
v___x_3336_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3));
v___x_3337_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__8(v___x_3335_, v___x_3336_);
v___x_3338_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5);
v___x_3339_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6));
v___x_3340_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3340_, 0, v___x_3339_);
lean_ctor_set(v___x_3340_, 1, v___x_3337_);
v___x_3341_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_3342_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3342_, 0, v___x_3340_);
lean_ctor_set(v___x_3342_, 1, v___x_3341_);
v___x_3343_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3343_, 0, v___x_3338_);
lean_ctor_set(v___x_3343_, 1, v___x_3342_);
v___x_3344_ = l_Std_Format_fill(v___x_3343_);
return v___x_3344_;
}
else
{
lean_object* v___x_3345_; 
lean_dec_ref(v_xs_3331_);
v___x_3345_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8));
return v___x_3345_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__4_spec__10(lean_object* v_x_3346_, lean_object* v_x_3347_, lean_object* v_x_3348_){
_start:
{
if (!lean_is_scalar(v_x_3348_))
{
lean_object* v_head_3349_; lean_object* v_tail_3350_; lean_object* v___x_3352_; uint8_t v_isShared_3353_; uint8_t v_isSharedCheck_3360_; 
v_head_3349_ = lean_ctor_get(v_x_3348_, 0);
v_tail_3350_ = lean_ctor_get(v_x_3348_, 1);
v_isSharedCheck_3360_ = !lean_is_exclusive(v_x_3348_);
if (v_isSharedCheck_3360_ == 0)
{
v___x_3352_ = v_x_3348_;
v_isShared_3353_ = v_isSharedCheck_3360_;
goto v_resetjp_3351_;
}
else
{
lean_inc(v_tail_3350_);
lean_inc(v_head_3349_);
lean_dec(v_x_3348_);
v___x_3352_ = lean_box(0);
v_isShared_3353_ = v_isSharedCheck_3360_;
goto v_resetjp_3351_;
}
v_resetjp_3351_:
{
lean_object* v___x_3355_; 
lean_inc(v_x_3346_);
if (v_isShared_3353_ == 0)
{
lean_ctor_set_tag(v___x_3352_, 5);
lean_ctor_set(v___x_3352_, 1, v_x_3346_);
lean_ctor_set(v___x_3352_, 0, v_x_3347_);
v___x_3355_ = v___x_3352_;
goto v_reusejp_3354_;
}
else
{
lean_object* v_reuseFailAlloc_3359_; 
v_reuseFailAlloc_3359_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3359_, 0, v_x_3347_);
lean_ctor_set(v_reuseFailAlloc_3359_, 1, v_x_3346_);
v___x_3355_ = v_reuseFailAlloc_3359_;
goto v_reusejp_3354_;
}
v_reusejp_3354_:
{
lean_object* v___x_3356_; lean_object* v___x_3357_; 
v___x_3356_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3(v_head_3349_);
v___x_3357_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3357_, 0, v___x_3355_);
lean_ctor_set(v___x_3357_, 1, v___x_3356_);
v_x_3347_ = v___x_3357_;
v_x_3348_ = v_tail_3350_;
goto _start;
}
}
}
else
{
lean_dec(v_x_3346_);
return v_x_3347_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__4(lean_object* v_x_3361_, lean_object* v_x_3362_){
_start:
{
if (!lean_is_scalar(v_x_3361_))
{
lean_object* v_tail_3364_; 
v_tail_3364_ = lean_ctor_get(v_x_3361_, 1);
if (!lean_is_scalar(v_tail_3364_))
{
lean_object* v_head_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; 
lean_inc_ref(v_tail_3364_);
v_head_3367_ = lean_ctor_get(v_x_3361_, 0);
lean_inc(v_head_3367_);
lean_dec_ref_known(v_x_3361_, 2);
v___x_3368_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3(v_head_3367_);
v___x_3369_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__4_spec__10(v_x_3362_, v___x_3368_, v_tail_3364_);
return v___x_3369_;
}
else
{
lean_object* v_head_3365_; lean_object* v___x_3366_; 
lean_dec(v_x_3362_);
v_head_3365_ = lean_ctor_get(v_x_3361_, 0);
lean_inc(v_head_3365_);
lean_dec_ref_known(v_x_3361_, 2);
v___x_3366_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3(v_head_3365_);
return v___x_3366_;
}
}
else
{
lean_object* v___x_3363_; 
lean_dec(v_x_3362_);
v___x_3363_ = lean_box(0);
return v___x_3363_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1(lean_object* v_xs_3370_){
_start:
{
lean_object* v___x_3371_; lean_object* v___x_3372_; uint8_t v___x_3373_; 
v___x_3371_ = lean_array_get_size(v_xs_3370_);
v___x_3372_ = lean_unsigned_to_nat(0u);
v___x_3373_ = lean_nat_dec_eq(v___x_3371_, v___x_3372_);
if (v___x_3373_ == 0)
{
lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; 
v___x_3374_ = lean_array_to_list(v_xs_3370_);
v___x_3375_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3));
v___x_3376_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__4(v___x_3374_, v___x_3375_);
v___x_3377_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5);
v___x_3378_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6));
v___x_3379_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3379_, 0, v___x_3378_);
lean_ctor_set(v___x_3379_, 1, v___x_3376_);
v___x_3380_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_3381_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3381_, 0, v___x_3379_);
lean_ctor_set(v___x_3381_, 1, v___x_3380_);
v___x_3382_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3382_, 0, v___x_3377_);
lean_ctor_set(v___x_3382_, 1, v___x_3381_);
v___x_3383_ = l_Std_Format_fill(v___x_3382_);
return v___x_3383_;
}
else
{
lean_object* v___x_3384_; 
lean_dec_ref(v_xs_3370_);
v___x_3384_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8));
return v___x_3384_;
}
}
}
static lean_object* _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_3398_; lean_object* v___x_3399_; 
v___x_3398_ = lean_unsigned_to_nat(12u);
v___x_3399_ = lean_nat_to_int(v___x_3398_);
return v___x_3399_;
}
}
static lean_object* _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_3403_; lean_object* v___x_3404_; 
v___x_3403_ = lean_unsigned_to_nat(9u);
v___x_3404_ = lean_nat_to_int(v___x_3403_);
return v___x_3404_;
}
}
static lean_object* _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__13(void){
_start:
{
lean_object* v___x_3408_; lean_object* v___x_3409_; 
v___x_3408_ = lean_unsigned_to_nat(11u);
v___x_3409_ = lean_nat_to_int(v___x_3408_);
return v___x_3409_;
}
}
static lean_object* _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_3411_; lean_object* v___x_3412_; 
v___x_3411_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__0));
v___x_3412_ = lean_string_length(v___x_3411_);
return v___x_3412_;
}
}
static lean_object* _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__16(void){
_start:
{
lean_object* v___x_3413_; lean_object* v___x_3414_; 
v___x_3413_ = lean_obj_once(&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__15, &l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__15_once, _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__15);
v___x_3414_ = lean_nat_to_int(v___x_3413_);
return v___x_3414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg(lean_object* v_x_3419_){
_start:
{
lean_object* v_numFixed_3420_; lean_object* v_perms_3421_; lean_object* v_revDeps_3422_; lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; uint8_t v___x_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; lean_object* v___x_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___x_3457_; lean_object* v___x_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; 
v_numFixed_3420_ = lean_ctor_get(v_x_3419_, 0);
lean_inc(v_numFixed_3420_);
v_perms_3421_ = lean_ctor_get(v_x_3419_, 1);
lean_inc_ref(v_perms_3421_);
v_revDeps_3422_ = lean_ctor_get(v_x_3419_, 2);
lean_inc_ref(v_revDeps_3422_);
lean_dec_ref(v_x_3419_);
v___x_3423_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__5));
v___x_3424_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__6));
v___x_3425_ = lean_obj_once(&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__7, &l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__7_once, _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__7);
v___x_3426_ = l_Nat_reprFast(v_numFixed_3420_);
lean_dec(v_numFixed_3420_);
v___x_3427_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3427_, 0, v___x_3426_);
v___x_3428_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3428_, 0, v___x_3425_);
lean_ctor_set(v___x_3428_, 1, v___x_3427_);
v___x_3429_ = 0;
v___x_3430_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3430_, 0, v___x_3428_);
lean_ctor_set_uint8(v___x_3430_, sizeof(void*)*1, v___x_3429_);
v___x_3431_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3431_, 0, v___x_3424_);
lean_ctor_set(v___x_3431_, 1, v___x_3430_);
v___x_3432_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__2));
v___x_3433_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3433_, 0, v___x_3431_);
lean_ctor_set(v___x_3433_, 1, v___x_3432_);
v___x_3434_ = lean_box(1);
v___x_3435_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3435_, 0, v___x_3433_);
lean_ctor_set(v___x_3435_, 1, v___x_3434_);
v___x_3436_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__9));
v___x_3437_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3437_, 0, v___x_3435_);
lean_ctor_set(v___x_3437_, 1, v___x_3436_);
v___x_3438_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3438_, 0, v___x_3437_);
lean_ctor_set(v___x_3438_, 1, v___x_3423_);
v___x_3439_ = lean_obj_once(&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__10, &l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__10_once, _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__10);
v___x_3440_ = l_Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0(v_perms_3421_);
v___x_3441_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3441_, 0, v___x_3439_);
lean_ctor_set(v___x_3441_, 1, v___x_3440_);
v___x_3442_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3442_, 0, v___x_3441_);
lean_ctor_set_uint8(v___x_3442_, sizeof(void*)*1, v___x_3429_);
v___x_3443_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3443_, 0, v___x_3438_);
lean_ctor_set(v___x_3443_, 1, v___x_3442_);
v___x_3444_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3444_, 0, v___x_3443_);
lean_ctor_set(v___x_3444_, 1, v___x_3432_);
v___x_3445_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3445_, 0, v___x_3444_);
lean_ctor_set(v___x_3445_, 1, v___x_3434_);
v___x_3446_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__12));
v___x_3447_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3447_, 0, v___x_3445_);
lean_ctor_set(v___x_3447_, 1, v___x_3446_);
v___x_3448_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3448_, 0, v___x_3447_);
lean_ctor_set(v___x_3448_, 1, v___x_3423_);
v___x_3449_ = lean_obj_once(&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__13, &l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__13_once, _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__13);
v___x_3450_ = l_Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1(v_revDeps_3422_);
v___x_3451_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3451_, 0, v___x_3449_);
lean_ctor_set(v___x_3451_, 1, v___x_3450_);
v___x_3452_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3452_, 0, v___x_3451_);
lean_ctor_set_uint8(v___x_3452_, sizeof(void*)*1, v___x_3429_);
v___x_3453_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3453_, 0, v___x_3448_);
lean_ctor_set(v___x_3453_, 1, v___x_3452_);
v___x_3454_ = lean_obj_once(&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__16, &l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__16_once, _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__16);
v___x_3455_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__17));
v___x_3456_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3456_, 0, v___x_3455_);
lean_ctor_set(v___x_3456_, 1, v___x_3453_);
v___x_3457_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__18));
v___x_3458_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3458_, 0, v___x_3456_);
lean_ctor_set(v___x_3458_, 1, v___x_3457_);
v___x_3459_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3459_, 0, v___x_3454_);
lean_ctor_set(v___x_3459_, 1, v___x_3458_);
v___x_3460_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3460_, 0, v___x_3459_);
lean_ctor_set_uint8(v___x_3460_, sizeof(void*)*1, v___x_3429_);
return v___x_3460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instReprFixedParamPerms_repr(lean_object* v_x_3461_, lean_object* v_prec_3462_){
_start:
{
lean_object* v___x_3463_; 
v___x_3463_ = l_Lean_Elab_instReprFixedParamPerms_repr___redArg(v_x_3461_);
return v___x_3463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___boxed(lean_object* v_x_3464_, lean_object* v_prec_3465_){
_start:
{
lean_object* v_res_3466_; 
v_res_3466_ = l_Lean_Elab_instReprFixedParamPerms_repr(v_x_3464_, v_prec_3465_);
lean_dec(v_prec_3465_);
return v_res_3466_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_getFixedParamPerms_spec__0(lean_object* v_msg_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_, lean_object* v___y_3472_, lean_object* v___y_3473_){
_start:
{
lean_object* v___f_3475_; lean_object* v___x_4777__overap_3476_; lean_object* v___x_3477_; 
v___f_3475_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_4777__overap_3476_ = lean_panic_fn_borrowed(v___f_3475_, v_msg_3469_);
lean_inc(v___y_3473_);
lean_inc_ref(v___y_3472_);
lean_inc(v___y_3471_);
lean_inc_ref(v___y_3470_);
v___x_3477_ = lean_apply_5(v___x_4777__overap_3476_, v___y_3470_, v___y_3471_, v___y_3472_, v___y_3473_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3477_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3477_);
lean_dec_ref(v___x_3477_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__0___boxed(lean_object* v_msg_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_){
_start:
{
lean_object* v_res_3484_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__0(v_msg_3478_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_);
v_res_3484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3484_, 0, _res.v0);
}
lean_dec(v___y_3482_);
lean_dec_ref(v___y_3481_);
lean_dec(v___y_3480_);
lean_dec_ref(v___y_3479_);
return v_res_3484_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_getFixedParamPerms_spec__1(lean_object* v_msg_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_){
_start:
{
lean_object* v___f_3491_; lean_object* v___x_4787__overap_3492_; lean_object* v___x_3493_; 
v___f_3491_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_4787__overap_3492_ = lean_panic_fn_borrowed(v___f_3491_, v_msg_3485_);
lean_inc(v___y_3489_);
lean_inc_ref(v___y_3488_);
lean_inc(v___y_3487_);
lean_inc_ref(v___y_3486_);
v___x_3493_ = lean_apply_5(v___x_4787__overap_3492_, v___y_3486_, v___y_3487_, v___y_3488_, v___y_3489_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3493_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3493_);
lean_dec_ref(v___x_3493_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__1___boxed(lean_object* v_msg_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_, lean_object* v___y_3499_){
_start:
{
lean_object* v_res_3500_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__1(v_msg_3494_, v___y_3495_, v___y_3496_, v___y_3497_, v___y_3498_);
v_res_3500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3500_, 0, _res.v0);
}
lean_dec(v___y_3498_);
lean_dec_ref(v___y_3497_);
lean_dec(v___y_3496_);
lean_dec_ref(v___y_3495_);
return v_res_3500_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_getFixedParamPerms_spec__2(lean_object* v_msg_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_, lean_object* v___y_3505_){
_start:
{
lean_object* v___f_3507_; lean_object* v___x_4797__overap_3508_; lean_object* v___x_3509_; 
v___f_3507_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_4797__overap_3508_ = lean_panic_fn_borrowed(v___f_3507_, v_msg_3501_);
lean_inc(v___y_3505_);
lean_inc_ref(v___y_3504_);
lean_inc(v___y_3503_);
lean_inc_ref(v___y_3502_);
v___x_3509_ = lean_apply_5(v___x_4797__overap_3508_, v___y_3502_, v___y_3503_, v___y_3504_, v___y_3505_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3509_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3509_);
lean_dec_ref(v___x_3509_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__2___boxed(lean_object* v_msg_3510_, lean_object* v___y_3511_, lean_object* v___y_3512_, lean_object* v___y_3513_, lean_object* v___y_3514_, lean_object* v___y_3515_){
_start:
{
lean_object* v_res_3516_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__2(v_msg_3510_, v___y_3511_, v___y_3512_, v___y_3513_, v___y_3514_);
v_res_3516_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3516_, 0, _res.v0);
}
lean_dec(v___y_3514_);
lean_dec_ref(v___y_3513_);
lean_dec(v___y_3512_);
lean_dec_ref(v___y_3511_);
return v_res_3516_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__2(void){
_start:
{
lean_object* v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; lean_object* v___x_3522_; lean_object* v___x_3523_; lean_object* v___x_3524_; 
v___x_3519_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__1));
v___x_3520_ = lean_unsigned_to_nat(12u);
v___x_3521_ = lean_unsigned_to_nat(294u);
v___x_3522_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__0));
v___x_3523_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_3524_ = l_mkPanicMessageWithDecl(v___x_3523_, v___x_3522_, v___x_3521_, v___x_3520_, v___x_3519_);
return v___x_3524_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__4(void){
_start:
{
lean_object* v___x_3526_; lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; 
v___x_3526_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__3));
v___x_3527_ = lean_unsigned_to_nat(12u);
v___x_3528_ = lean_unsigned_to_nat(297u);
v___x_3529_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__0));
v___x_3530_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_3531_ = l_mkPanicMessageWithDecl(v___x_3530_, v___x_3529_, v___x_3528_, v___x_3527_, v___x_3526_);
return v___x_3531_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3(lean_object* v___x_3532_, lean_object* v_as_3533_, size_t v_sz_3534_, size_t v_i_3535_, lean_object* v_b_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_){
_start:
{
lean_object* v_a_3543_; uint8_t v___x_3548_; 
v___x_3548_ = lean_usize_dec_lt(v_i_3535_, v_sz_3534_);
if (v___x_3548_ == 0)
{
uint8_t v_tag_3549_; 
v_tag_3549_ = 0;
struct lean_results_1 _res = {v_b_3536_, v_tag_3549_};
return _res;
}
else
{
lean_object* v_a_3550_; 
v_a_3550_ = lean_array_uget_borrowed(v_as_3533_, v_i_3535_);
if (lean_obj_tag(v_a_3550_) == 1)
{
lean_object* v_val_3551_; lean_object* v___x_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; 
v_val_3551_ = lean_ctor_get(v_a_3550_, 0);
v___x_3552_ = lean_box(0);
v___x_3553_ = lean_unsigned_to_nat(0u);
v___x_3554_ = lean_array_get_borrowed(v___x_3552_, v_val_3551_, v___x_3553_);
if (lean_obj_tag(v___x_3554_) == 1)
{
lean_object* v_val_3555_; lean_object* v___x_3556_; 
v_val_3555_ = lean_ctor_get(v___x_3554_, 0);
v___x_3556_ = lean_array_get_borrowed(v___x_3552_, v___x_3532_, v_val_3555_);
if (!lean_is_scalar(v___x_3556_))
{
lean_object* v___x_3564_; 
lean_inc_ref(v___x_3556_);
v___x_3564_ = lean_array_push(v_b_3536_, v___x_3556_);
v_a_3543_ = v___x_3564_;
goto v___jp_3542_;
}
else
{
lean_object* v___x_3557_; lean_object* v___y_3558_; uint8_t v___y_3559_; 
lean_dec_ref(v_b_3536_);
v___x_3557_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__2);
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__2(v___x_3557_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_);
v___y_3558_ = _res.v0;
v___y_3559_ = _res.v1;
}
if (v___y_3559_ == 0)
{
if (lean_obj_tag(v___y_3558_) == 0)
{
lean_object* v_a_3560_; uint8_t v_tag_3561_; 
v_a_3560_ = lean_ctor_get(v___y_3558_, 0);
lean_inc(v_a_3560_);
lean_dec_ref_known(v___y_3558_, 1);
v_tag_3561_ = 0;
struct lean_results_1 _res = {v_a_3560_, v_tag_3561_};
return _res;
}
else
{
lean_object* v_a_3562_; 
v_a_3562_ = lean_ctor_get(v___y_3558_, 0);
lean_inc(v_a_3562_);
lean_dec_ref_known(v___y_3558_, 1);
v_a_3543_ = v_a_3562_;
goto v___jp_3542_;
}
}
else
{
uint8_t v_tag_3563_; 
v_tag_3563_ = 1;
struct lean_results_1 _res = {v___y_3558_, v_tag_3563_};
return _res;
}
}
}
else
{
lean_object* v___x_3565_; lean_object* v___y_3566_; uint8_t v___y_3567_; 
v___x_3565_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__4);
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6(v___x_3565_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_);
v___y_3566_ = _res.v0;
v___y_3567_ = _res.v1;
}
if (v___y_3567_ == 0)
{
lean_dec(v___y_3566_);
v_a_3543_ = v_b_3536_;
goto v___jp_3542_;
}
else
{
uint8_t v_tag_3568_; 
lean_dec_ref(v_b_3536_);
v_tag_3568_ = 1;
struct lean_results_1 _res = {v___y_3566_, v_tag_3568_};
return _res;
}
}
}
else
{
lean_object* v___x_3569_; lean_object* v___x_3570_; 
v___x_3569_ = lean_box(0);
v___x_3570_ = lean_array_push(v_b_3536_, v___x_3569_);
v_a_3543_ = v___x_3570_;
goto v___jp_3542_;
}
}
v___jp_3542_:
{
size_t v___x_3544_; size_t v___x_3545_; 
v___x_3544_ = ((size_t)1ULL);
v___x_3545_ = lean_usize_add(v_i_3535_, v___x_3544_);
v_i_3535_ = v___x_3545_;
v_b_3536_ = v_a_3543_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___boxed(lean_object* v___x_3571_, lean_object* v_as_3572_, lean_object* v_sz_3573_, lean_object* v_i_3574_, lean_object* v_b_3575_, lean_object* v___y_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_){
_start:
{
size_t v_sz_boxed_3581_; size_t v_i_boxed_3582_; lean_object* v_res_3583_; 
v_sz_boxed_3581_ = lean_unbox_usize(v_sz_3573_);
lean_dec(v_sz_3573_);
v_i_boxed_3582_ = lean_unbox_usize(v_i_3574_);
lean_dec(v_i_3574_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3(v___x_3571_, v_as_3572_, v_sz_boxed_3581_, v_i_boxed_3582_, v_b_3575_, v___y_3576_, v___y_3577_, v___y_3578_, v___y_3579_);
v_res_3583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3583_, 0, _res.v0);
}
lean_dec(v___y_3579_);
lean_dec_ref(v___y_3578_);
lean_dec(v___y_3577_);
lean_dec_ref(v___y_3576_);
lean_dec_ref(v_as_3572_);
lean_dec_ref(v___x_3571_);
return v_res_3583_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg(lean_object* v_upperBound_3586_, lean_object* v___x_3587_, lean_object* v___x_3588_, lean_object* v_a_3589_, lean_object* v_b_3590_, lean_object* v___y_3591_, lean_object* v___y_3592_, lean_object* v___y_3593_, lean_object* v___y_3594_){
_start:
{
uint8_t v___x_3596_; 
v___x_3596_ = lean_nat_dec_lt(v_a_3589_, v_upperBound_3586_);
if (v___x_3596_ == 0)
{
uint8_t v_tag_3597_; 
lean_dec(v_a_3589_);
v_tag_3597_ = 0;
struct lean_results_1 _res = {v_b_3590_, v_tag_3597_};
return _res;
}
else
{
lean_object* v___x_3598_; lean_object* v___x_3599_; size_t v_sz_3600_; size_t v___x_3601_; lean_object* v___y_3602_; uint8_t v___y_3603_; 
v___x_3598_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___closed__0));
v___x_3599_ = lean_array_fget_borrowed(v___x_3587_, v_a_3589_);
v_sz_3600_ = lean_array_size(v___x_3599_);
v___x_3601_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3(v___x_3588_, v___x_3599_, v_sz_3600_, v___x_3601_, v___x_3598_, v___y_3591_, v___y_3592_, v___y_3593_, v___y_3594_);
v___y_3602_ = _res.v0;
v___y_3603_ = _res.v1;
}
if (v___y_3603_ == 0)
{
lean_object* v___x_3604_; lean_object* v___x_3605_; lean_object* v___x_3606_; 
v___x_3604_ = lean_array_push(v_b_3590_, v___y_3602_);
v___x_3605_ = lean_unsigned_to_nat(1u);
v___x_3606_ = lean_nat_add(v_a_3589_, v___x_3605_);
lean_dec(v_a_3589_);
v_a_3589_ = v___x_3606_;
v_b_3590_ = v___x_3604_;
goto _start;
}
else
{
uint8_t v_tag_3609_; 
lean_dec_ref(v_b_3590_);
lean_dec(v_a_3589_);
v_tag_3609_ = 1;
struct lean_results_1 _res = {v___y_3602_, v_tag_3609_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___boxed(lean_object* v_upperBound_3610_, lean_object* v___x_3611_, lean_object* v___x_3612_, lean_object* v_a_3613_, lean_object* v_b_3614_, lean_object* v___y_3615_, lean_object* v___y_3616_, lean_object* v___y_3617_, lean_object* v___y_3618_, lean_object* v___y_3619_){
_start:
{
lean_object* v_res_3620_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg(v_upperBound_3610_, v___x_3611_, v___x_3612_, v_a_3613_, v_b_3614_, v___y_3615_, v___y_3616_, v___y_3617_, v___y_3618_);
v_res_3620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3620_, 0, _res.v0);
}
lean_dec(v___y_3618_);
lean_dec_ref(v___y_3617_);
lean_dec(v___y_3616_);
lean_dec_ref(v___y_3615_);
lean_dec_ref(v___x_3612_);
lean_dec_ref(v___x_3611_);
lean_dec(v_upperBound_3610_);
return v_res_3620_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; 
v___x_3622_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__0));
v___x_3623_ = lean_unsigned_to_nat(8u);
v___x_3624_ = lean_unsigned_to_nat(281u);
v___x_3625_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__0));
v___x_3626_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_3627_ = l_mkPanicMessageWithDecl(v___x_3626_, v___x_3625_, v___x_3624_, v___x_3623_, v___x_3622_);
return v___x_3627_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg(lean_object* v_upperBound_3628_, lean_object* v_a_3629_, lean_object* v_b_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_, lean_object* v___y_3634_){
_start:
{
lean_object* v_a_3637_; uint8_t v___x_3642_; 
v___x_3642_ = lean_nat_dec_lt(v_a_3629_, v_upperBound_3628_);
if (v___x_3642_ == 0)
{
uint8_t v_tag_3643_; 
lean_dec(v_a_3629_);
v_tag_3643_ = 0;
struct lean_results_1 _res = {v_b_3630_, v_tag_3643_};
return _res;
}
else
{
lean_object* v_snd_3644_; lean_object* v_snd_3645_; lean_object* v_snd_3646_; lean_object* v_fst_3647_; lean_object* v___x_3649_; uint8_t v_isShared_3650_; uint8_t v_isSharedCheck_3758_; 
v_snd_3644_ = lean_ctor_get(v_b_3630_, 1);
lean_inc(v_snd_3644_);
v_snd_3645_ = lean_ctor_get(v_snd_3644_, 1);
lean_inc(v_snd_3645_);
v_snd_3646_ = lean_ctor_get(v_snd_3645_, 1);
lean_inc(v_snd_3646_);
v_fst_3647_ = lean_ctor_get(v_b_3630_, 0);
v_isSharedCheck_3758_ = !lean_is_exclusive(v_b_3630_);
if (v_isSharedCheck_3758_ == 0)
{
lean_object* v_unused_3759_; 
v_unused_3759_ = lean_ctor_get(v_b_3630_, 1);
lean_dec(v_unused_3759_);
v___x_3649_ = v_b_3630_;
v_isShared_3650_ = v_isSharedCheck_3758_;
goto v_resetjp_3648_;
}
else
{
lean_inc(v_fst_3647_);
lean_dec(v_b_3630_);
v___x_3649_ = lean_box(0);
v_isShared_3650_ = v_isSharedCheck_3758_;
goto v_resetjp_3648_;
}
v_resetjp_3648_:
{
lean_object* v_fst_3651_; lean_object* v___x_3653_; uint8_t v_isShared_3654_; uint8_t v_isSharedCheck_3756_; 
v_fst_3651_ = lean_ctor_get(v_snd_3644_, 0);
v_isSharedCheck_3756_ = !lean_is_exclusive(v_snd_3644_);
if (v_isSharedCheck_3756_ == 0)
{
lean_object* v_unused_3757_; 
v_unused_3757_ = lean_ctor_get(v_snd_3644_, 1);
lean_dec(v_unused_3757_);
v___x_3653_ = v_snd_3644_;
v_isShared_3654_ = v_isSharedCheck_3756_;
goto v_resetjp_3652_;
}
else
{
lean_inc(v_fst_3651_);
lean_dec(v_snd_3644_);
v___x_3653_ = lean_box(0);
v_isShared_3654_ = v_isSharedCheck_3756_;
goto v_resetjp_3652_;
}
v_resetjp_3652_:
{
lean_object* v_fst_3655_; lean_object* v___x_3657_; uint8_t v_isShared_3658_; uint8_t v_isSharedCheck_3754_; 
v_fst_3655_ = lean_ctor_get(v_snd_3645_, 0);
v_isSharedCheck_3754_ = !lean_is_exclusive(v_snd_3645_);
if (v_isSharedCheck_3754_ == 0)
{
lean_object* v_unused_3755_; 
v_unused_3755_ = lean_ctor_get(v_snd_3645_, 1);
lean_dec(v_unused_3755_);
v___x_3657_ = v_snd_3645_;
v_isShared_3658_ = v_isSharedCheck_3754_;
goto v_resetjp_3656_;
}
else
{
lean_inc(v_fst_3655_);
lean_dec(v_snd_3645_);
v___x_3657_ = lean_box(0);
v_isShared_3658_ = v_isSharedCheck_3754_;
goto v_resetjp_3656_;
}
v_resetjp_3656_:
{
lean_object* v_array_3659_; lean_object* v_start_3660_; lean_object* v_stop_3661_; uint8_t v___x_3662_; 
v_array_3659_ = lean_ctor_get(v_snd_3646_, 0);
v_start_3660_ = lean_ctor_get(v_snd_3646_, 1);
v_stop_3661_ = lean_ctor_get(v_snd_3646_, 2);
v___x_3662_ = lean_nat_dec_lt(v_start_3660_, v_stop_3661_);
if (v___x_3662_ == 0)
{
lean_object* v___x_3664_; 
lean_dec(v_a_3629_);
if (v_isShared_3658_ == 0)
{
v___x_3664_ = v___x_3657_;
goto v_reusejp_3663_;
}
else
{
lean_object* v_reuseFailAlloc_3672_; 
v_reuseFailAlloc_3672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3672_, 0, v_fst_3655_);
lean_ctor_set(v_reuseFailAlloc_3672_, 1, v_snd_3646_);
v___x_3664_ = v_reuseFailAlloc_3672_;
goto v_reusejp_3663_;
}
v_reusejp_3663_:
{
lean_object* v___x_3666_; 
if (v_isShared_3654_ == 0)
{
lean_ctor_set(v___x_3653_, 1, v___x_3664_);
v___x_3666_ = v___x_3653_;
goto v_reusejp_3665_;
}
else
{
lean_object* v_reuseFailAlloc_3671_; 
v_reuseFailAlloc_3671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3671_, 0, v_fst_3651_);
lean_ctor_set(v_reuseFailAlloc_3671_, 1, v___x_3664_);
v___x_3666_ = v_reuseFailAlloc_3671_;
goto v_reusejp_3665_;
}
v_reusejp_3665_:
{
lean_object* v___x_3668_; 
if (v_isShared_3650_ == 0)
{
lean_ctor_set(v___x_3649_, 1, v___x_3666_);
v___x_3668_ = v___x_3649_;
goto v_reusejp_3667_;
}
else
{
lean_object* v_reuseFailAlloc_3670_; 
v_reuseFailAlloc_3670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3670_, 0, v_fst_3647_);
lean_ctor_set(v_reuseFailAlloc_3670_, 1, v___x_3666_);
v___x_3668_ = v_reuseFailAlloc_3670_;
goto v_reusejp_3667_;
}
v_reusejp_3667_:
{
uint8_t v_tag_3669_; 
v_tag_3669_ = 0;
struct lean_results_1 _res = {v___x_3668_, v_tag_3669_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3674_; uint8_t v_isShared_3675_; uint8_t v_isSharedCheck_3750_; 
lean_inc(v_stop_3661_);
lean_inc(v_start_3660_);
lean_inc_ref(v_array_3659_);
v_isSharedCheck_3750_ = !lean_is_exclusive(v_snd_3646_);
if (v_isSharedCheck_3750_ == 0)
{
lean_object* v_unused_3751_; lean_object* v_unused_3752_; lean_object* v_unused_3753_; 
v_unused_3751_ = lean_ctor_get(v_snd_3646_, 2);
lean_dec(v_unused_3751_);
v_unused_3752_ = lean_ctor_get(v_snd_3646_, 1);
lean_dec(v_unused_3752_);
v_unused_3753_ = lean_ctor_get(v_snd_3646_, 0);
lean_dec(v_unused_3753_);
v___x_3674_ = v_snd_3646_;
v_isShared_3675_ = v_isSharedCheck_3750_;
goto v_resetjp_3673_;
}
else
{
lean_dec(v_snd_3646_);
v___x_3674_ = lean_box(0);
v_isShared_3675_ = v_isSharedCheck_3750_;
goto v_resetjp_3673_;
}
v_resetjp_3673_:
{
lean_object* v_array_3676_; lean_object* v_start_3677_; lean_object* v_stop_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3683_; 
v_array_3676_ = lean_ctor_get(v_fst_3655_, 0);
v_start_3677_ = lean_ctor_get(v_fst_3655_, 1);
v_stop_3678_ = lean_ctor_get(v_fst_3655_, 2);
v___x_3679_ = lean_array_fget(v_array_3659_, v_start_3660_);
v___x_3680_ = lean_unsigned_to_nat(1u);
v___x_3681_ = lean_nat_add(v_start_3660_, v___x_3680_);
lean_dec(v_start_3660_);
if (v_isShared_3675_ == 0)
{
lean_ctor_set(v___x_3674_, 1, v___x_3681_);
v___x_3683_ = v___x_3674_;
goto v_reusejp_3682_;
}
else
{
lean_object* v_reuseFailAlloc_3749_; 
v_reuseFailAlloc_3749_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3749_, 0, v_array_3659_);
lean_ctor_set(v_reuseFailAlloc_3749_, 1, v___x_3681_);
lean_ctor_set(v_reuseFailAlloc_3749_, 2, v_stop_3661_);
v___x_3683_ = v_reuseFailAlloc_3749_;
goto v_reusejp_3682_;
}
v_reusejp_3682_:
{
uint8_t v___x_3684_; 
v___x_3684_ = lean_nat_dec_lt(v_start_3677_, v_stop_3678_);
if (v___x_3684_ == 0)
{
lean_object* v___x_3686_; 
lean_dec(v___x_3679_);
lean_dec(v_a_3629_);
if (v_isShared_3658_ == 0)
{
lean_ctor_set(v___x_3657_, 1, v___x_3683_);
v___x_3686_ = v___x_3657_;
goto v_reusejp_3685_;
}
else
{
lean_object* v_reuseFailAlloc_3694_; 
v_reuseFailAlloc_3694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3694_, 0, v_fst_3655_);
lean_ctor_set(v_reuseFailAlloc_3694_, 1, v___x_3683_);
v___x_3686_ = v_reuseFailAlloc_3694_;
goto v_reusejp_3685_;
}
v_reusejp_3685_:
{
lean_object* v___x_3688_; 
if (v_isShared_3654_ == 0)
{
lean_ctor_set(v___x_3653_, 1, v___x_3686_);
v___x_3688_ = v___x_3653_;
goto v_reusejp_3687_;
}
else
{
lean_object* v_reuseFailAlloc_3693_; 
v_reuseFailAlloc_3693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3693_, 0, v_fst_3651_);
lean_ctor_set(v_reuseFailAlloc_3693_, 1, v___x_3686_);
v___x_3688_ = v_reuseFailAlloc_3693_;
goto v_reusejp_3687_;
}
v_reusejp_3687_:
{
lean_object* v___x_3690_; 
if (v_isShared_3650_ == 0)
{
lean_ctor_set(v___x_3649_, 1, v___x_3688_);
v___x_3690_ = v___x_3649_;
goto v_reusejp_3689_;
}
else
{
lean_object* v_reuseFailAlloc_3692_; 
v_reuseFailAlloc_3692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3692_, 0, v_fst_3647_);
lean_ctor_set(v_reuseFailAlloc_3692_, 1, v___x_3688_);
v___x_3690_ = v_reuseFailAlloc_3692_;
goto v_reusejp_3689_;
}
v_reusejp_3689_:
{
uint8_t v_tag_3691_; 
v_tag_3691_ = 0;
struct lean_results_1 _res = {v___x_3690_, v_tag_3691_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3696_; uint8_t v_isShared_3697_; uint8_t v_isSharedCheck_3745_; 
lean_inc(v_stop_3678_);
lean_inc(v_start_3677_);
lean_inc_ref(v_array_3676_);
v_isSharedCheck_3745_ = !lean_is_exclusive(v_fst_3655_);
if (v_isSharedCheck_3745_ == 0)
{
lean_object* v_unused_3746_; lean_object* v_unused_3747_; lean_object* v_unused_3748_; 
v_unused_3746_ = lean_ctor_get(v_fst_3655_, 2);
lean_dec(v_unused_3746_);
v_unused_3747_ = lean_ctor_get(v_fst_3655_, 1);
lean_dec(v_unused_3747_);
v_unused_3748_ = lean_ctor_get(v_fst_3655_, 0);
lean_dec(v_unused_3748_);
v___x_3696_ = v_fst_3655_;
v_isShared_3697_ = v_isSharedCheck_3745_;
goto v_resetjp_3695_;
}
else
{
lean_dec(v_fst_3655_);
v___x_3696_ = lean_box(0);
v_isShared_3697_ = v_isSharedCheck_3745_;
goto v_resetjp_3695_;
}
v_resetjp_3695_:
{
lean_object* v___x_3698_; lean_object* v___x_3700_; 
v___x_3698_ = lean_nat_add(v_start_3677_, v___x_3680_);
lean_dec(v_start_3677_);
if (v_isShared_3697_ == 0)
{
lean_ctor_set(v___x_3696_, 1, v___x_3698_);
v___x_3700_ = v___x_3696_;
goto v_reusejp_3699_;
}
else
{
lean_object* v_reuseFailAlloc_3744_; 
v_reuseFailAlloc_3744_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3744_, 0, v_array_3676_);
lean_ctor_set(v_reuseFailAlloc_3744_, 1, v___x_3698_);
lean_ctor_set(v_reuseFailAlloc_3744_, 2, v_stop_3678_);
v___x_3700_ = v_reuseFailAlloc_3744_;
goto v_reusejp_3699_;
}
v_reusejp_3699_:
{
if (lean_obj_tag(v___x_3679_) == 1)
{
lean_object* v_val_3701_; lean_object* v___x_3703_; uint8_t v_isShared_3704_; uint8_t v_isSharedCheck_3732_; 
v_val_3701_ = lean_ctor_get(v___x_3679_, 0);
v_isSharedCheck_3732_ = !lean_is_exclusive(v___x_3679_);
if (v_isSharedCheck_3732_ == 0)
{
v___x_3703_ = v___x_3679_;
v_isShared_3704_ = v_isSharedCheck_3732_;
goto v_resetjp_3702_;
}
else
{
lean_inc(v_val_3701_);
lean_dec(v___x_3679_);
v___x_3703_ = lean_box(0);
v_isShared_3704_ = v_isSharedCheck_3732_;
goto v_resetjp_3702_;
}
v_resetjp_3702_:
{
lean_object* v___x_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3710_; 
v___x_3705_ = lean_box(0);
v___x_3706_ = lean_unsigned_to_nat(0u);
v___x_3707_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___x_3708_ = lean_array_get(v___x_3705_, v_val_3701_, v___x_3706_);
lean_dec(v_val_3701_);
lean_inc(v_a_3629_);
if (v_isShared_3704_ == 0)
{
lean_ctor_set(v___x_3703_, 0, v_a_3629_);
v___x_3710_ = v___x_3703_;
goto v_reusejp_3709_;
}
else
{
lean_object* v_reuseFailAlloc_3731_; 
v_reuseFailAlloc_3731_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3731_, 0, v_a_3629_);
v___x_3710_ = v_reuseFailAlloc_3731_;
goto v_reusejp_3709_;
}
v_reusejp_3709_:
{
uint8_t v___x_3711_; 
v___x_3711_ = l_Option_instDecidableEq___redArg(v___x_3707_, v___x_3708_, v___x_3710_);
if (v___x_3711_ == 0)
{
lean_object* v___x_3712_; lean_object* v___y_3713_; uint8_t v___y_3714_; 
lean_dec_ref(v___x_3700_);
lean_dec_ref(v___x_3683_);
lean_del_object(v___x_3657_);
lean_del_object(v___x_3653_);
lean_dec(v_fst_3651_);
lean_del_object(v___x_3649_);
lean_dec(v_fst_3647_);
v___x_3712_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__1);
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__1(v___x_3712_, v___y_3631_, v___y_3632_, v___y_3633_, v___y_3634_);
v___y_3713_ = _res.v0;
v___y_3714_ = _res.v1;
}
if (v___y_3714_ == 0)
{
if (lean_obj_tag(v___y_3713_) == 0)
{
lean_object* v_a_3715_; uint8_t v_tag_3716_; 
lean_dec(v_a_3629_);
v_a_3715_ = lean_ctor_get(v___y_3713_, 0);
lean_inc(v_a_3715_);
lean_dec_ref_known(v___y_3713_, 1);
v_tag_3716_ = 0;
struct lean_results_1 _res = {v_a_3715_, v_tag_3716_};
return _res;
}
else
{
lean_object* v_a_3717_; 
v_a_3717_ = lean_ctor_get(v___y_3713_, 0);
lean_inc(v_a_3717_);
lean_dec_ref_known(v___y_3713_, 1);
v_a_3637_ = v_a_3717_;
goto v___jp_3636_;
}
}
else
{
uint8_t v_tag_3718_; 
lean_dec(v_a_3629_);
v_tag_3718_ = 1;
struct lean_results_1 _res = {v___y_3713_, v_tag_3718_};
return _res;
}
}
else
{
lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3723_; 
lean_inc(v_fst_3651_);
v___x_3719_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3719_, 0, v_fst_3651_);
v___x_3720_ = lean_array_push(v_fst_3647_, v___x_3719_);
v___x_3721_ = lean_nat_add(v_fst_3651_, v___x_3680_);
lean_dec(v_fst_3651_);
if (v_isShared_3658_ == 0)
{
lean_ctor_set(v___x_3657_, 1, v___x_3683_);
lean_ctor_set(v___x_3657_, 0, v___x_3700_);
v___x_3723_ = v___x_3657_;
goto v_reusejp_3722_;
}
else
{
lean_object* v_reuseFailAlloc_3730_; 
v_reuseFailAlloc_3730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3730_, 0, v___x_3700_);
lean_ctor_set(v_reuseFailAlloc_3730_, 1, v___x_3683_);
v___x_3723_ = v_reuseFailAlloc_3730_;
goto v_reusejp_3722_;
}
v_reusejp_3722_:
{
lean_object* v___x_3725_; 
if (v_isShared_3654_ == 0)
{
lean_ctor_set(v___x_3653_, 1, v___x_3723_);
lean_ctor_set(v___x_3653_, 0, v___x_3721_);
v___x_3725_ = v___x_3653_;
goto v_reusejp_3724_;
}
else
{
lean_object* v_reuseFailAlloc_3729_; 
v_reuseFailAlloc_3729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3729_, 0, v___x_3721_);
lean_ctor_set(v_reuseFailAlloc_3729_, 1, v___x_3723_);
v___x_3725_ = v_reuseFailAlloc_3729_;
goto v_reusejp_3724_;
}
v_reusejp_3724_:
{
lean_object* v___x_3727_; 
if (v_isShared_3650_ == 0)
{
lean_ctor_set(v___x_3649_, 1, v___x_3725_);
lean_ctor_set(v___x_3649_, 0, v___x_3720_);
v___x_3727_ = v___x_3649_;
goto v_reusejp_3726_;
}
else
{
lean_object* v_reuseFailAlloc_3728_; 
v_reuseFailAlloc_3728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3728_, 0, v___x_3720_);
lean_ctor_set(v_reuseFailAlloc_3728_, 1, v___x_3725_);
v___x_3727_ = v_reuseFailAlloc_3728_;
goto v_reusejp_3726_;
}
v_reusejp_3726_:
{
v_a_3637_ = v___x_3727_;
goto v___jp_3636_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3736_; 
lean_dec(v___x_3679_);
v___x_3733_ = lean_box(0);
v___x_3734_ = lean_array_push(v_fst_3647_, v___x_3733_);
if (v_isShared_3658_ == 0)
{
lean_ctor_set(v___x_3657_, 1, v___x_3683_);
lean_ctor_set(v___x_3657_, 0, v___x_3700_);
v___x_3736_ = v___x_3657_;
goto v_reusejp_3735_;
}
else
{
lean_object* v_reuseFailAlloc_3743_; 
v_reuseFailAlloc_3743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3743_, 0, v___x_3700_);
lean_ctor_set(v_reuseFailAlloc_3743_, 1, v___x_3683_);
v___x_3736_ = v_reuseFailAlloc_3743_;
goto v_reusejp_3735_;
}
v_reusejp_3735_:
{
lean_object* v___x_3738_; 
if (v_isShared_3654_ == 0)
{
lean_ctor_set(v___x_3653_, 1, v___x_3736_);
v___x_3738_ = v___x_3653_;
goto v_reusejp_3737_;
}
else
{
lean_object* v_reuseFailAlloc_3742_; 
v_reuseFailAlloc_3742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3742_, 0, v_fst_3651_);
lean_ctor_set(v_reuseFailAlloc_3742_, 1, v___x_3736_);
v___x_3738_ = v_reuseFailAlloc_3742_;
goto v_reusejp_3737_;
}
v_reusejp_3737_:
{
lean_object* v___x_3740_; 
if (v_isShared_3650_ == 0)
{
lean_ctor_set(v___x_3649_, 1, v___x_3738_);
lean_ctor_set(v___x_3649_, 0, v___x_3734_);
v___x_3740_ = v___x_3649_;
goto v_reusejp_3739_;
}
else
{
lean_object* v_reuseFailAlloc_3741_; 
v_reuseFailAlloc_3741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3741_, 0, v___x_3734_);
lean_ctor_set(v_reuseFailAlloc_3741_, 1, v___x_3738_);
v___x_3740_ = v_reuseFailAlloc_3741_;
goto v_reusejp_3739_;
}
v_reusejp_3739_:
{
v_a_3637_ = v___x_3740_;
goto v___jp_3636_;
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
}
}
}
}
v___jp_3636_:
{
lean_object* v___x_3638_; lean_object* v___x_3639_; 
v___x_3638_ = lean_unsigned_to_nat(1u);
v___x_3639_ = lean_nat_add(v_a_3629_, v___x_3638_);
lean_dec(v_a_3629_);
v_a_3629_ = v___x_3639_;
v_b_3630_ = v_a_3637_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___boxed(lean_object* v_upperBound_3760_, lean_object* v_a_3761_, lean_object* v_b_3762_, lean_object* v___y_3763_, lean_object* v___y_3764_, lean_object* v___y_3765_, lean_object* v___y_3766_, lean_object* v___y_3767_){
_start:
{
lean_object* v_res_3768_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg(v_upperBound_3760_, v_a_3761_, v_b_3762_, v___y_3763_, v___y_3764_, v___y_3765_, v___y_3766_);
v_res_3768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3768_, 0, _res.v0);
}
lean_dec(v___y_3766_);
lean_dec_ref(v___y_3765_);
lean_dec(v___y_3764_);
lean_dec_ref(v___y_3763_);
lean_dec(v_upperBound_3760_);
return v_res_3768_;
}
}
static lean_object* _init_l_Lean_Elab_getFixedParamPerms___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3770_; lean_object* v___x_3771_; lean_object* v___x_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; lean_object* v___x_3775_; 
v___x_3770_ = ((lean_object*)(l_Lean_Elab_getFixedParamPerms___lam__0___closed__0));
v___x_3771_ = lean_unsigned_to_nat(4u);
v___x_3772_ = lean_unsigned_to_nat(275u);
v___x_3773_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__0));
v___x_3774_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_3775_ = l_mkPanicMessageWithDecl(v___x_3774_, v___x_3773_, v___x_3772_, v___x_3771_, v___x_3770_);
return v___x_3775_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getFixedParamPerms___lam__0(lean_object* v_a_3776_, lean_object* v___x_3777_, lean_object* v___x_3778_, lean_object* v_xs_3779_, lean_object* v_x_3780_, lean_object* v___y_3781_, lean_object* v___y_3782_, lean_object* v___y_3783_, lean_object* v___y_3784_){
_start:
{
lean_object* v_graph_3786_; lean_object* v_revDeps_3787_; lean_object* v___x_3789_; uint8_t v_isShared_3790_; uint8_t v_isSharedCheck_3821_; 
v_graph_3786_ = lean_ctor_get(v_a_3776_, 0);
v_revDeps_3787_ = lean_ctor_get(v_a_3776_, 1);
v_isSharedCheck_3821_ = !lean_is_exclusive(v_a_3776_);
if (v_isSharedCheck_3821_ == 0)
{
v___x_3789_ = v_a_3776_;
v_isShared_3790_ = v_isSharedCheck_3821_;
goto v_resetjp_3788_;
}
else
{
lean_inc(v_revDeps_3787_);
lean_inc(v_graph_3786_);
lean_dec(v_a_3776_);
v___x_3789_ = lean_box(0);
v_isShared_3790_ = v_isSharedCheck_3821_;
goto v_resetjp_3788_;
}
v_resetjp_3788_:
{
lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; uint8_t v___x_3794_; 
v___x_3791_ = lean_array_get_borrowed(v___x_3777_, v_graph_3786_, v___x_3778_);
v___x_3792_ = lean_array_get_size(v_xs_3779_);
v___x_3793_ = lean_array_get_size(v___x_3791_);
v___x_3794_ = lean_nat_dec_eq(v___x_3792_, v___x_3793_);
if (v___x_3794_ == 0)
{
lean_object* v___x_3795_; 
lean_del_object(v___x_3789_);
lean_dec_ref(v_revDeps_3787_);
lean_dec_ref(v_graph_3786_);
lean_dec_ref(v_xs_3779_);
lean_dec(v___x_3778_);
v___x_3795_ = lean_obj_once(&l_Lean_Elab_getFixedParamPerms___lam__0___closed__1, &l_Lean_Elab_getFixedParamPerms___lam__0___closed__1_once, _init_l_Lean_Elab_getFixedParamPerms___lam__0___closed__1);
return l_panic___at___00Lean_Elab_getFixedParamPerms_spec__0(v___x_3795_, v___y_3781_, v___y_3782_, v___y_3783_, v___y_3784_);
}
else
{
lean_object* v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3802_; 
v___x_3798_ = lean_mk_empty_array_with_capacity(v___x_3778_);
lean_inc_n(v___x_3778_, 2);
v___x_3799_ = l_Array_toSubarray___redArg(v_xs_3779_, v___x_3778_, v___x_3792_);
lean_inc(v___x_3791_);
v___x_3800_ = l_Array_toSubarray___redArg(v___x_3791_, v___x_3778_, v___x_3793_);
if (v_isShared_3790_ == 0)
{
lean_ctor_set(v___x_3789_, 1, v___x_3800_);
lean_ctor_set(v___x_3789_, 0, v___x_3799_);
v___x_3802_ = v___x_3789_;
goto v_reusejp_3801_;
}
else
{
lean_object* v_reuseFailAlloc_3820_; 
v_reuseFailAlloc_3820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3820_, 0, v___x_3799_);
lean_ctor_set(v_reuseFailAlloc_3820_, 1, v___x_3800_);
v___x_3802_ = v_reuseFailAlloc_3820_;
goto v_reusejp_3801_;
}
v_reusejp_3801_:
{
lean_object* v___x_3803_; lean_object* v___x_3804_; lean_object* v___y_3805_; uint8_t v___y_3806_; 
lean_inc(v___x_3778_);
v___x_3803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3803_, 0, v___x_3778_);
lean_ctor_set(v___x_3803_, 1, v___x_3802_);
v___x_3804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3804_, 0, v___x_3798_);
lean_ctor_set(v___x_3804_, 1, v___x_3803_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg(v___x_3792_, v___x_3778_, v___x_3804_, v___y_3781_, v___y_3782_, v___y_3783_, v___y_3784_);
v___y_3805_ = _res.v0;
v___y_3806_ = _res.v1;
}
if (v___y_3806_ == 0)
{
lean_object* v_snd_3807_; lean_object* v_fst_3808_; lean_object* v_fst_3809_; lean_object* v___x_3810_; lean_object* v___x_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; lean_object* v___y_3814_; uint8_t v___y_3815_; 
v_snd_3807_ = lean_ctor_get(v___y_3805_, 1);
lean_inc(v_snd_3807_);
v_fst_3808_ = lean_ctor_get(v___y_3805_, 0);
lean_inc_n(v_fst_3808_, 2);
lean_dec(v___y_3805_);
v_fst_3809_ = lean_ctor_get(v_snd_3807_, 0);
lean_inc(v_fst_3809_);
lean_dec(v_snd_3807_);
v___x_3810_ = lean_unsigned_to_nat(1u);
v___x_3811_ = lean_array_get_size(v_graph_3786_);
v___x_3812_ = lean_mk_empty_array_with_capacity(v___x_3810_);
v___x_3813_ = lean_array_push(v___x_3812_, v_fst_3808_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg(v___x_3811_, v_graph_3786_, v_fst_3808_, v___x_3810_, v___x_3813_, v___y_3781_, v___y_3782_, v___y_3783_, v___y_3784_);
v___y_3814_ = _res.v0;
v___y_3815_ = _res.v1;
}
lean_dec(v_fst_3808_);
lean_dec_ref(v_graph_3786_);
if (v___y_3815_ == 0)
{
lean_object* v___x_3816_; uint8_t v_tag_3817_; 
v___x_3816_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3816_, 0, v_fst_3809_);
lean_ctor_set(v___x_3816_, 1, v___y_3814_);
lean_ctor_set(v___x_3816_, 2, v_revDeps_3787_);
v_tag_3817_ = 0;
struct lean_results_1 _res = {v___x_3816_, v_tag_3817_};
return _res;
}
else
{
uint8_t v_tag_3818_; 
lean_dec(v_fst_3809_);
lean_dec_ref(v_revDeps_3787_);
v_tag_3818_ = 1;
struct lean_results_1 _res = {v___y_3814_, v_tag_3818_};
return _res;
}
}
else
{
uint8_t v_tag_3819_; 
lean_dec_ref(v_revDeps_3787_);
lean_dec_ref(v_graph_3786_);
v_tag_3819_ = 1;
struct lean_results_1 _res = {v___y_3805_, v_tag_3819_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamPerms___lam__0___boxed(lean_object* v_a_3822_, lean_object* v___x_3823_, lean_object* v___x_3824_, lean_object* v_xs_3825_, lean_object* v_x_3826_, lean_object* v___y_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_){
_start:
{
lean_object* v_res_3832_; 
{
struct lean_results_1 _res = l_Lean_Elab_getFixedParamPerms___lam__0(v_a_3822_, v___x_3823_, v___x_3824_, v_xs_3825_, v_x_3826_, v___y_3827_, v___y_3828_, v___y_3829_, v___y_3830_);
v_res_3832_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3832_, 0, _res.v0);
}
lean_dec(v___y_3830_);
lean_dec_ref(v___y_3829_);
lean_dec(v___y_3828_);
lean_dec_ref(v___y_3827_);
lean_dec_ref(v_x_3826_);
lean_dec_ref(v___x_3823_);
return v_res_3832_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getFixedParamPerms(lean_object* v_preDefs_3833_, lean_object* v_a_3834_, lean_object* v_a_3835_, lean_object* v_a_3836_, lean_object* v_a_3837_){
_start:
{
lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v___y_3841_; uint8_t v___y_3842_; 
v___x_3839_ = l_Lean_Elab_instInhabitedPreDefinition_default;
v___x_3840_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
lean_inc_ref(v_preDefs_3833_);
{
struct lean_results_1 _res = l_Lean_Elab_getFixedParamsInfo(v_preDefs_3833_, v_a_3834_, v_a_3835_, v_a_3836_, v_a_3837_);
v___y_3841_ = _res.v0;
v___y_3842_ = _res.v1;
}
if (v___y_3842_ == 0)
{
lean_object* v___x_3843_; lean_object* v___x_3844_; lean_object* v_value_3845_; lean_object* v___f_3846_; uint8_t v___x_3847_; 
v___x_3843_ = lean_unsigned_to_nat(0u);
v___x_3844_ = lean_array_get(v___x_3839_, v_preDefs_3833_, v___x_3843_);
lean_dec_ref(v_preDefs_3833_);
v_value_3845_ = lean_ctor_get(v___x_3844_, 7);
lean_inc_ref(v_value_3845_);
lean_dec(v___x_3844_);
v___f_3846_ = lean_alloc_closure((void*)(l_Lean_Elab_getFixedParamPerms___lam__0___boxed), 10, 3);
lean_closure_set(v___f_3846_, 0, v___y_3841_);
lean_closure_set(v___f_3846_, 1, v___x_3840_);
lean_closure_set(v___f_3846_, 2, v___x_3843_);
v___x_3847_ = 0;
return l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(v_value_3845_, v___f_3846_, v___x_3847_, v_a_3834_, v_a_3835_, v_a_3836_, v_a_3837_);
}
else
{
uint8_t v_tag_3850_; 
lean_dec_ref(v_preDefs_3833_);
v_tag_3850_ = 1;
struct lean_results_1 _res = {v___y_3841_, v_tag_3850_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamPerms___boxed(lean_object* v_preDefs_3851_, lean_object* v_a_3852_, lean_object* v_a_3853_, lean_object* v_a_3854_, lean_object* v_a_3855_, lean_object* v_a_3856_){
_start:
{
lean_object* v_res_3857_; 
{
struct lean_results_1 _res = l_Lean_Elab_getFixedParamPerms(v_preDefs_3851_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_);
v_res_3857_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3857_, 0, _res.v0);
}
lean_dec(v_a_3855_);
lean_dec_ref(v_a_3854_);
lean_dec(v_a_3853_);
lean_dec_ref(v_a_3852_);
return v_res_3857_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4(lean_object* v_upperBound_3858_, lean_object* v___x_3859_, lean_object* v___x_3860_, lean_object* v_inst_3861_, lean_object* v_R_3862_, lean_object* v_a_3863_, lean_object* v_b_3864_, lean_object* v_c_3865_, lean_object* v___y_3866_, lean_object* v___y_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg(v_upperBound_3858_, v___x_3859_, v___x_3860_, v_a_3863_, v_b_3864_, v___y_3866_, v___y_3867_, v___y_3868_, v___y_3869_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___boxed(lean_object* v_upperBound_3873_, lean_object* v___x_3874_, lean_object* v___x_3875_, lean_object* v_inst_3876_, lean_object* v_R_3877_, lean_object* v_a_3878_, lean_object* v_b_3879_, lean_object* v_c_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_, lean_object* v___y_3884_, lean_object* v___y_3885_){
_start:
{
lean_object* v_res_3886_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4(v_upperBound_3873_, v___x_3874_, v___x_3875_, v_inst_3876_, v_R_3877_, v_a_3878_, v_b_3879_, v_c_3880_, v___y_3881_, v___y_3882_, v___y_3883_, v___y_3884_);
v_res_3886_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3886_, 0, _res.v0);
}
lean_dec(v___y_3884_);
lean_dec_ref(v___y_3883_);
lean_dec(v___y_3882_);
lean_dec_ref(v___y_3881_);
lean_dec_ref(v___x_3875_);
lean_dec_ref(v___x_3874_);
lean_dec(v_upperBound_3873_);
return v_res_3886_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5(lean_object* v_upperBound_3887_, lean_object* v_inst_3888_, lean_object* v_R_3889_, lean_object* v_a_3890_, lean_object* v_b_3891_, lean_object* v_c_3892_, lean_object* v___y_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg(v_upperBound_3887_, v_a_3890_, v_b_3891_, v___y_3893_, v___y_3894_, v___y_3895_, v___y_3896_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___boxed(lean_object* v_upperBound_3900_, lean_object* v_inst_3901_, lean_object* v_R_3902_, lean_object* v_a_3903_, lean_object* v_b_3904_, lean_object* v_c_3905_, lean_object* v___y_3906_, lean_object* v___y_3907_, lean_object* v___y_3908_, lean_object* v___y_3909_, lean_object* v___y_3910_){
_start:
{
lean_object* v_res_3911_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5(v_upperBound_3900_, v_inst_3901_, v_R_3902_, v_a_3903_, v_b_3904_, v_c_3905_, v___y_3906_, v___y_3907_, v___y_3908_, v___y_3909_);
v_res_3911_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3911_, 0, _res.v0);
}
lean_dec(v___y_3909_);
lean_dec_ref(v___y_3908_);
lean_dec(v___y_3907_);
lean_dec_ref(v___y_3906_);
lean_dec(v_upperBound_3900_);
return v_res_3911_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_FixedParamPerm_numFixed_spec__0(lean_object* v_as_3912_, size_t v_i_3913_, size_t v_stop_3914_, lean_object* v_b_3915_){
_start:
{
uint8_t v___x_3916_; 
v___x_3916_ = lean_usize_dec_eq(v_i_3913_, v_stop_3914_);
if (v___x_3916_ == 0)
{
size_t v___x_3917_; size_t v___x_3918_; lean_object* v___x_3919_; 
v___x_3917_ = ((size_t)1ULL);
v___x_3918_ = lean_usize_sub(v_i_3913_, v___x_3917_);
v___x_3919_ = lean_array_uget_borrowed(v_as_3912_, v___x_3918_);
if (!lean_is_scalar(v___x_3919_))
{
lean_object* v___x_3921_; lean_object* v___x_3922_; 
v___x_3921_ = lean_unsigned_to_nat(1u);
v___x_3922_ = lean_nat_add(v_b_3915_, v___x_3921_);
lean_dec(v_b_3915_);
v_i_3913_ = v___x_3918_;
v_b_3915_ = v___x_3922_;
goto _start;
}
else
{
v_i_3913_ = v___x_3918_;
goto _start;
}
}
else
{
return v_b_3915_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_FixedParamPerm_numFixed_spec__0___boxed(lean_object* v_as_3924_, lean_object* v_i_3925_, lean_object* v_stop_3926_, lean_object* v_b_3927_){
_start:
{
size_t v_i_boxed_3928_; size_t v_stop_boxed_3929_; lean_object* v_res_3930_; 
v_i_boxed_3928_ = lean_unbox_usize(v_i_3925_);
lean_dec(v_i_3925_);
v_stop_boxed_3929_ = lean_unbox_usize(v_stop_3926_);
lean_dec(v_stop_3926_);
v_res_3930_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_FixedParamPerm_numFixed_spec__0(v_as_3924_, v_i_boxed_3928_, v_stop_boxed_3929_, v_b_3927_);
lean_dec_ref(v_as_3924_);
return v_res_3930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_numFixed(lean_object* v_perm_3931_){
_start:
{
lean_object* v___x_3932_; lean_object* v___x_3933_; uint8_t v___x_3934_; 
v___x_3932_ = lean_unsigned_to_nat(0u);
v___x_3933_ = lean_array_get_size(v_perm_3931_);
v___x_3934_ = lean_nat_dec_lt(v___x_3932_, v___x_3933_);
if (v___x_3934_ == 0)
{
return v___x_3932_;
}
else
{
size_t v___x_3935_; size_t v___x_3936_; lean_object* v___x_3937_; 
v___x_3935_ = lean_usize_of_nat(v___x_3933_);
v___x_3936_ = ((size_t)0ULL);
v___x_3937_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_FixedParamPerm_numFixed_spec__0(v_perm_3931_, v___x_3935_, v___x_3936_, v___x_3932_);
return v___x_3937_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_numFixed___boxed(lean_object* v_perm_3938_){
_start:
{
lean_object* v_res_3939_; 
v_res_3939_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_3938_);
lean_dec_ref(v_perm_3938_);
return v_res_3939_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_FixedParamPerm_isFixed(lean_object* v_perm_3940_, lean_object* v_i_3941_){
_start:
{
lean_object* v___x_3942_; uint8_t v___x_3943_; 
v___x_3942_ = lean_array_get_size(v_perm_3940_);
v___x_3943_ = lean_nat_dec_lt(v_i_3941_, v___x_3942_);
if (v___x_3943_ == 0)
{
return v___x_3943_;
}
else
{
lean_object* v___x_3944_; 
v___x_3944_ = lean_array_fget_borrowed(v_perm_3940_, v_i_3941_);
if (!lean_is_scalar(v___x_3944_))
{
return v___x_3943_;
}
else
{
uint8_t v___x_3945_; 
v___x_3945_ = 0;
return v___x_3945_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_isFixed___boxed(lean_object* v_perm_3946_, lean_object* v_i_3947_){
_start:
{
uint8_t v_res_3948_; lean_object* v_r_3949_; 
v_res_3948_ = l_Lean_Elab_FixedParamPerm_isFixed(v_perm_3946_, v_i_3947_);
lean_dec(v_i_3947_);
lean_dec_ref(v_perm_3946_);
v_r_3949_ = lean_box(v_res_3948_);
return v_r_3949_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(lean_object* v_msg_3950_, lean_object* v___y_3951_, lean_object* v___y_3952_, lean_object* v___y_3953_, lean_object* v___y_3954_){
_start:
{
lean_object* v___f_3956_; lean_object* v___x_709__overap_3957_; lean_object* v___x_3958_; 
v___f_3956_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_709__overap_3957_ = lean_panic_fn_borrowed(v___f_3956_, v_msg_3950_);
lean_inc(v___y_3954_);
lean_inc_ref(v___y_3953_);
lean_inc(v___y_3952_);
lean_inc_ref(v___y_3951_);
v___x_3958_ = lean_apply_5(v___x_709__overap_3957_, v___y_3951_, v___y_3952_, v___y_3953_, v___y_3954_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3958_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3958_);
lean_dec_ref(v___x_3958_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg___boxed(lean_object* v_msg_3959_, lean_object* v___y_3960_, lean_object* v___y_3961_, lean_object* v___y_3962_, lean_object* v___y_3963_, lean_object* v___y_3964_){
_start:
{
lean_object* v_res_3965_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v_msg_3959_, v___y_3960_, v___y_3961_, v___y_3962_, v___y_3963_);
v_res_3965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3965_, 0, _res.v0);
}
lean_dec(v___y_3963_);
lean_dec_ref(v___y_3962_);
lean_dec(v___y_3961_);
lean_dec_ref(v___y_3960_);
return v_res_3965_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0(lean_object* v_00_u03b1_3966_, lean_object* v_msg_3967_, lean_object* v___y_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_){
_start:
{
return l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v_msg_3967_, v___y_3968_, v___y_3969_, v___y_3970_, v___y_3971_);
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___boxed(lean_object* v_00_u03b1_3975_, lean_object* v_msg_3976_, lean_object* v___y_3977_, lean_object* v___y_3978_, lean_object* v___y_3979_, lean_object* v___y_3980_, lean_object* v___y_3981_){
_start:
{
lean_object* v_res_3982_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0(v_00_u03b1_3975_, v_msg_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_);
v_res_3982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3982_, 0, _res.v0);
}
lean_dec(v___y_3980_);
lean_dec_ref(v___y_3979_);
lean_dec(v___y_3978_);
lean_dec_ref(v___y_3977_);
return v_res_3982_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(lean_object* v_type_3983_, lean_object* v_maxFVars_x3f_3984_, lean_object* v_k_3985_, uint8_t v_cleanupAnnotations_3986_, uint8_t v_whnfType_3987_, lean_object* v___y_3988_, lean_object* v___y_3989_, lean_object* v___y_3990_, lean_object* v___y_3991_){
_start:
{
lean_object* v___f_3993_; lean_object* v___y_3994_; uint8_t v___y_3995_; 
v___f_3993_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_3993_, 0, v_k_3985_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_3983_, v_maxFVars_x3f_3984_, v___f_3993_, v_cleanupAnnotations_3986_, v_whnfType_3987_, v___y_3988_, v___y_3989_, v___y_3990_, v___y_3991_);
v___y_3994_ = _res.v0;
v___y_3995_ = _res.v1;
}
if (v___y_3995_ == 0)
{
uint8_t v_tag_3996_; 
v_tag_3996_ = 0;
struct lean_results_1 _res = {v___y_3994_, v_tag_3996_};
return _res;
}
else
{
uint8_t v_tag_3997_; 
v_tag_3997_ = 1;
struct lean_results_1 _res = {v___y_3994_, v_tag_3997_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg___boxed(lean_object* v_type_3998_, lean_object* v_maxFVars_x3f_3999_, lean_object* v_k_4000_, lean_object* v_cleanupAnnotations_4001_, lean_object* v_whnfType_4002_, lean_object* v___y_4003_, lean_object* v___y_4004_, lean_object* v___y_4005_, lean_object* v___y_4006_, lean_object* v___y_4007_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_4008_; uint8_t v_whnfType_boxed_4009_; lean_object* v_res_4010_; 
v_cleanupAnnotations_boxed_4008_ = lean_unbox(v_cleanupAnnotations_4001_);
v_whnfType_boxed_4009_ = lean_unbox(v_whnfType_4002_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(v_type_3998_, v_maxFVars_x3f_3999_, v_k_4000_, v_cleanupAnnotations_boxed_4008_, v_whnfType_boxed_4009_, v___y_4003_, v___y_4004_, v___y_4005_, v___y_4006_);
v_res_4010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4010_, 0, _res.v0);
}
lean_dec(v___y_4006_);
lean_dec_ref(v___y_4005_);
lean_dec(v___y_4004_);
lean_dec_ref(v___y_4003_);
return v_res_4010_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1(lean_object* v_00_u03b1_4011_, lean_object* v_type_4012_, lean_object* v_maxFVars_x3f_4013_, lean_object* v_k_4014_, uint8_t v_cleanupAnnotations_4015_, uint8_t v_whnfType_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(v_type_4012_, v_maxFVars_x3f_4013_, v_k_4014_, v_cleanupAnnotations_4015_, v_whnfType_4016_, v___y_4017_, v___y_4018_, v___y_4019_, v___y_4020_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___boxed(lean_object* v_00_u03b1_4024_, lean_object* v_type_4025_, lean_object* v_maxFVars_x3f_4026_, lean_object* v_k_4027_, lean_object* v_cleanupAnnotations_4028_, lean_object* v_whnfType_4029_, lean_object* v___y_4030_, lean_object* v___y_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_4035_; uint8_t v_whnfType_boxed_4036_; lean_object* v_res_4037_; 
v_cleanupAnnotations_boxed_4035_ = lean_unbox(v_cleanupAnnotations_4028_);
v_whnfType_boxed_4036_ = lean_unbox(v_whnfType_4029_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1(v_00_u03b1_4024_, v_type_4025_, v_maxFVars_x3f_4026_, v_k_4027_, v_cleanupAnnotations_boxed_4035_, v_whnfType_boxed_4036_, v___y_4030_, v___y_4031_, v___y_4032_, v___y_4033_);
v_res_4037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4037_, 0, _res.v0);
}
lean_dec(v___y_4033_);
lean_dec_ref(v___y_4032_);
lean_dec(v___y_4031_);
lean_dec_ref(v___y_4030_);
return v_res_4037_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__2(void){
_start:
{
lean_object* v___x_4040_; lean_object* v___x_4041_; lean_object* v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; 
v___x_4040_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__1));
v___x_4041_ = lean_unsigned_to_nat(6u);
v___x_4042_ = lean_unsigned_to_nat(329u);
v___x_4043_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__0));
v___x_4044_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4045_ = l_mkPanicMessageWithDecl(v___x_4044_, v___x_4043_, v___x_4042_, v___x_4041_, v___x_4040_);
return v___x_4045_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4049_; lean_object* v___x_4050_; lean_object* v___x_4051_; lean_object* v___x_4052_; lean_object* v___x_4053_; lean_object* v___x_4054_; 
v___x_4049_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__0));
v___x_4050_ = lean_unsigned_to_nat(8u);
v___x_4051_ = lean_unsigned_to_nat(322u);
v___x_4052_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__0));
v___x_4053_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4054_ = l_mkPanicMessageWithDecl(v___x_4053_, v___x_4052_, v___x_4051_, v___x_4050_, v___x_4049_);
return v___x_4054_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4056_; lean_object* v___x_4057_; lean_object* v___x_4058_; lean_object* v___x_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; 
v___x_4056_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__2));
v___x_4057_ = lean_unsigned_to_nat(8u);
v___x_4058_ = lean_unsigned_to_nat(325u);
v___x_4059_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__0));
v___x_4060_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4061_ = l_mkPanicMessageWithDecl(v___x_4060_, v___x_4059_, v___x_4058_, v___x_4057_, v___x_4056_);
return v___x_4061_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__5(void){
_start:
{
lean_object* v___x_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; lean_object* v___x_4066_; lean_object* v___x_4067_; lean_object* v___x_4068_; 
v___x_4063_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__4));
v___x_4064_ = lean_unsigned_to_nat(8u);
v___x_4065_ = lean_unsigned_to_nat(324u);
v___x_4066_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__0));
v___x_4067_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4068_ = l_mkPanicMessageWithDecl(v___x_4067_, v___x_4066_, v___x_4065_, v___x_4064_, v___x_4063_);
return v___x_4068_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0(lean_object* v___x_4069_, lean_object* v___x_4070_, lean_object* v_xs_4071_, lean_object* v_val_4072_, lean_object* v_i_4073_, lean_object* v_perm_4074_, lean_object* v_k_4075_, lean_object* v_xs_x27_4076_, lean_object* v_type_4077_, lean_object* v___y_4078_, lean_object* v___y_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_){
_start:
{
lean_object* v___x_4083_; uint8_t v___x_4084_; 
v___x_4083_ = lean_array_get_size(v_xs_x27_4076_);
v___x_4084_ = lean_nat_dec_eq(v___x_4083_, v___x_4069_);
if (v___x_4084_ == 0)
{
lean_object* v___x_4085_; 
lean_dec_ref(v_type_4077_);
lean_dec_ref(v_k_4075_);
lean_dec_ref(v_perm_4074_);
lean_dec_ref(v_xs_4071_);
v___x_4085_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__1, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__1);
return l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v___x_4085_, v___y_4078_, v___y_4079_, v___y_4080_, v___y_4081_);
}
else
{
lean_object* v___x_4088_; lean_object* v_x_4089_; lean_object* v___x_4090_; 
v___x_4088_ = lean_unsigned_to_nat(0u);
v_x_4089_ = lean_array_get_borrowed(v___x_4070_, v_xs_x27_4076_, v___x_4088_);
lean_inc(v_x_4089_);
v___x_4090_ = lean_infer_type(v_x_4089_, v___y_4078_, v___y_4079_, v___y_4080_, v___y_4081_);
if (lean_ptr_tag(v___x_4090_) == 0)
{
lean_object* v_a_4091_; uint8_t v___x_4092_; 
v_a_4091_ = lean_ctor_get(v___x_4090_, 0);
lean_inc(v_a_4091_);
lean_dec_ref_known(v___x_4090_, 1);
v___x_4092_ = l_Lean_Expr_hasLooseBVars(v_a_4091_);
lean_dec(v_a_4091_);
if (v___x_4092_ == 0)
{
lean_object* v___x_4093_; uint8_t v___x_4094_; 
v___x_4093_ = lean_array_get_size(v_xs_4071_);
v___x_4094_ = lean_nat_dec_lt(v_val_4072_, v___x_4093_);
if (v___x_4094_ == 0)
{
lean_object* v___x_4095_; 
lean_dec_ref(v_type_4077_);
lean_dec_ref(v_k_4075_);
lean_dec_ref(v_perm_4074_);
lean_dec_ref(v_xs_4071_);
v___x_4095_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__3, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__3);
return l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v___x_4095_, v___y_4078_, v___y_4079_, v___y_4080_, v___y_4081_);
}
else
{
lean_object* v___x_4098_; lean_object* v___x_4099_; 
v___x_4098_ = lean_nat_add(v_i_4073_, v___x_4069_);
lean_inc(v_x_4089_);
v___x_4099_ = lean_array_set(v_xs_4071_, v_val_4072_, v_x_4089_);
return l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(v_perm_4074_, v_k_4075_, v___x_4098_, v_type_4077_, v___x_4099_, v___y_4078_, v___y_4079_, v___y_4080_, v___y_4081_);
}
}
else
{
lean_object* v___x_4102_; 
lean_dec_ref(v_type_4077_);
lean_dec_ref(v_k_4075_);
lean_dec_ref(v_perm_4074_);
lean_dec_ref(v_xs_4071_);
v___x_4102_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__5, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__5);
return l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v___x_4102_, v___y_4078_, v___y_4079_, v___y_4080_, v___y_4081_);
}
}
else
{
lean_object* v_a_4105_; uint8_t v_tag_4106_; 
lean_dec_ref(v_type_4077_);
lean_dec_ref(v_k_4075_);
lean_dec_ref(v_perm_4074_);
lean_dec_ref(v_xs_4071_);
v_a_4105_ = lean_ctor_get(v___x_4090_, 0);
lean_inc(v_a_4105_);
lean_dec_ref_known(v___x_4090_, 1);
v_tag_4106_ = 1;
struct lean_results_1 _res = {v_a_4105_, v_tag_4106_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___boxed(lean_object* v___x_4107_, lean_object* v___x_4108_, lean_object* v_xs_4109_, lean_object* v_val_4110_, lean_object* v_i_4111_, lean_object* v_perm_4112_, lean_object* v_k_4113_, lean_object* v_xs_x27_4114_, lean_object* v_type_4115_, lean_object* v___y_4116_, lean_object* v___y_4117_, lean_object* v___y_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_){
_start:
{
lean_object* v_res_4121_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0(v___x_4107_, v___x_4108_, v_xs_4109_, v_val_4110_, v_i_4111_, v_perm_4112_, v_k_4113_, v_xs_x27_4114_, v_type_4115_, v___y_4116_, v___y_4117_, v___y_4118_, v___y_4119_);
v_res_4121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4121_, 0, _res.v0);
}
lean_dec(v___y_4119_);
lean_dec_ref(v___y_4118_);
lean_dec(v___y_4117_);
lean_dec_ref(v___y_4116_);
lean_dec_ref(v_xs_x27_4114_);
lean_dec(v_i_4111_);
lean_dec(v_val_4110_);
lean_dec_ref(v___x_4108_);
lean_dec(v___x_4107_);
return v_res_4121_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(lean_object* v_perm_4122_, lean_object* v_k_4123_, lean_object* v_i_4124_, lean_object* v_type_4125_, lean_object* v_xs_4126_, lean_object* v_a_4127_, lean_object* v_a_4128_, lean_object* v_a_4129_, lean_object* v_a_4130_){
_start:
{
lean_object* v___x_4132_; uint8_t v___x_4133_; 
v___x_4132_ = lean_array_get_size(v_perm_4122_);
v___x_4133_ = lean_nat_dec_lt(v_i_4124_, v___x_4132_);
if (v___x_4133_ == 0)
{
lean_object* v___x_4134_; 
lean_dec_ref(v_type_4125_);
lean_dec(v_i_4124_);
lean_dec_ref(v_perm_4122_);
lean_inc(v_a_4130_);
lean_inc_ref(v_a_4129_);
lean_inc(v_a_4128_);
lean_inc_ref(v_a_4127_);
v___x_4134_ = lean_apply_6(v_k_4123_, v_xs_4126_, v_a_4127_, v_a_4128_, v_a_4129_, v_a_4130_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4134_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4134_);
lean_dec_ref(v___x_4134_);
return _res;
}
else
{
lean_object* v___x_4135_; 
v___x_4135_ = lean_array_fget_borrowed(v_perm_4122_, v_i_4124_);
if (!lean_is_scalar(v___x_4135_))
{
lean_object* v_val_4149_; lean_object* v___x_4150_; lean_object* v___x_4151_; lean_object* v___f_4152_; lean_object* v___x_4153_; uint8_t v___x_4154_; 
v_val_4149_ = lean_ctor_get(v___x_4135_, 0);
lean_inc(v_val_4149_);
v___x_4150_ = l_Lean_instInhabitedExpr;
v___x_4151_ = lean_unsigned_to_nat(1u);
v___f_4152_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___boxed), 14, 7);
lean_closure_set(v___f_4152_, 0, v___x_4151_);
lean_closure_set(v___f_4152_, 1, v___x_4150_);
lean_closure_set(v___f_4152_, 2, v_xs_4126_);
lean_closure_set(v___f_4152_, 3, v_val_4149_);
lean_closure_set(v___f_4152_, 4, v_i_4124_);
lean_closure_set(v___f_4152_, 5, v_perm_4122_);
lean_closure_set(v___f_4152_, 6, v_k_4123_);
v___x_4153_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__3));
v___x_4154_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(v_type_4125_, v___x_4153_, v___f_4152_, v___x_4133_, v___x_4154_, v_a_4127_, v_a_4128_, v_a_4129_, v_a_4130_);
}
else
{
lean_object* v___x_4136_; 
v___x_4136_ = lean_whnf(v_type_4125_, v_a_4127_, v_a_4128_, v_a_4129_, v_a_4130_);
if (lean_ptr_tag(v___x_4136_) == 0)
{
lean_object* v_a_4137_; uint8_t v___x_4138_; 
v_a_4137_ = lean_ctor_get(v___x_4136_, 0);
lean_inc(v_a_4137_);
lean_dec_ref_known(v___x_4136_, 1);
v___x_4138_ = l_Lean_Expr_isForall(v_a_4137_);
if (v___x_4138_ == 0)
{
lean_object* v___x_4139_; 
lean_dec(v_a_4137_);
lean_dec_ref(v_xs_4126_);
lean_dec(v_i_4124_);
lean_dec_ref(v_k_4123_);
lean_dec_ref(v_perm_4122_);
v___x_4139_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__2, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__2);
return l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v___x_4139_, v_a_4127_, v_a_4128_, v_a_4129_, v_a_4130_);
}
else
{
lean_object* v___x_4142_; lean_object* v___x_4143_; lean_object* v___x_4144_; 
v___x_4142_ = lean_unsigned_to_nat(1u);
v___x_4143_ = lean_nat_add(v_i_4124_, v___x_4142_);
lean_dec(v_i_4124_);
v___x_4144_ = l_Lean_Expr_bindingBody_x21(v_a_4137_);
lean_dec(v_a_4137_);
v_i_4124_ = v___x_4143_;
v_type_4125_ = v___x_4144_;
goto _start;
}
}
else
{
lean_object* v_a_4147_; uint8_t v_tag_4148_; 
lean_dec_ref(v_xs_4126_);
lean_dec(v_i_4124_);
lean_dec_ref(v_k_4123_);
lean_dec_ref(v_perm_4122_);
v_a_4147_ = lean_ctor_get(v___x_4136_, 0);
lean_inc(v_a_4147_);
lean_dec_ref_known(v___x_4136_, 1);
v_tag_4148_ = 1;
struct lean_results_1 _res = {v_a_4147_, v_tag_4148_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___boxed(lean_object* v_perm_4157_, lean_object* v_k_4158_, lean_object* v_i_4159_, lean_object* v_type_4160_, lean_object* v_xs_4161_, lean_object* v_a_4162_, lean_object* v_a_4163_, lean_object* v_a_4164_, lean_object* v_a_4165_, lean_object* v_a_4166_){
_start:
{
lean_object* v_res_4167_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(v_perm_4157_, v_k_4158_, v_i_4159_, v_type_4160_, v_xs_4161_, v_a_4162_, v_a_4163_, v_a_4164_, v_a_4165_);
v_res_4167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4167_, 0, _res.v0);
}
lean_dec(v_a_4165_);
lean_dec_ref(v_a_4164_);
lean_dec(v_a_4163_);
lean_dec_ref(v_a_4162_);
return v_res_4167_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go(lean_object* v_00_u03b1_4168_, lean_object* v_perm_4169_, lean_object* v_k_4170_, lean_object* v_i_4171_, lean_object* v_type_4172_, lean_object* v_xs_4173_, lean_object* v_a_4174_, lean_object* v_a_4175_, lean_object* v_a_4176_, lean_object* v_a_4177_){
_start:
{
return l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(v_perm_4169_, v_k_4170_, v_i_4171_, v_type_4172_, v_xs_4173_, v_a_4174_, v_a_4175_, v_a_4176_, v_a_4177_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___boxed(lean_object* v_00_u03b1_4181_, lean_object* v_perm_4182_, lean_object* v_k_4183_, lean_object* v_i_4184_, lean_object* v_type_4185_, lean_object* v_xs_4186_, lean_object* v_a_4187_, lean_object* v_a_4188_, lean_object* v_a_4189_, lean_object* v_a_4190_, lean_object* v_a_4191_){
_start:
{
lean_object* v_res_4192_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go(v_00_u03b1_4181_, v_perm_4182_, v_k_4183_, v_i_4184_, v_type_4185_, v_xs_4186_, v_a_4187_, v_a_4188_, v_a_4189_, v_a_4190_);
v_res_4192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4192_, 0, _res.v0);
}
lean_dec(v_a_4190_);
lean_dec_ref(v_a_4189_);
lean_dec(v_a_4188_);
lean_dec_ref(v_a_4187_);
return v_res_4192_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__0(void){
_start:
{
lean_object* v___x_4193_; lean_object* v___x_4194_; 
v___x_4193_ = lean_unsigned_to_nat(0u);
v___x_4194_ = l_Lean_Level_ofNat(v___x_4193_);
return v___x_4194_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__1(void){
_start:
{
lean_object* v___x_4195_; lean_object* v___x_4196_; 
v___x_4195_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__0, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__0_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__0);
v___x_4196_ = l_Lean_mkSort(v___x_4195_);
return v___x_4196_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg(lean_object* v_perm_4197_, lean_object* v_type_4198_, lean_object* v_k_4199_, lean_object* v_a_4200_, lean_object* v_a_4201_, lean_object* v_a_4202_, lean_object* v_a_4203_){
_start:
{
lean_object* v___x_4205_; lean_object* v___x_4206_; lean_object* v___x_4207_; lean_object* v___x_4208_; 
v___x_4205_ = lean_unsigned_to_nat(0u);
v___x_4206_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_4197_);
v___x_4207_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__1, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__1);
v___x_4208_ = lean_mk_array(v___x_4206_, v___x_4207_);
return l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(v_perm_4197_, v_k_4199_, v___x_4205_, v_type_4198_, v___x_4208_, v_a_4200_, v_a_4201_, v_a_4202_, v_a_4203_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___boxed(lean_object* v_perm_4211_, lean_object* v_type_4212_, lean_object* v_k_4213_, lean_object* v_a_4214_, lean_object* v_a_4215_, lean_object* v_a_4216_, lean_object* v_a_4217_, lean_object* v_a_4218_){
_start:
{
lean_object* v_res_4219_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg(v_perm_4211_, v_type_4212_, v_k_4213_, v_a_4214_, v_a_4215_, v_a_4216_, v_a_4217_);
v_res_4219_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4219_, 0, _res.v0);
}
lean_dec(v_a_4217_);
lean_dec_ref(v_a_4216_);
lean_dec(v_a_4215_);
lean_dec_ref(v_a_4214_);
return v_res_4219_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl(lean_object* v_00_u03b1_4220_, lean_object* v_perm_4221_, lean_object* v_type_4222_, lean_object* v_k_4223_, lean_object* v_a_4224_, lean_object* v_a_4225_, lean_object* v_a_4226_, lean_object* v_a_4227_){
_start:
{
return l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg(v_perm_4221_, v_type_4222_, v_k_4223_, v_a_4224_, v_a_4225_, v_a_4226_, v_a_4227_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___boxed(lean_object* v_00_u03b1_4231_, lean_object* v_perm_4232_, lean_object* v_type_4233_, lean_object* v_k_4234_, lean_object* v_a_4235_, lean_object* v_a_4236_, lean_object* v_a_4237_, lean_object* v_a_4238_, lean_object* v_a_4239_){
_start:
{
lean_object* v_res_4240_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl(v_00_u03b1_4231_, v_perm_4232_, v_type_4233_, v_k_4234_, v_a_4235_, v_a_4236_, v_a_4237_, v_a_4238_);
v_res_4240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4240_, 0, _res.v0);
}
lean_dec(v_a_4238_);
lean_dec_ref(v_a_4237_);
lean_dec(v_a_4236_);
lean_dec_ref(v_a_4235_);
return v_res_4240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__0(lean_object* v_k_4241_, lean_object* v_runInBase_4242_, lean_object* v_b_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_){
_start:
{
lean_object* v___x_4249_; lean_object* v___x_4250_; 
v___x_4249_ = lean_apply_1(v_k_4241_, v_b_4243_);
lean_inc(v___y_4247_);
lean_inc_ref(v___y_4246_);
lean_inc(v___y_4245_);
lean_inc_ref(v___y_4244_);
v___x_4250_ = lean_apply_7(v_runInBase_4242_, lean_box(0), v___x_4249_, v___y_4244_, v___y_4245_, v___y_4246_, v___y_4247_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4250_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4250_);
lean_dec_ref(v___x_4250_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__0___boxed(lean_object* v_k_4251_, lean_object* v_runInBase_4252_, lean_object* v_b_4253_, lean_object* v___y_4254_, lean_object* v___y_4255_, lean_object* v___y_4256_, lean_object* v___y_4257_, lean_object* v___y_4258_){
_start:
{
lean_object* v_res_4259_; 
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__0(v_k_4251_, v_runInBase_4252_, v_b_4253_, v___y_4254_, v___y_4255_, v___y_4256_, v___y_4257_);
v_res_4259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4259_, 0, _res.v0);
}
lean_dec(v___y_4257_);
lean_dec_ref(v___y_4256_);
lean_dec(v___y_4255_);
lean_dec_ref(v___y_4254_);
return v_res_4259_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__1(lean_object* v_k_4260_, lean_object* v_perm_4261_, lean_object* v_type_4262_, lean_object* v_runInBase_4263_, lean_object* v___y_4264_, lean_object* v___y_4265_, lean_object* v___y_4266_, lean_object* v___y_4267_){
_start:
{
lean_object* v___f_4269_; 
v___f_4269_ = lean_alloc_closure((void*)(l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_4269_, 0, v_k_4260_);
lean_closure_set(v___f_4269_, 1, v_runInBase_4263_);
return l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg(v_perm_4261_, v_type_4262_, v___f_4269_, v___y_4264_, v___y_4265_, v___y_4266_, v___y_4267_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__1___boxed(lean_object* v_k_4272_, lean_object* v_perm_4273_, lean_object* v_type_4274_, lean_object* v_runInBase_4275_, lean_object* v___y_4276_, lean_object* v___y_4277_, lean_object* v___y_4278_, lean_object* v___y_4279_, lean_object* v___y_4280_){
_start:
{
lean_object* v_res_4281_; 
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__1(v_k_4272_, v_perm_4273_, v_type_4274_, v_runInBase_4275_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_);
v_res_4281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4281_, 0, _res.v0);
}
lean_dec(v___y_4279_);
lean_dec_ref(v___y_4278_);
lean_dec(v___y_4277_);
lean_dec_ref(v___y_4276_);
return v_res_4281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg(lean_object* v_inst_4282_, lean_object* v_inst_4283_, lean_object* v_perm_4284_, lean_object* v_type_4285_, lean_object* v_k_4286_){
_start:
{
lean_object* v_toBind_4287_; lean_object* v_liftWith_4288_; lean_object* v_restoreM_4289_; lean_object* v___f_4290_; lean_object* v___x_4291_; lean_object* v___x_4292_; lean_object* v___x_4293_; 
v_toBind_4287_ = lean_ctor_get(v_inst_4283_, 1);
lean_inc(v_toBind_4287_);
lean_dec_ref(v_inst_4283_);
v_liftWith_4288_ = lean_ctor_get(v_inst_4282_, 0);
lean_inc(v_liftWith_4288_);
v_restoreM_4289_ = lean_ctor_get(v_inst_4282_, 1);
lean_inc(v_restoreM_4289_);
lean_dec_ref(v_inst_4282_);
v___f_4290_ = lean_alloc_closure((void*)(l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__1___boxed), 9, 3);
lean_closure_set(v___f_4290_, 0, v_k_4286_);
lean_closure_set(v___f_4290_, 1, v_perm_4284_);
lean_closure_set(v___f_4290_, 2, v_type_4285_);
v___x_4291_ = lean_apply_2(v_liftWith_4288_, lean_box(0), v___f_4290_);
v___x_4292_ = lean_apply_1(v_restoreM_4289_, lean_box(0));
v___x_4293_ = lean_apply_4(v_toBind_4287_, lean_box(0), lean_box(0), v___x_4291_, v___x_4292_);
return v___x_4293_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope(lean_object* v_n_4294_, lean_object* v_00_u03b1_4295_, lean_object* v_inst_4296_, lean_object* v_inst_4297_, lean_object* v_perm_4298_, lean_object* v_type_4299_, lean_object* v_k_4300_){
_start:
{
lean_object* v___x_4301_; 
v___x_4301_ = l_Lean_Elab_FixedParamPerm_forallTelescope___redArg(v_inst_4296_, v_inst_4297_, v_perm_4298_, v_type_4299_, v_k_4300_);
return v___x_4301_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(lean_object* v_msg_4302_, lean_object* v___y_4303_, lean_object* v___y_4304_, lean_object* v___y_4305_, lean_object* v___y_4306_){
_start:
{
lean_object* v___f_4308_; lean_object* v___x_396__overap_4309_; lean_object* v___x_4310_; 
v___f_4308_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_396__overap_4309_ = lean_panic_fn_borrowed(v___f_4308_, v_msg_4302_);
lean_inc(v___y_4306_);
lean_inc_ref(v___y_4305_);
lean_inc(v___y_4304_);
lean_inc_ref(v___y_4303_);
v___x_4310_ = lean_apply_5(v___x_396__overap_4309_, v___y_4303_, v___y_4304_, v___y_4305_, v___y_4306_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4310_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4310_);
lean_dec_ref(v___x_4310_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0___boxed(lean_object* v_msg_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_, lean_object* v___y_4315_, lean_object* v___y_4316_){
_start:
{
lean_object* v_res_4317_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v_msg_4311_, v___y_4312_, v___y_4313_, v___y_4314_, v___y_4315_);
v_res_4317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4317_, 0, _res.v0);
}
lean_dec(v___y_4315_);
lean_dec_ref(v___y_4314_);
lean_dec(v___y_4313_);
lean_dec_ref(v___y_4312_);
return v_res_4317_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4320_; lean_object* v___x_4321_; lean_object* v___x_4322_; lean_object* v___x_4323_; lean_object* v___x_4324_; lean_object* v___x_4325_; 
v___x_4320_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__1));
v___x_4321_ = lean_unsigned_to_nat(10u);
v___x_4322_ = lean_unsigned_to_nat(353u);
v___x_4323_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__0));
v___x_4324_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4325_ = l_mkPanicMessageWithDecl(v___x_4324_, v___x_4323_, v___x_4322_, v___x_4321_, v___x_4320_);
return v___x_4325_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___boxed(lean_object* v___x_4326_, lean_object* v_xs_4327_, lean_object* v_tail_4328_, lean_object* v_ys_4329_, lean_object* v_type_4330_, lean_object* v___y_4331_, lean_object* v___y_4332_, lean_object* v___y_4333_, lean_object* v___y_4334_, lean_object* v___y_4335_){
_start:
{
lean_object* v_res_4336_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0(v___x_4326_, v_xs_4327_, v_tail_4328_, v_ys_4329_, v_type_4330_, v___y_4331_, v___y_4332_, v___y_4333_, v___y_4334_);
v_res_4336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4336_, 0, _res.v0);
}
lean_dec(v___y_4334_);
lean_dec_ref(v___y_4333_);
lean_dec(v___y_4332_);
lean_dec_ref(v___y_4331_);
lean_dec_ref(v_ys_4329_);
lean_dec(v___x_4326_);
return v_res_4336_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___closed__0(void){
_start:
{
lean_object* v___x_4337_; lean_object* v___x_4338_; lean_object* v___x_4339_; lean_object* v___x_4340_; lean_object* v___x_4341_; lean_object* v___x_4342_; 
v___x_4337_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__2));
v___x_4338_ = lean_unsigned_to_nat(8u);
v___x_4339_ = lean_unsigned_to_nat(349u);
v___x_4340_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__0));
v___x_4341_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4342_ = l_mkPanicMessageWithDecl(v___x_4341_, v___x_4340_, v___x_4339_, v___x_4338_, v___x_4337_);
return v___x_4342_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go(lean_object* v_xs_4343_, lean_object* v_x_4344_, lean_object* v_x_4345_, lean_object* v_a_4346_, lean_object* v_a_4347_, lean_object* v_a_4348_, lean_object* v_a_4349_){
_start:
{
if (!lean_is_scalar(v_x_4344_))
{
lean_object* v_head_4352_; 
v_head_4352_ = lean_ctor_get(v_x_4344_, 0);
if (!lean_is_scalar(v_head_4352_))
{
lean_object* v_tail_4360_; lean_object* v_val_4361_; lean_object* v___x_4362_; uint8_t v___x_4363_; 
lean_inc_ref(v_head_4352_);
v_tail_4360_ = lean_ctor_get(v_x_4344_, 1);
lean_inc(v_tail_4360_);
lean_dec_ref_known(v_x_4344_, 2);
v_val_4361_ = lean_ctor_get(v_head_4352_, 0);
lean_inc(v_val_4361_);
lean_dec_ref_known(v_head_4352_, 1);
v___x_4362_ = lean_array_get_size(v_xs_4343_);
v___x_4363_ = lean_nat_dec_lt(v_val_4361_, v___x_4362_);
if (v___x_4363_ == 0)
{
lean_object* v___x_4364_; 
lean_dec(v_val_4361_);
lean_dec(v_tail_4360_);
lean_dec_ref(v_x_4345_);
lean_dec_ref(v_xs_4343_);
v___x_4364_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___closed__0, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___closed__0_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___closed__0);
return l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4364_, v_a_4346_, v_a_4347_, v_a_4348_, v_a_4349_);
}
else
{
lean_object* v___x_4367_; lean_object* v___x_4368_; lean_object* v___x_4369_; lean_object* v___x_4370_; lean_object* v___x_4371_; lean_object* v___y_4372_; uint8_t v___y_4373_; 
v___x_4367_ = l_Lean_instInhabitedExpr;
v___x_4368_ = lean_array_get_borrowed(v___x_4367_, v_xs_4343_, v_val_4361_);
lean_dec(v_val_4361_);
v___x_4369_ = lean_unsigned_to_nat(1u);
v___x_4370_ = lean_mk_empty_array_with_capacity(v___x_4369_);
lean_inc(v___x_4368_);
v___x_4371_ = lean_array_push(v___x_4370_, v___x_4368_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v_x_4345_, v___x_4371_, v_a_4346_, v_a_4347_, v_a_4348_, v_a_4349_);
v___y_4372_ = _res.v0;
v___y_4373_ = _res.v1;
}
lean_dec_ref(v___x_4371_);
if (v___y_4373_ == 0)
{
v_x_4344_ = v_tail_4360_;
v_x_4345_ = v___y_4372_;
goto _start;
}
else
{
lean_dec(v_tail_4360_);
lean_dec_ref(v_xs_4343_);
struct lean_results_1 _res = {v___y_4372_, v___y_4373_};
return _res;
}
}
}
else
{
lean_object* v_tail_4353_; lean_object* v___x_4354_; lean_object* v___f_4355_; lean_object* v___x_4356_; uint8_t v___x_4357_; 
v_tail_4353_ = lean_ctor_get(v_x_4344_, 1);
lean_inc(v_tail_4353_);
lean_dec_ref_known(v_x_4344_, 2);
v___x_4354_ = lean_unsigned_to_nat(1u);
v___f_4355_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___boxed), 10, 3);
lean_closure_set(v___f_4355_, 0, v___x_4354_);
lean_closure_set(v___f_4355_, 1, v_xs_4343_);
lean_closure_set(v___f_4355_, 2, v_tail_4353_);
v___x_4356_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__3));
v___x_4357_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(v_x_4345_, v___x_4356_, v___f_4355_, v___x_4357_, v___x_4357_, v_a_4346_, v_a_4347_, v_a_4348_, v_a_4349_);
}
}
else
{
uint8_t v_tag_4351_; 
lean_dec_ref(v_xs_4343_);
v_tag_4351_ = 0;
struct lean_results_1 _res = {v_x_4345_, v_tag_4351_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0(lean_object* v___x_4376_, lean_object* v_xs_4377_, lean_object* v_tail_4378_, lean_object* v_ys_4379_, lean_object* v_type_4380_, lean_object* v___y_4381_, lean_object* v___y_4382_, lean_object* v___y_4383_, lean_object* v___y_4384_){
_start:
{
lean_object* v___x_4386_; uint8_t v___x_4387_; 
v___x_4386_ = lean_array_get_size(v_ys_4379_);
v___x_4387_ = lean_nat_dec_eq(v___x_4386_, v___x_4376_);
if (v___x_4387_ == 0)
{
lean_object* v___x_4388_; 
lean_dec_ref(v_type_4380_);
lean_dec(v_tail_4378_);
lean_dec_ref(v_xs_4377_);
v___x_4388_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__2, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__2);
return l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4388_, v___y_4381_, v___y_4382_, v___y_4383_, v___y_4384_);
}
else
{
lean_object* v___y_4391_; uint8_t v___y_4392_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go(v_xs_4377_, v_tail_4378_, v_type_4380_, v___y_4381_, v___y_4382_, v___y_4383_, v___y_4384_);
v___y_4391_ = _res.v0;
v___y_4392_ = _res.v1;
}
if (v___y_4392_ == 0)
{
uint8_t v___x_4393_; uint8_t v___x_4394_; 
v___x_4393_ = 0;
v___x_4394_ = 1;
return l_Lean_Meta_mkForallFVars(v_ys_4379_, v___y_4391_, v___x_4393_, v___x_4387_, v___x_4387_, v___x_4394_, v___y_4381_, v___y_4382_, v___y_4383_, v___y_4384_);
}
else
{
struct lean_results_1 _res = {v___y_4391_, v___y_4392_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___boxed(lean_object* v_xs_4397_, lean_object* v_x_4398_, lean_object* v_x_4399_, lean_object* v_a_4400_, lean_object* v_a_4401_, lean_object* v_a_4402_, lean_object* v_a_4403_, lean_object* v_a_4404_){
_start:
{
lean_object* v_res_4405_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go(v_xs_4397_, v_x_4398_, v_x_4399_, v_a_4400_, v_a_4401_, v_a_4402_, v_a_4403_);
v_res_4405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4405_, 0, _res.v0);
}
lean_dec(v_a_4403_);
lean_dec_ref(v_a_4402_);
lean_dec(v_a_4401_);
lean_dec_ref(v_a_4400_);
return v_res_4405_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerm_instantiateForall___closed__2(void){
_start:
{
lean_object* v___x_4408_; lean_object* v___x_4409_; lean_object* v___x_4410_; lean_object* v___x_4411_; lean_object* v___x_4412_; lean_object* v___x_4413_; 
v___x_4408_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_instantiateForall___closed__1));
v___x_4409_ = lean_unsigned_to_nat(2u);
v___x_4410_ = lean_unsigned_to_nat(343u);
v___x_4411_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_instantiateForall___closed__0));
v___x_4412_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4413_ = l_mkPanicMessageWithDecl(v___x_4412_, v___x_4411_, v___x_4410_, v___x_4409_, v___x_4408_);
return v___x_4413_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_instantiateForall(lean_object* v_perm_4414_, lean_object* v_type_u2080_4415_, lean_object* v_xs_4416_, lean_object* v_a_4417_, lean_object* v_a_4418_, lean_object* v_a_4419_, lean_object* v_a_4420_){
_start:
{
lean_object* v___x_4422_; lean_object* v___x_4423_; uint8_t v___x_4424_; 
v___x_4422_ = lean_array_get_size(v_xs_4416_);
v___x_4423_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_4414_);
v___x_4424_ = lean_nat_dec_eq(v___x_4422_, v___x_4423_);
lean_dec(v___x_4423_);
if (v___x_4424_ == 0)
{
lean_object* v___x_4425_; 
lean_dec_ref(v_xs_4416_);
lean_dec_ref(v_type_u2080_4415_);
lean_dec_ref(v_perm_4414_);
v___x_4425_ = lean_obj_once(&l_Lean_Elab_FixedParamPerm_instantiateForall___closed__2, &l_Lean_Elab_FixedParamPerm_instantiateForall___closed__2_once, _init_l_Lean_Elab_FixedParamPerm_instantiateForall___closed__2);
return l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4425_, v_a_4417_, v_a_4418_, v_a_4419_, v_a_4420_);
}
else
{
lean_object* v_mask_4428_; 
v_mask_4428_ = lean_array_to_list(v_perm_4414_);
return l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go(v_xs_4416_, v_mask_4428_, v_type_u2080_4415_, v_a_4417_, v_a_4418_, v_a_4419_, v_a_4420_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_instantiateForall___boxed(lean_object* v_perm_4431_, lean_object* v_type_u2080_4432_, lean_object* v_xs_4433_, lean_object* v_a_4434_, lean_object* v_a_4435_, lean_object* v_a_4436_, lean_object* v_a_4437_, lean_object* v_a_4438_){
_start:
{
lean_object* v_res_4439_; 
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_instantiateForall(v_perm_4431_, v_type_u2080_4432_, v_xs_4433_, v_a_4434_, v_a_4435_, v_a_4436_, v_a_4437_);
v_res_4439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4439_, 0, _res.v0);
}
lean_dec(v_a_4437_);
lean_dec_ref(v_a_4436_);
lean_dec(v_a_4435_);
lean_dec_ref(v_a_4434_);
return v_res_4439_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg(lean_object* v_e_4440_, lean_object* v_maxFVars_4441_, lean_object* v_k_4442_, uint8_t v_cleanupAnnotations_4443_, lean_object* v___y_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_, lean_object* v___y_4447_){
_start:
{
lean_object* v___f_4449_; uint8_t v___x_4450_; uint8_t v___x_4451_; lean_object* v___x_4452_; lean_object* v___y_4453_; uint8_t v___y_4454_; 
v___f_4449_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_4449_, 0, v_k_4442_);
v___x_4450_ = 1;
v___x_4451_ = 0;
v___x_4452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4452_, 0, v_maxFVars_4441_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_4440_, v___x_4450_, v___x_4451_, v___x_4450_, v___x_4451_, v___x_4452_, v___f_4449_, v_cleanupAnnotations_4443_, v___y_4444_, v___y_4445_, v___y_4446_, v___y_4447_);
v___y_4453_ = _res.v0;
v___y_4454_ = _res.v1;
}
lean_dec_ref_known(v___x_4452_, 1);
if (v___y_4454_ == 0)
{
uint8_t v_tag_4455_; 
v_tag_4455_ = 0;
struct lean_results_1 _res = {v___y_4453_, v_tag_4455_};
return _res;
}
else
{
uint8_t v_tag_4456_; 
v_tag_4456_ = 1;
struct lean_results_1 _res = {v___y_4453_, v_tag_4456_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg___boxed(lean_object* v_e_4457_, lean_object* v_maxFVars_4458_, lean_object* v_k_4459_, lean_object* v_cleanupAnnotations_4460_, lean_object* v___y_4461_, lean_object* v___y_4462_, lean_object* v___y_4463_, lean_object* v___y_4464_, lean_object* v___y_4465_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_4466_; lean_object* v_res_4467_; 
v_cleanupAnnotations_boxed_4466_ = lean_unbox(v_cleanupAnnotations_4460_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg(v_e_4457_, v_maxFVars_4458_, v_k_4459_, v_cleanupAnnotations_boxed_4466_, v___y_4461_, v___y_4462_, v___y_4463_, v___y_4464_);
v_res_4467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4467_, 0, _res.v0);
}
lean_dec(v___y_4464_);
lean_dec_ref(v___y_4463_);
lean_dec(v___y_4462_);
lean_dec_ref(v___y_4461_);
return v_res_4467_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1(lean_object* v_00_u03b1_4468_, lean_object* v_e_4469_, lean_object* v_maxFVars_4470_, lean_object* v_k_4471_, uint8_t v_cleanupAnnotations_4472_, lean_object* v___y_4473_, lean_object* v___y_4474_, lean_object* v___y_4475_, lean_object* v___y_4476_){
_start:
{
return l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg(v_e_4469_, v_maxFVars_4470_, v_k_4471_, v_cleanupAnnotations_4472_, v___y_4473_, v___y_4474_, v___y_4475_, v___y_4476_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___boxed(lean_object* v_00_u03b1_4480_, lean_object* v_e_4481_, lean_object* v_maxFVars_4482_, lean_object* v_k_4483_, lean_object* v_cleanupAnnotations_4484_, lean_object* v___y_4485_, lean_object* v___y_4486_, lean_object* v___y_4487_, lean_object* v___y_4488_, lean_object* v___y_4489_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_4490_; lean_object* v_res_4491_; 
v_cleanupAnnotations_boxed_4490_ = lean_unbox(v_cleanupAnnotations_4484_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1(v_00_u03b1_4480_, v_e_4481_, v_maxFVars_4482_, v_k_4483_, v_cleanupAnnotations_boxed_4490_, v___y_4485_, v___y_4486_, v___y_4487_, v___y_4488_);
v_res_4491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4491_, 0, _res.v0);
}
lean_dec(v___y_4488_);
lean_dec_ref(v___y_4487_);
lean_dec(v___y_4486_);
lean_dec_ref(v___y_4485_);
return v_res_4491_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__0(lean_object* v_x_4492_){
_start:
{
if (!lean_is_scalar(v_x_4492_))
{
lean_object* v_head_4494_; 
v_head_4494_ = lean_ctor_get(v_x_4492_, 0);
if (!lean_is_scalar(v_head_4494_))
{
uint8_t v___x_4497_; 
v___x_4497_ = 0;
return v___x_4497_;
}
else
{
lean_object* v_tail_4495_; 
v_tail_4495_ = lean_ctor_get(v_x_4492_, 1);
v_x_4492_ = v_tail_4495_;
goto _start;
}
}
else
{
uint8_t v___x_4493_; 
v___x_4493_ = 1;
return v___x_4493_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__0___boxed(lean_object* v_x_4498_){
_start:
{
uint8_t v_res_4499_; lean_object* v_r_4500_; 
v_res_4499_ = l_List_all___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__0(v_x_4498_);
lean_dec(v_x_4498_);
v_r_4500_ = lean_box(v_res_4499_);
return v_r_4500_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4503_; lean_object* v___x_4504_; lean_object* v___x_4505_; lean_object* v___x_4506_; lean_object* v___x_4507_; lean_object* v___x_4508_; 
v___x_4503_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__1));
v___x_4504_ = lean_unsigned_to_nat(12u);
v___x_4505_ = lean_unsigned_to_nat(376u);
v___x_4506_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__0));
v___x_4507_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4508_ = l_mkPanicMessageWithDecl(v___x_4507_, v___x_4506_, v___x_4505_, v___x_4504_, v___x_4503_);
return v___x_4508_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___boxed(lean_object* v___x_4509_, lean_object* v_xs_4510_, lean_object* v_tail_4511_, lean_object* v___x_4512_, lean_object* v___x_4513_, lean_object* v_ys_4514_, lean_object* v_value_4515_, lean_object* v___y_4516_, lean_object* v___y_4517_, lean_object* v___y_4518_, lean_object* v___y_4519_, lean_object* v___y_4520_){
_start:
{
uint8_t v___x_838__boxed_4521_; uint8_t v___x_839__boxed_4522_; lean_object* v_res_4523_; 
v___x_838__boxed_4521_ = lean_unbox(v___x_4512_);
v___x_839__boxed_4522_ = lean_unbox(v___x_4513_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0(v___x_4509_, v_xs_4510_, v_tail_4511_, v___x_838__boxed_4521_, v___x_839__boxed_4522_, v_ys_4514_, v_value_4515_, v___y_4516_, v___y_4517_, v___y_4518_, v___y_4519_);
v_res_4523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4523_, 0, _res.v0);
}
lean_dec(v___y_4519_);
lean_dec_ref(v___y_4518_);
lean_dec(v___y_4517_);
lean_dec_ref(v___y_4516_);
lean_dec_ref(v_ys_4514_);
lean_dec(v___x_4509_);
return v_res_4523_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___closed__0(void){
_start:
{
lean_object* v___x_4524_; lean_object* v___x_4525_; lean_object* v___x_4526_; lean_object* v___x_4527_; lean_object* v___x_4528_; lean_object* v___x_4529_; 
v___x_4524_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__2));
v___x_4525_ = lean_unsigned_to_nat(8u);
v___x_4526_ = lean_unsigned_to_nat(368u);
v___x_4527_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__0));
v___x_4528_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4529_ = l_mkPanicMessageWithDecl(v___x_4528_, v___x_4527_, v___x_4526_, v___x_4525_, v___x_4524_);
return v___x_4529_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go(lean_object* v_xs_4530_, lean_object* v_x_4531_, lean_object* v_x_4532_, lean_object* v_a_4533_, lean_object* v_a_4534_, lean_object* v_a_4535_, lean_object* v_a_4536_){
_start:
{
if (!lean_is_scalar(v_x_4531_))
{
lean_object* v_head_4539_; 
v_head_4539_ = lean_ctor_get(v_x_4531_, 0);
if (!lean_is_scalar(v_head_4539_))
{
lean_object* v_tail_4550_; lean_object* v_val_4551_; lean_object* v___x_4552_; uint8_t v___x_4553_; 
lean_inc_ref(v_head_4539_);
v_tail_4550_ = lean_ctor_get(v_x_4531_, 1);
lean_inc(v_tail_4550_);
lean_dec_ref_known(v_x_4531_, 2);
v_val_4551_ = lean_ctor_get(v_head_4539_, 0);
lean_inc(v_val_4551_);
lean_dec_ref_known(v_head_4539_, 1);
v___x_4552_ = lean_array_get_size(v_xs_4530_);
v___x_4553_ = lean_nat_dec_lt(v_val_4551_, v___x_4552_);
if (v___x_4553_ == 0)
{
lean_object* v___x_4554_; 
lean_dec(v_val_4551_);
lean_dec(v_tail_4550_);
lean_dec_ref(v_x_4532_);
lean_dec_ref(v_xs_4530_);
v___x_4554_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___closed__0, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___closed__0_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___closed__0);
return l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4554_, v_a_4533_, v_a_4534_, v_a_4535_, v_a_4536_);
}
else
{
lean_object* v___x_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___x_4560_; lean_object* v___x_4561_; lean_object* v___y_4562_; uint8_t v___y_4563_; 
v___x_4557_ = l_Lean_instInhabitedExpr;
v___x_4558_ = lean_array_get_borrowed(v___x_4557_, v_xs_4530_, v_val_4551_);
lean_dec(v_val_4551_);
v___x_4559_ = lean_unsigned_to_nat(1u);
v___x_4560_ = lean_mk_empty_array_with_capacity(v___x_4559_);
lean_inc(v___x_4558_);
v___x_4561_ = lean_array_push(v___x_4560_, v___x_4558_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateLambda(v_x_4532_, v___x_4561_, v_a_4533_, v_a_4534_, v_a_4535_, v_a_4536_);
v___y_4562_ = _res.v0;
v___y_4563_ = _res.v1;
}
lean_dec_ref(v___x_4561_);
if (v___y_4563_ == 0)
{
v_x_4531_ = v_tail_4550_;
v_x_4532_ = v___y_4562_;
goto _start;
}
else
{
lean_dec(v_tail_4550_);
lean_dec_ref(v_xs_4530_);
struct lean_results_1 _res = {v___y_4562_, v___y_4563_};
return _res;
}
}
}
else
{
lean_object* v_tail_4540_; uint8_t v___x_4541_; 
v_tail_4540_ = lean_ctor_get(v_x_4531_, 1);
lean_inc(v_tail_4540_);
lean_dec_ref_known(v_x_4531_, 2);
v___x_4541_ = l_List_all___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__0(v_tail_4540_);
if (v___x_4541_ == 0)
{
uint8_t v___x_4542_; lean_object* v___x_4543_; lean_object* v___x_4544_; lean_object* v___x_4545_; lean_object* v___f_4546_; 
v___x_4542_ = 1;
v___x_4543_ = lean_unsigned_to_nat(1u);
v___x_4544_ = lean_box(v___x_4541_);
v___x_4545_ = lean_box(v___x_4542_);
v___f_4546_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___boxed), 12, 5);
lean_closure_set(v___f_4546_, 0, v___x_4543_);
lean_closure_set(v___f_4546_, 1, v_xs_4530_);
lean_closure_set(v___f_4546_, 2, v_tail_4540_);
lean_closure_set(v___f_4546_, 3, v___x_4544_);
lean_closure_set(v___f_4546_, 4, v___x_4545_);
return l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg(v_x_4532_, v___x_4543_, v___f_4546_, v___x_4541_, v_a_4533_, v_a_4534_, v_a_4535_, v_a_4536_);
}
else
{
uint8_t v_tag_4549_; 
lean_dec(v_tail_4540_);
lean_dec_ref(v_xs_4530_);
v_tag_4549_ = 0;
struct lean_results_1 _res = {v_x_4532_, v_tag_4549_};
return _res;
}
}
}
else
{
uint8_t v_tag_4538_; 
lean_dec_ref(v_xs_4530_);
v_tag_4538_ = 0;
struct lean_results_1 _res = {v_x_4532_, v_tag_4538_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0(lean_object* v___x_4566_, lean_object* v_xs_4567_, lean_object* v_tail_4568_, uint8_t v___x_4569_, uint8_t v___x_4570_, lean_object* v_ys_4571_, lean_object* v_value_4572_, lean_object* v___y_4573_, lean_object* v___y_4574_, lean_object* v___y_4575_, lean_object* v___y_4576_){
_start:
{
lean_object* v___x_4578_; uint8_t v___x_4579_; 
v___x_4578_ = lean_array_get_size(v_ys_4571_);
v___x_4579_ = lean_nat_dec_eq(v___x_4578_, v___x_4566_);
if (v___x_4579_ == 0)
{
lean_object* v___x_4580_; 
lean_dec_ref(v_value_4572_);
lean_dec(v_tail_4568_);
lean_dec_ref(v_xs_4567_);
v___x_4580_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__2, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__2);
return l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4580_, v___y_4573_, v___y_4574_, v___y_4575_, v___y_4576_);
}
else
{
lean_object* v___y_4583_; uint8_t v___y_4584_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go(v_xs_4567_, v_tail_4568_, v_value_4572_, v___y_4573_, v___y_4574_, v___y_4575_, v___y_4576_);
v___y_4583_ = _res.v0;
v___y_4584_ = _res.v1;
}
if (v___y_4584_ == 0)
{
uint8_t v___x_4585_; 
v___x_4585_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_ys_4571_, v___y_4583_, v___x_4569_, v___x_4570_, v___x_4569_, v___x_4570_, v___x_4585_, v___y_4573_, v___y_4574_, v___y_4575_, v___y_4576_);
}
else
{
struct lean_results_1 _res = {v___y_4583_, v___y_4584_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___boxed(lean_object* v_xs_4588_, lean_object* v_x_4589_, lean_object* v_x_4590_, lean_object* v_a_4591_, lean_object* v_a_4592_, lean_object* v_a_4593_, lean_object* v_a_4594_, lean_object* v_a_4595_){
_start:
{
lean_object* v_res_4596_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go(v_xs_4588_, v_x_4589_, v_x_4590_, v_a_4591_, v_a_4592_, v_a_4593_, v_a_4594_);
v_res_4596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4596_, 0, _res.v0);
}
lean_dec(v_a_4594_);
lean_dec_ref(v_a_4593_);
lean_dec(v_a_4592_);
lean_dec_ref(v_a_4591_);
return v_res_4596_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__1(void){
_start:
{
lean_object* v___x_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___x_4603_; 
v___x_4598_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_instantiateForall___closed__1));
v___x_4599_ = lean_unsigned_to_nat(2u);
v___x_4600_ = lean_unsigned_to_nat(362u);
v___x_4601_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__0));
v___x_4602_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4603_ = l_mkPanicMessageWithDecl(v___x_4602_, v___x_4601_, v___x_4600_, v___x_4599_, v___x_4598_);
return v___x_4603_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_instantiateLambda(lean_object* v_perm_4604_, lean_object* v_value_u2080_4605_, lean_object* v_xs_4606_, lean_object* v_a_4607_, lean_object* v_a_4608_, lean_object* v_a_4609_, lean_object* v_a_4610_){
_start:
{
lean_object* v___x_4612_; lean_object* v___x_4613_; uint8_t v___x_4614_; 
v___x_4612_ = lean_array_get_size(v_xs_4606_);
v___x_4613_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_4604_);
v___x_4614_ = lean_nat_dec_eq(v___x_4612_, v___x_4613_);
lean_dec(v___x_4613_);
if (v___x_4614_ == 0)
{
lean_object* v___x_4615_; 
lean_dec_ref(v_xs_4606_);
lean_dec_ref(v_value_u2080_4605_);
lean_dec_ref(v_perm_4604_);
v___x_4615_ = lean_obj_once(&l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__1, &l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__1_once, _init_l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__1);
return l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4615_, v_a_4607_, v_a_4608_, v_a_4609_, v_a_4610_);
}
else
{
lean_object* v_mask_4618_; 
v_mask_4618_ = lean_array_to_list(v_perm_4604_);
return l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go(v_xs_4606_, v_mask_4618_, v_value_u2080_4605_, v_a_4607_, v_a_4608_, v_a_4609_, v_a_4610_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_instantiateLambda___boxed(lean_object* v_perm_4621_, lean_object* v_value_u2080_4622_, lean_object* v_xs_4623_, lean_object* v_a_4624_, lean_object* v_a_4625_, lean_object* v_a_4626_, lean_object* v_a_4627_, lean_object* v_a_4628_){
_start:
{
lean_object* v_res_4629_; 
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_instantiateLambda(v_perm_4621_, v_value_u2080_4622_, v_xs_4623_, v_a_4624_, v_a_4625_, v_a_4626_, v_a_4627_);
v_res_4629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4629_, 0, _res.v0);
}
lean_dec(v_a_4627_);
lean_dec_ref(v_a_4626_);
lean_dec(v_a_4625_);
lean_dec_ref(v_a_4624_);
return v_res_4629_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg(lean_object* v_msg_4637_){
_start:
{
lean_object* v___f_4638_; lean_object* v___f_4639_; lean_object* v___f_4640_; lean_object* v___f_4641_; lean_object* v___f_4642_; lean_object* v___f_4643_; lean_object* v___f_4644_; lean_object* v___x_4645_; lean_object* v___x_4646_; lean_object* v___x_4647_; lean_object* v___x_4648_; lean_object* v___x_4649_; lean_object* v___x_4650_; 
v___f_4638_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__0));
v___f_4639_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__1));
v___f_4640_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__2));
v___f_4641_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__3));
v___f_4642_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__4));
v___f_4643_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__5));
v___f_4644_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__6));
v___x_4645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4645_, 0, v___f_4638_);
lean_ctor_set(v___x_4645_, 1, v___f_4639_);
v___x_4646_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4646_, 0, v___x_4645_);
lean_ctor_set(v___x_4646_, 1, v___f_4640_);
lean_ctor_set(v___x_4646_, 2, v___f_4641_);
lean_ctor_set(v___x_4646_, 3, v___f_4642_);
lean_ctor_set(v___x_4646_, 4, v___f_4643_);
v___x_4647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4647_, 0, v___x_4646_);
lean_ctor_set(v___x_4647_, 1, v___f_4644_);
v___x_4648_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_4649_ = l_instInhabitedOfMonad___redArg(v___x_4647_, v___x_4648_);
v___x_4650_ = lean_panic_fn_borrowed(v___x_4649_, v_msg_4637_);
lean_dec(v___x_4649_);
return v___x_4650_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0(lean_object* v_00_u03b1_4651_, lean_object* v_msg_4652_){
_start:
{
lean_object* v___x_4653_; 
v___x_4653_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg(v_msg_4652_);
return v___x_4653_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__2(void){
_start:
{
lean_object* v___x_4656_; lean_object* v___x_4657_; lean_object* v___x_4658_; lean_object* v___x_4659_; lean_object* v___x_4660_; lean_object* v___x_4661_; 
v___x_4656_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__1));
v___x_4657_ = lean_unsigned_to_nat(8u);
v___x_4658_ = lean_unsigned_to_nat(394u);
v___x_4659_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__0));
v___x_4660_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4661_ = l_mkPanicMessageWithDecl(v___x_4660_, v___x_4659_, v___x_4658_, v___x_4657_, v___x_4656_);
return v___x_4661_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg(lean_object* v_x_4662_, lean_object* v_x_4663_){
_start:
{
if (!lean_is_scalar(v_x_4662_))
{
lean_object* v_head_4664_; lean_object* v_fst_4665_; 
v_head_4664_ = lean_ctor_get(v_x_4662_, 0);
v_fst_4665_ = lean_ctor_get(v_head_4664_, 0);
if (!lean_is_scalar(v_fst_4665_))
{
lean_object* v_tail_4668_; lean_object* v_snd_4669_; lean_object* v_val_4670_; lean_object* v___x_4671_; uint8_t v___x_4672_; 
lean_inc_ref(v_fst_4665_);
lean_inc(v_head_4664_);
v_tail_4668_ = lean_ctor_get(v_x_4662_, 1);
lean_inc(v_tail_4668_);
lean_dec_ref_known(v_x_4662_, 2);
v_snd_4669_ = lean_ctor_get(v_head_4664_, 1);
lean_inc(v_snd_4669_);
lean_dec(v_head_4664_);
v_val_4670_ = lean_ctor_get(v_fst_4665_, 0);
lean_inc(v_val_4670_);
lean_dec_ref_known(v_fst_4665_, 1);
v___x_4671_ = lean_array_get_size(v_x_4663_);
v___x_4672_ = lean_nat_dec_lt(v_val_4670_, v___x_4671_);
if (v___x_4672_ == 0)
{
lean_object* v___x_4673_; lean_object* v___x_4674_; 
lean_dec(v_val_4670_);
lean_dec(v_snd_4669_);
lean_dec(v_tail_4668_);
lean_dec_ref(v_x_4663_);
v___x_4673_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__2, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__2);
v___x_4674_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg(v___x_4673_);
return v___x_4674_;
}
else
{
lean_object* v___x_4675_; 
v___x_4675_ = lean_array_set(v_x_4663_, v_val_4670_, v_snd_4669_);
lean_dec(v_val_4670_);
v_x_4662_ = v_tail_4668_;
v_x_4663_ = v___x_4675_;
goto _start;
}
}
else
{
lean_object* v_tail_4666_; 
v_tail_4666_ = lean_ctor_get(v_x_4662_, 1);
lean_inc(v_tail_4666_);
lean_dec_ref_known(v_x_4662_, 2);
v_x_4662_ = v_tail_4666_;
goto _start;
}
}
else
{
return v_x_4663_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go(lean_object* v_00_u03b1_4677_, lean_object* v_x_4678_, lean_object* v_x_4679_){
_start:
{
lean_object* v___x_4680_; 
v___x_4680_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg(v_x_4678_, v_x_4679_);
return v___x_4680_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__2(void){
_start:
{
lean_object* v___x_4683_; lean_object* v___x_4684_; lean_object* v___x_4685_; lean_object* v___x_4686_; lean_object* v___x_4687_; lean_object* v___x_4688_; 
v___x_4683_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__1));
v___x_4684_ = lean_unsigned_to_nat(2u);
v___x_4685_ = lean_unsigned_to_nat(384u);
v___x_4686_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__0));
v___x_4687_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4688_ = l_mkPanicMessageWithDecl(v___x_4687_, v___x_4686_, v___x_4685_, v___x_4684_, v___x_4683_);
return v___x_4688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___redArg(lean_object* v_perm_4691_, lean_object* v_xs_4692_){
_start:
{
lean_object* v___x_4693_; lean_object* v___x_4694_; uint8_t v___x_4695_; 
v___x_4693_ = lean_array_get_size(v_xs_4692_);
v___x_4694_ = lean_array_get_size(v_perm_4691_);
v___x_4695_ = lean_nat_dec_eq(v___x_4693_, v___x_4694_);
if (v___x_4695_ == 0)
{
lean_object* v___x_4696_; lean_object* v___x_4697_; 
v___x_4696_ = lean_obj_once(&l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__2, &l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__2_once, _init_l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__2);
v___x_4697_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg(v___x_4696_);
return v___x_4697_;
}
else
{
lean_object* v___x_4698_; uint8_t v___x_4699_; 
v___x_4698_ = lean_unsigned_to_nat(0u);
v___x_4699_ = lean_nat_dec_eq(v___x_4693_, v___x_4698_);
if (v___x_4699_ == 0)
{
lean_object* v_dummy_4700_; lean_object* v___x_4701_; lean_object* v_ys_4702_; lean_object* v___x_4703_; lean_object* v___x_4704_; lean_object* v___x_4705_; 
v_dummy_4700_ = lean_array_fget_borrowed(v_xs_4692_, v___x_4698_);
v___x_4701_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_4691_);
lean_inc(v_dummy_4700_);
v_ys_4702_ = lean_mk_array(v___x_4701_, v_dummy_4700_);
v___x_4703_ = l_Array_zip___redArg(v_perm_4691_, v_xs_4692_);
v___x_4704_ = lean_array_to_list(v___x_4703_);
v___x_4705_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg(v___x_4704_, v_ys_4702_);
return v___x_4705_;
}
else
{
lean_object* v___x_4706_; 
v___x_4706_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__3));
return v___x_4706_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___redArg___boxed(lean_object* v_perm_4707_, lean_object* v_xs_4708_){
_start:
{
lean_object* v_res_4709_; 
v_res_4709_ = l_Lean_Elab_FixedParamPerm_pickFixed___redArg(v_perm_4707_, v_xs_4708_);
lean_dec_ref(v_xs_4708_);
lean_dec_ref(v_perm_4707_);
return v_res_4709_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickFixed(lean_object* v_00_u03b1_4710_, lean_object* v_perm_4711_, lean_object* v_xs_4712_){
_start:
{
lean_object* v___x_4713_; 
v___x_4713_ = l_Lean_Elab_FixedParamPerm_pickFixed___redArg(v_perm_4711_, v_xs_4712_);
return v___x_4713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___boxed(lean_object* v_00_u03b1_4714_, lean_object* v_perm_4715_, lean_object* v_xs_4716_){
_start:
{
lean_object* v_res_4717_; 
v_res_4717_ = l_Lean_Elab_FixedParamPerm_pickFixed(v_00_u03b1_4714_, v_perm_4715_, v_xs_4716_);
lean_dec_ref(v_xs_4716_);
lean_dec_ref(v_perm_4715_);
return v_res_4717_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg(lean_object* v_xs_4718_, lean_object* v_upperBound_4719_, lean_object* v_perm_4720_, lean_object* v_a_4721_, lean_object* v_b_4722_){
_start:
{
lean_object* v_a_4724_; uint8_t v___x_4731_; 
v___x_4731_ = lean_nat_dec_lt(v_a_4721_, v_upperBound_4719_);
if (v___x_4731_ == 0)
{
lean_dec(v_a_4721_);
return v_b_4722_;
}
else
{
lean_object* v___x_4732_; uint8_t v___x_4733_; 
v___x_4732_ = lean_array_get_size(v_perm_4720_);
v___x_4733_ = lean_nat_dec_lt(v_a_4721_, v___x_4732_);
if (v___x_4733_ == 0)
{
goto v___jp_4728_;
}
else
{
lean_object* v___x_4734_; 
v___x_4734_ = lean_array_fget_borrowed(v_perm_4720_, v_a_4721_);
if (!lean_is_scalar(v___x_4734_))
{
v_a_4724_ = v_b_4722_;
goto v___jp_4723_;
}
else
{
goto v___jp_4728_;
}
}
}
v___jp_4723_:
{
lean_object* v___x_4725_; lean_object* v___x_4726_; 
v___x_4725_ = lean_unsigned_to_nat(1u);
v___x_4726_ = lean_nat_add(v_a_4721_, v___x_4725_);
lean_dec(v_a_4721_);
v_a_4721_ = v___x_4726_;
v_b_4722_ = v_a_4724_;
goto _start;
}
v___jp_4728_:
{
lean_object* v___x_4729_; lean_object* v___x_4730_; 
v___x_4729_ = lean_array_fget_borrowed(v_xs_4718_, v_a_4721_);
lean_inc(v___x_4729_);
v___x_4730_ = lean_array_push(v_b_4722_, v___x_4729_);
v_a_4724_ = v___x_4730_;
goto v___jp_4723_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg___boxed(lean_object* v_xs_4735_, lean_object* v_upperBound_4736_, lean_object* v_perm_4737_, lean_object* v_a_4738_, lean_object* v_b_4739_){
_start:
{
lean_object* v_res_4740_; 
v_res_4740_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg(v_xs_4735_, v_upperBound_4736_, v_perm_4737_, v_a_4738_, v_b_4739_);
lean_dec_ref(v_perm_4737_);
lean_dec(v_upperBound_4736_);
lean_dec_ref(v_xs_4735_);
return v_res_4740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickVarying___redArg(lean_object* v_perm_4741_, lean_object* v_xs_4742_){
_start:
{
lean_object* v___x_4743_; lean_object* v___x_4744_; lean_object* v_ys_4745_; lean_object* v___x_4746_; 
v___x_4743_ = lean_array_get_size(v_xs_4742_);
v___x_4744_ = lean_unsigned_to_nat(0u);
v_ys_4745_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__3));
v___x_4746_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg(v_xs_4742_, v___x_4743_, v_perm_4741_, v___x_4744_, v_ys_4745_);
return v___x_4746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickVarying___redArg___boxed(lean_object* v_perm_4747_, lean_object* v_xs_4748_){
_start:
{
lean_object* v_res_4749_; 
v_res_4749_ = l_Lean_Elab_FixedParamPerm_pickVarying___redArg(v_perm_4747_, v_xs_4748_);
lean_dec_ref(v_xs_4748_);
lean_dec_ref(v_perm_4747_);
return v_res_4749_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickVarying(lean_object* v_00_u03b1_4750_, lean_object* v_perm_4751_, lean_object* v_xs_4752_){
_start:
{
lean_object* v___x_4753_; 
v___x_4753_ = l_Lean_Elab_FixedParamPerm_pickVarying___redArg(v_perm_4751_, v_xs_4752_);
return v___x_4753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickVarying___boxed(lean_object* v_00_u03b1_4754_, lean_object* v_perm_4755_, lean_object* v_xs_4756_){
_start:
{
lean_object* v_res_4757_; 
v_res_4757_ = l_Lean_Elab_FixedParamPerm_pickVarying(v_00_u03b1_4754_, v_perm_4755_, v_xs_4756_);
lean_dec_ref(v_xs_4756_);
lean_dec_ref(v_perm_4755_);
return v_res_4757_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0(lean_object* v_00_u03b1_4758_, lean_object* v_xs_4759_, lean_object* v_upperBound_4760_, lean_object* v_perm_4761_, lean_object* v_inst_4762_, lean_object* v_R_4763_, lean_object* v_a_4764_, lean_object* v_b_4765_, lean_object* v_c_4766_){
_start:
{
lean_object* v___x_4767_; 
v___x_4767_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg(v_xs_4759_, v_upperBound_4760_, v_perm_4761_, v_a_4764_, v_b_4765_);
return v___x_4767_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___boxed(lean_object* v_00_u03b1_4768_, lean_object* v_xs_4769_, lean_object* v_upperBound_4770_, lean_object* v_perm_4771_, lean_object* v_inst_4772_, lean_object* v_R_4773_, lean_object* v_a_4774_, lean_object* v_b_4775_, lean_object* v_c_4776_){
_start:
{
lean_object* v_res_4777_; 
v_res_4777_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0(v_00_u03b1_4768_, v_xs_4769_, v_upperBound_4770_, v_perm_4771_, v_inst_4772_, v_R_4773_, v_a_4774_, v_b_4775_, v_c_4776_);
lean_dec_ref(v_perm_4771_);
lean_dec(v_upperBound_4770_);
lean_dec_ref(v_xs_4769_);
return v_res_4777_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0___redArg(lean_object* v_msg_4778_){
_start:
{
lean_object* v___x_4779_; lean_object* v___x_4780_; 
v___x_4779_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_4780_ = lean_panic_fn_borrowed(v___x_4779_, v_msg_4778_);
return v___x_4780_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0(lean_object* v_00_u03b1_4781_, lean_object* v_msg_4782_){
_start:
{
lean_object* v___x_4783_; 
v___x_4783_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0___redArg(v_msg_4782_);
return v___x_4783_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__1(lean_object* v_j_4784_, lean_object* v___x_4785_, lean_object* v_i_4786_, lean_object* v___x_4787_, lean_object* v_as_4788_, size_t v_i_4789_, size_t v_stop_4790_){
_start:
{
uint8_t v___x_4791_; 
v___x_4791_ = lean_usize_dec_eq(v_i_4789_, v_stop_4790_);
if (v___x_4791_ == 0)
{
uint8_t v___x_4792_; uint8_t v___y_4794_; lean_object* v___x_4798_; 
v___x_4792_ = 1;
v___x_4798_ = lean_array_uget_borrowed(v_as_4788_, v_i_4789_);
if (!lean_is_scalar(v___x_4798_))
{
uint8_t v___x_4800_; 
v___x_4800_ = lean_nat_dec_lt(v_i_4786_, v___x_4787_);
v___y_4794_ = v___x_4800_;
goto v___jp_4793_;
}
else
{
uint8_t v___x_4799_; 
v___x_4799_ = lean_nat_dec_lt(v_j_4784_, v___x_4785_);
v___y_4794_ = v___x_4799_;
goto v___jp_4793_;
}
v___jp_4793_:
{
if (v___y_4794_ == 0)
{
size_t v___x_4795_; size_t v___x_4796_; 
v___x_4795_ = ((size_t)1ULL);
v___x_4796_ = lean_usize_add(v_i_4789_, v___x_4795_);
v_i_4789_ = v___x_4796_;
goto _start;
}
else
{
return v___x_4792_;
}
}
}
else
{
uint8_t v___x_4801_; 
v___x_4801_ = 0;
return v___x_4801_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__1___boxed(lean_object* v_j_4802_, lean_object* v___x_4803_, lean_object* v_i_4804_, lean_object* v___x_4805_, lean_object* v_as_4806_, lean_object* v_i_4807_, lean_object* v_stop_4808_){
_start:
{
size_t v_i_boxed_4809_; size_t v_stop_boxed_4810_; uint8_t v_res_4811_; lean_object* v_r_4812_; 
v_i_boxed_4809_ = lean_unbox_usize(v_i_4807_);
lean_dec(v_i_4807_);
v_stop_boxed_4810_ = lean_unbox_usize(v_stop_4808_);
lean_dec(v_stop_4808_);
v_res_4811_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__1(v_j_4802_, v___x_4803_, v_i_4804_, v___x_4805_, v_as_4806_, v_i_boxed_4809_, v_stop_boxed_4810_);
lean_dec_ref(v_as_4806_);
lean_dec(v___x_4805_);
lean_dec(v_i_4804_);
lean_dec(v___x_4803_);
lean_dec(v_j_4802_);
v_r_4812_ = lean_box(v_res_4811_);
return v_r_4812_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__2(void){
_start:
{
lean_object* v___x_4815_; lean_object* v___x_4816_; lean_object* v___x_4817_; lean_object* v___x_4818_; lean_object* v___x_4819_; lean_object* v___x_4820_; 
v___x_4815_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__1));
v___x_4816_ = lean_unsigned_to_nat(10u);
v___x_4817_ = lean_unsigned_to_nat(425u);
v___x_4818_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__0));
v___x_4819_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4820_ = l_mkPanicMessageWithDecl(v___x_4819_, v___x_4818_, v___x_4817_, v___x_4816_, v___x_4815_);
return v___x_4820_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__4(void){
_start:
{
lean_object* v___x_4822_; lean_object* v___x_4823_; lean_object* v___x_4824_; lean_object* v___x_4825_; lean_object* v___x_4826_; lean_object* v___x_4827_; 
v___x_4822_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__3));
v___x_4823_ = lean_unsigned_to_nat(12u);
v___x_4824_ = lean_unsigned_to_nat(433u);
v___x_4825_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__0));
v___x_4826_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4827_ = l_mkPanicMessageWithDecl(v___x_4826_, v___x_4825_, v___x_4824_, v___x_4823_, v___x_4822_);
return v___x_4827_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg(lean_object* v_perm_4828_, lean_object* v_fixedArgs_4829_, lean_object* v_varyingArgs_4830_, lean_object* v_i_4831_, lean_object* v_j_4832_, lean_object* v_xs_4833_){
_start:
{
lean_object* v_lower_4835_; lean_object* v_upper_4836_; lean_object* v___x_4840_; uint8_t v___x_4841_; 
v___x_4840_ = lean_array_get_size(v_perm_4828_);
v___x_4841_ = lean_nat_dec_lt(v_i_4831_, v___x_4840_);
if (v___x_4841_ == 0)
{
lean_object* v___x_4842_; lean_object* v___x_4843_; uint8_t v___x_4844_; 
lean_dec(v_i_4831_);
lean_dec_ref(v_perm_4828_);
v___x_4842_ = lean_unsigned_to_nat(0u);
v___x_4843_ = lean_array_get_size(v_varyingArgs_4830_);
v___x_4844_ = lean_nat_dec_le(v_j_4832_, v___x_4842_);
if (v___x_4844_ == 0)
{
v_lower_4835_ = v_j_4832_;
v_upper_4836_ = v___x_4843_;
goto v___jp_4834_;
}
else
{
lean_dec(v_j_4832_);
v_lower_4835_ = v___x_4842_;
v_upper_4836_ = v___x_4843_;
goto v___jp_4834_;
}
}
else
{
lean_object* v___x_4845_; 
v___x_4845_ = lean_array_fget_borrowed(v_perm_4828_, v_i_4831_);
if (lean_obj_tag(v___x_4845_) == 1)
{
lean_object* v_val_4846_; lean_object* v___x_4847_; uint8_t v___x_4848_; 
v_val_4846_ = lean_ctor_get(v___x_4845_, 0);
v___x_4847_ = lean_array_get_size(v_fixedArgs_4829_);
v___x_4848_ = lean_nat_dec_lt(v_val_4846_, v___x_4847_);
if (v___x_4848_ == 0)
{
lean_object* v___x_4849_; lean_object* v___x_4850_; 
lean_dec_ref(v_xs_4833_);
lean_dec(v_j_4832_);
lean_dec(v_i_4831_);
lean_dec_ref(v_varyingArgs_4830_);
lean_dec_ref(v_perm_4828_);
v___x_4849_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__2, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__2);
v___x_4850_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0___redArg(v___x_4849_);
return v___x_4850_;
}
else
{
lean_object* v___x_4851_; lean_object* v___x_4852_; lean_object* v___x_4853_; lean_object* v___x_4854_; 
v___x_4851_ = lean_unsigned_to_nat(1u);
v___x_4852_ = lean_nat_add(v_i_4831_, v___x_4851_);
lean_dec(v_i_4831_);
v___x_4853_ = lean_array_fget_borrowed(v_fixedArgs_4829_, v_val_4846_);
lean_inc(v___x_4853_);
v___x_4854_ = lean_array_push(v_xs_4833_, v___x_4853_);
v_i_4831_ = v___x_4852_;
v_xs_4833_ = v___x_4854_;
goto _start;
}
}
else
{
lean_object* v___x_4856_; lean_object* v___y_4858_; lean_object* v___y_4859_; lean_object* v___y_4860_; lean_object* v_lower_4868_; lean_object* v_upper_4869_; uint8_t v___x_4877_; 
v___x_4856_ = lean_array_get_size(v_varyingArgs_4830_);
v___x_4877_ = lean_nat_dec_lt(v_j_4832_, v___x_4856_);
if (v___x_4877_ == 0)
{
lean_object* v___x_4878_; uint8_t v___x_4879_; 
lean_dec_ref(v_varyingArgs_4830_);
v___x_4878_ = lean_unsigned_to_nat(0u);
v___x_4879_ = lean_nat_dec_le(v_i_4831_, v___x_4878_);
if (v___x_4879_ == 0)
{
lean_inc(v_i_4831_);
v_lower_4868_ = v_i_4831_;
v_upper_4869_ = v___x_4840_;
goto v___jp_4867_;
}
else
{
v_lower_4868_ = v___x_4878_;
v_upper_4869_ = v___x_4840_;
goto v___jp_4867_;
}
}
else
{
lean_object* v___x_4880_; lean_object* v___x_4881_; lean_object* v___x_4882_; lean_object* v___x_4883_; lean_object* v___x_4884_; 
v___x_4880_ = lean_unsigned_to_nat(1u);
v___x_4881_ = lean_nat_add(v_i_4831_, v___x_4880_);
lean_dec(v_i_4831_);
v___x_4882_ = lean_nat_add(v_j_4832_, v___x_4880_);
v___x_4883_ = lean_array_fget_borrowed(v_varyingArgs_4830_, v_j_4832_);
lean_dec(v_j_4832_);
lean_inc(v___x_4883_);
v___x_4884_ = lean_array_push(v_xs_4833_, v___x_4883_);
v_i_4831_ = v___x_4881_;
v_j_4832_ = v___x_4882_;
v_xs_4833_ = v___x_4884_;
goto _start;
}
v___jp_4857_:
{
uint8_t v___x_4861_; 
v___x_4861_ = lean_nat_dec_lt(v___y_4859_, v___y_4860_);
if (v___x_4861_ == 0)
{
lean_dec(v___y_4860_);
lean_dec(v___y_4859_);
lean_dec_ref(v___y_4858_);
lean_dec(v_j_4832_);
lean_dec(v_i_4831_);
return v_xs_4833_;
}
else
{
size_t v___x_4862_; size_t v___x_4863_; uint8_t v___x_4864_; 
v___x_4862_ = lean_usize_of_nat(v___y_4859_);
lean_dec(v___y_4859_);
v___x_4863_ = lean_usize_of_nat(v___y_4860_);
lean_dec(v___y_4860_);
v___x_4864_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__1(v_j_4832_, v___x_4856_, v_i_4831_, v___x_4840_, v___y_4858_, v___x_4862_, v___x_4863_);
lean_dec_ref(v___y_4858_);
lean_dec(v_i_4831_);
lean_dec(v_j_4832_);
if (v___x_4864_ == 0)
{
return v_xs_4833_;
}
else
{
lean_object* v___x_4865_; lean_object* v___x_4866_; 
lean_dec_ref(v_xs_4833_);
v___x_4865_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__4, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__4);
v___x_4866_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0___redArg(v___x_4865_);
return v___x_4866_;
}
}
}
v___jp_4867_:
{
lean_object* v___x_4870_; lean_object* v_array_4871_; lean_object* v_start_4872_; lean_object* v_stop_4873_; uint8_t v___x_4874_; 
v___x_4870_ = l_Array_toSubarray___redArg(v_perm_4828_, v_lower_4868_, v_upper_4869_);
v_array_4871_ = lean_ctor_get(v___x_4870_, 0);
lean_inc_ref(v_array_4871_);
v_start_4872_ = lean_ctor_get(v___x_4870_, 1);
lean_inc(v_start_4872_);
v_stop_4873_ = lean_ctor_get(v___x_4870_, 2);
lean_inc(v_stop_4873_);
lean_dec_ref(v___x_4870_);
v___x_4874_ = lean_nat_dec_lt(v_start_4872_, v_stop_4873_);
if (v___x_4874_ == 0)
{
lean_dec(v_stop_4873_);
lean_dec(v_start_4872_);
lean_dec_ref(v_array_4871_);
lean_dec(v_j_4832_);
lean_dec(v_i_4831_);
return v_xs_4833_;
}
else
{
lean_object* v___x_4875_; uint8_t v___x_4876_; 
v___x_4875_ = lean_array_get_size(v_array_4871_);
v___x_4876_ = lean_nat_dec_le(v_stop_4873_, v___x_4875_);
if (v___x_4876_ == 0)
{
lean_dec(v_stop_4873_);
v___y_4858_ = v_array_4871_;
v___y_4859_ = v_start_4872_;
v___y_4860_ = v___x_4875_;
goto v___jp_4857_;
}
else
{
v___y_4858_ = v_array_4871_;
v___y_4859_ = v_start_4872_;
v___y_4860_ = v_stop_4873_;
goto v___jp_4857_;
}
}
}
}
}
v___jp_4834_:
{
lean_object* v___x_4837_; lean_object* v___x_4838_; lean_object* v___x_4839_; 
v___x_4837_ = l_Array_toSubarray___redArg(v_varyingArgs_4830_, v_lower_4835_, v_upper_4836_);
v___x_4838_ = l_Subarray_copy___redArg(v___x_4837_);
v___x_4839_ = l_Array_append___redArg(v_xs_4833_, v___x_4838_);
lean_dec_ref(v___x_4838_);
return v___x_4839_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___boxed(lean_object* v_perm_4886_, lean_object* v_fixedArgs_4887_, lean_object* v_varyingArgs_4888_, lean_object* v_i_4889_, lean_object* v_j_4890_, lean_object* v_xs_4891_){
_start:
{
lean_object* v_res_4892_; 
v_res_4892_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg(v_perm_4886_, v_fixedArgs_4887_, v_varyingArgs_4888_, v_i_4889_, v_j_4890_, v_xs_4891_);
lean_dec_ref(v_fixedArgs_4887_);
return v_res_4892_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go(lean_object* v_00_u03b1_4893_, lean_object* v_perm_4894_, lean_object* v_fixedArgs_4895_, lean_object* v_varyingArgs_4896_, lean_object* v_i_4897_, lean_object* v_j_4898_, lean_object* v_xs_4899_){
_start:
{
lean_object* v___x_4900_; 
v___x_4900_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg(v_perm_4894_, v_fixedArgs_4895_, v_varyingArgs_4896_, v_i_4897_, v_j_4898_, v_xs_4899_);
return v___x_4900_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___boxed(lean_object* v_00_u03b1_4901_, lean_object* v_perm_4902_, lean_object* v_fixedArgs_4903_, lean_object* v_varyingArgs_4904_, lean_object* v_i_4905_, lean_object* v_j_4906_, lean_object* v_xs_4907_){
_start:
{
lean_object* v_res_4908_; 
v_res_4908_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go(v_00_u03b1_4901_, v_perm_4902_, v_fixedArgs_4903_, v_varyingArgs_4904_, v_i_4905_, v_j_4906_, v_xs_4907_);
lean_dec_ref(v_fixedArgs_4903_);
return v_res_4908_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__2(void){
_start:
{
lean_object* v___x_4911_; lean_object* v___x_4912_; lean_object* v___x_4913_; lean_object* v___x_4914_; lean_object* v___x_4915_; lean_object* v___x_4916_; 
v___x_4911_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__1));
v___x_4912_ = lean_unsigned_to_nat(2u);
v___x_4913_ = lean_unsigned_to_nat(416u);
v___x_4914_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__0));
v___x_4915_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4916_ = l_mkPanicMessageWithDecl(v___x_4915_, v___x_4914_, v___x_4913_, v___x_4912_, v___x_4911_);
return v___x_4916_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___redArg(lean_object* v_perm_4917_, lean_object* v_fixedArgs_4918_, lean_object* v_varyingArgs_4919_){
_start:
{
lean_object* v___x_4920_; lean_object* v___x_4921_; uint8_t v___x_4922_; 
v___x_4920_ = lean_array_get_size(v_fixedArgs_4918_);
v___x_4921_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_4917_);
v___x_4922_ = lean_nat_dec_eq(v___x_4920_, v___x_4921_);
lean_dec(v___x_4921_);
if (v___x_4922_ == 0)
{
lean_object* v___x_4923_; lean_object* v___x_4924_; 
lean_dec_ref(v_varyingArgs_4919_);
lean_dec_ref(v_perm_4917_);
v___x_4923_ = lean_obj_once(&l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__2, &l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__2_once, _init_l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__2);
v___x_4924_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0___redArg(v___x_4923_);
return v___x_4924_;
}
else
{
lean_object* v___x_4925_; lean_object* v___x_4926_; lean_object* v___x_4927_; 
v___x_4925_ = lean_unsigned_to_nat(0u);
v___x_4926_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__3));
v___x_4927_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg(v_perm_4917_, v_fixedArgs_4918_, v_varyingArgs_4919_, v___x_4925_, v___x_4925_, v___x_4926_);
return v___x_4927_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___redArg___boxed(lean_object* v_perm_4928_, lean_object* v_fixedArgs_4929_, lean_object* v_varyingArgs_4930_){
_start:
{
lean_object* v_res_4931_; 
v_res_4931_ = l_Lean_Elab_FixedParamPerm_buildArgs___redArg(v_perm_4928_, v_fixedArgs_4929_, v_varyingArgs_4930_);
lean_dec_ref(v_fixedArgs_4929_);
return v_res_4931_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_buildArgs(lean_object* v_00_u03b1_4932_, lean_object* v_perm_4933_, lean_object* v_fixedArgs_4934_, lean_object* v_varyingArgs_4935_){
_start:
{
lean_object* v___x_4936_; 
v___x_4936_ = l_Lean_Elab_FixedParamPerm_buildArgs___redArg(v_perm_4933_, v_fixedArgs_4934_, v_varyingArgs_4935_);
return v___x_4936_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___boxed(lean_object* v_00_u03b1_4937_, lean_object* v_perm_4938_, lean_object* v_fixedArgs_4939_, lean_object* v_varyingArgs_4940_){
_start:
{
lean_object* v_res_4941_; 
v_res_4941_ = l_Lean_Elab_FixedParamPerm_buildArgs(v_00_u03b1_4937_, v_perm_4938_, v_fixedArgs_4939_, v_varyingArgs_4940_);
lean_dec_ref(v_fixedArgs_4939_);
return v_res_4941_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__1(lean_object* v_x_4942_, lean_object* v_x_4943_){
_start:
{
if (!lean_is_scalar(v_x_4942_))
{
if (!lean_is_scalar(v_x_4943_))
{
lean_object* v_val_4947_; lean_object* v_val_4948_; uint8_t v___x_4949_; 
v_val_4947_ = lean_ctor_get(v_x_4942_, 0);
v_val_4948_ = lean_ctor_get(v_x_4943_, 0);
v___x_4949_ = lean_nat_dec_eq(v_val_4947_, v_val_4948_);
return v___x_4949_;
}
else
{
uint8_t v___x_4946_; 
v___x_4946_ = 0;
return v___x_4946_;
}
}
else
{
if (!lean_is_scalar(v_x_4943_))
{
uint8_t v___x_4945_; 
v___x_4945_ = 0;
return v___x_4945_;
}
else
{
uint8_t v___x_4944_; 
v___x_4944_ = 1;
return v___x_4944_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__1___boxed(lean_object* v_x_4950_, lean_object* v_x_4951_){
_start:
{
uint8_t v_res_4952_; lean_object* v_r_4953_; 
v_res_4952_ = l_instBEqOption_beq___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__1(v_x_4950_, v_x_4951_);
lean_dec(v_x_4951_);
lean_dec(v_x_4950_);
v_r_4953_ = lean_box(v_res_4952_);
return v_r_4953_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg(lean_object* v_xs_4954_, lean_object* v_ys_4955_, lean_object* v_x_4956_){
_start:
{
lean_object* v_zero_4957_; uint8_t v_isZero_4958_; 
v_zero_4957_ = lean_unsigned_to_nat(0u);
v_isZero_4958_ = lean_nat_dec_eq(v_x_4956_, v_zero_4957_);
if (v_isZero_4958_ == 1)
{
lean_dec(v_x_4956_);
return v_isZero_4958_;
}
else
{
lean_object* v_one_4959_; lean_object* v_n_4960_; lean_object* v___x_4961_; lean_object* v___x_4962_; uint8_t v___x_4963_; 
v_one_4959_ = lean_unsigned_to_nat(1u);
v_n_4960_ = lean_nat_sub(v_x_4956_, v_one_4959_);
lean_dec(v_x_4956_);
v___x_4961_ = lean_array_fget_borrowed(v_xs_4954_, v_n_4960_);
v___x_4962_ = lean_array_fget_borrowed(v_ys_4955_, v_n_4960_);
v___x_4963_ = l_instBEqOption_beq___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__1(v___x_4961_, v___x_4962_);
if (v___x_4963_ == 0)
{
lean_dec(v_n_4960_);
return v___x_4963_;
}
else
{
v_x_4956_ = v_n_4960_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg___boxed(lean_object* v_xs_4965_, lean_object* v_ys_4966_, lean_object* v_x_4967_){
_start:
{
uint8_t v_res_4968_; lean_object* v_r_4969_; 
v_res_4968_ = l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg(v_xs_4965_, v_ys_4966_, v_x_4967_);
lean_dec_ref(v_ys_4966_);
lean_dec_ref(v_xs_4965_);
v_r_4969_ = lean_box(v_res_4968_);
return v_r_4969_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__0(size_t v_sz_4970_, size_t v_i_4971_, lean_object* v_bs_4972_){
_start:
{
uint8_t v___x_4973_; 
v___x_4973_ = lean_usize_dec_lt(v_i_4971_, v_sz_4970_);
if (v___x_4973_ == 0)
{
return v_bs_4972_;
}
else
{
lean_object* v_v_4974_; lean_object* v___x_4975_; lean_object* v_bs_x27_4976_; lean_object* v___x_4977_; size_t v___x_4978_; size_t v___x_4979_; lean_object* v___x_4980_; 
v_v_4974_ = lean_array_uget(v_bs_4972_, v_i_4971_);
v___x_4975_ = lean_unsigned_to_nat(0u);
v_bs_x27_4976_ = lean_array_uset(v_bs_4972_, v_i_4971_, v___x_4975_);
v___x_4977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4977_, 0, v_v_4974_);
v___x_4978_ = ((size_t)1ULL);
v___x_4979_ = lean_usize_add(v_i_4971_, v___x_4978_);
v___x_4980_ = lean_array_uset(v_bs_x27_4976_, v_i_4971_, v___x_4977_);
v_i_4971_ = v___x_4979_;
v_bs_4972_ = v___x_4980_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__0___boxed(lean_object* v_sz_4982_, lean_object* v_i_4983_, lean_object* v_bs_4984_){
_start:
{
size_t v_sz_boxed_4985_; size_t v_i_boxed_4986_; lean_object* v_res_4987_; 
v_sz_boxed_4985_ = lean_unbox_usize(v_sz_4982_);
lean_dec(v_sz_4982_);
v_i_boxed_4986_ = lean_unbox_usize(v_i_4983_);
lean_dec(v_i_4983_);
v_res_4987_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__0(v_sz_boxed_4985_, v_i_boxed_4986_, v_bs_4984_);
return v_res_4987_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__3(lean_object* v_fixedParamPerms_4988_, lean_object* v_as_4989_, size_t v_i_4990_, size_t v_stop_4991_){
_start:
{
uint8_t v___x_4992_; 
v___x_4992_ = lean_usize_dec_eq(v_i_4990_, v_stop_4991_);
if (v___x_4992_ == 0)
{
lean_object* v_numFixed_4993_; uint8_t v___x_4994_; lean_object* v___x_4995_; lean_object* v___x_4996_; size_t v_sz_4997_; size_t v___x_4998_; lean_object* v___x_4999_; lean_object* v___x_5000_; lean_object* v___x_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; lean_object* v___x_5004_; lean_object* v___x_5005_; uint8_t v___x_5006_; 
v_numFixed_4993_ = lean_ctor_get(v_fixedParamPerms_4988_, 0);
v___x_4994_ = 1;
v___x_4995_ = lean_array_uget_borrowed(v_as_4989_, v_i_4990_);
lean_inc(v_numFixed_4993_);
v___x_4996_ = l_Array_range(v_numFixed_4993_);
v_sz_4997_ = lean_array_size(v___x_4996_);
v___x_4998_ = ((size_t)0ULL);
v___x_4999_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__0(v_sz_4997_, v___x_4998_, v___x_4996_);
v___x_5000_ = lean_array_get_size(v___x_4995_);
v___x_5001_ = lean_nat_sub(v___x_5000_, v_numFixed_4993_);
v___x_5002_ = lean_box(0);
v___x_5003_ = lean_mk_array(v___x_5001_, v___x_5002_);
v___x_5004_ = l_Array_append___redArg(v___x_4999_, v___x_5003_);
lean_dec_ref(v___x_5003_);
v___x_5005_ = lean_array_get_size(v___x_5004_);
v___x_5006_ = lean_nat_dec_eq(v___x_5000_, v___x_5005_);
if (v___x_5006_ == 0)
{
lean_dec_ref(v___x_5004_);
lean_dec_ref(v_fixedParamPerms_4988_);
return v___x_4994_;
}
else
{
uint8_t v___x_5007_; 
v___x_5007_ = l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg(v___x_4995_, v___x_5004_, v___x_5000_);
lean_dec_ref(v___x_5004_);
if (v___x_5007_ == 0)
{
lean_dec_ref(v_fixedParamPerms_4988_);
return v___x_4994_;
}
else
{
size_t v___x_5008_; size_t v___x_5009_; 
v___x_5008_ = ((size_t)1ULL);
v___x_5009_ = lean_usize_add(v_i_4990_, v___x_5008_);
v_i_4990_ = v___x_5009_;
goto _start;
}
}
}
else
{
uint8_t v___x_5011_; 
lean_dec_ref(v_fixedParamPerms_4988_);
v___x_5011_ = 0;
return v___x_5011_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__3___boxed(lean_object* v_fixedParamPerms_5012_, lean_object* v_as_5013_, lean_object* v_i_5014_, lean_object* v_stop_5015_){
_start:
{
size_t v_i_boxed_5016_; size_t v_stop_boxed_5017_; uint8_t v_res_5018_; lean_object* v_r_5019_; 
v_i_boxed_5016_ = lean_unbox_usize(v_i_5014_);
lean_dec(v_i_5014_);
v_stop_boxed_5017_ = lean_unbox_usize(v_stop_5015_);
lean_dec(v_stop_5015_);
v_res_5018_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__3(v_fixedParamPerms_5012_, v_as_5013_, v_i_boxed_5016_, v_stop_boxed_5017_);
lean_dec_ref(v_as_5013_);
v_r_5019_ = lean_box(v_res_5018_);
return v_r_5019_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_FixedParamPerms_fixedArePrefix(lean_object* v_fixedParamPerms_5020_){
_start:
{
lean_object* v_perms_5021_; lean_object* v___x_5022_; lean_object* v___x_5023_; uint8_t v___x_5024_; 
v_perms_5021_ = lean_ctor_get(v_fixedParamPerms_5020_, 1);
lean_inc_ref(v_perms_5021_);
v___x_5022_ = lean_unsigned_to_nat(0u);
v___x_5023_ = lean_array_get_size(v_perms_5021_);
v___x_5024_ = lean_nat_dec_lt(v___x_5022_, v___x_5023_);
if (v___x_5024_ == 0)
{
uint8_t v___x_5025_; 
lean_dec_ref(v_perms_5021_);
lean_dec_ref(v_fixedParamPerms_5020_);
v___x_5025_ = 1;
return v___x_5025_;
}
else
{
if (v___x_5024_ == 0)
{
lean_dec_ref(v_perms_5021_);
lean_dec_ref(v_fixedParamPerms_5020_);
return v___x_5024_;
}
else
{
size_t v___x_5026_; size_t v___x_5027_; uint8_t v___x_5028_; 
v___x_5026_ = ((size_t)0ULL);
v___x_5027_ = lean_usize_of_nat(v___x_5023_);
v___x_5028_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__3(v_fixedParamPerms_5020_, v_perms_5021_, v___x_5026_, v___x_5027_);
lean_dec_ref(v_perms_5021_);
if (v___x_5028_ == 0)
{
return v___x_5024_;
}
else
{
uint8_t v___x_5029_; 
v___x_5029_ = 0;
return v___x_5029_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerms_fixedArePrefix___boxed(lean_object* v_fixedParamPerms_5030_){
_start:
{
uint8_t v_res_5031_; lean_object* v_r_5032_; 
v_res_5031_ = l_Lean_Elab_FixedParamPerms_fixedArePrefix(v_fixedParamPerms_5030_);
v_r_5032_ = lean_box(v_res_5031_);
return v_r_5032_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2(lean_object* v_xs_5033_, lean_object* v_ys_5034_, lean_object* v_hsz_5035_, lean_object* v_x_5036_, lean_object* v_x_5037_){
_start:
{
uint8_t v___x_5038_; 
v___x_5038_ = l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg(v_xs_5033_, v_ys_5034_, v_x_5036_);
return v___x_5038_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___boxed(lean_object* v_xs_5039_, lean_object* v_ys_5040_, lean_object* v_hsz_5041_, lean_object* v_x_5042_, lean_object* v_x_5043_){
_start:
{
uint8_t v_res_5044_; lean_object* v_r_5045_; 
v_res_5044_ = l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2(v_xs_5039_, v_ys_5040_, v_hsz_5041_, v_x_5042_, v_x_5043_);
lean_dec_ref(v_ys_5040_);
lean_dec_ref(v_xs_5039_);
v_r_5045_ = lean_box(v_res_5044_);
return v_r_5045_;
}
}
static lean_object* _init_l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0___closed__0(void){
_start:
{
lean_object* v___x_5046_; lean_object* v___x_5047_; 
v___x_5046_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_5047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5047_, 0, v___x_5046_);
lean_ctor_set(v___x_5047_, 1, v___x_5046_);
return v___x_5047_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0(lean_object* v_msg_5048_){
_start:
{
lean_object* v___f_5049_; lean_object* v___f_5050_; lean_object* v___f_5051_; lean_object* v___f_5052_; lean_object* v___f_5053_; lean_object* v___f_5054_; lean_object* v___f_5055_; lean_object* v___x_5056_; lean_object* v___x_5057_; lean_object* v___x_5058_; lean_object* v___x_5059_; lean_object* v___x_5060_; lean_object* v___x_5061_; lean_object* v___x_5062_; lean_object* v___x_5063_; 
v___f_5049_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__0));
v___f_5050_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__1));
v___f_5051_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__2));
v___f_5052_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__3));
v___f_5053_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__4));
v___f_5054_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__5));
v___f_5055_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__6));
v___x_5056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5056_, 0, v___f_5049_);
lean_ctor_set(v___x_5056_, 1, v___f_5050_);
v___x_5057_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5057_, 0, v___x_5056_);
lean_ctor_set(v___x_5057_, 1, v___f_5051_);
lean_ctor_set(v___x_5057_, 2, v___f_5052_);
lean_ctor_set(v___x_5057_, 3, v___f_5053_);
lean_ctor_set(v___x_5057_, 4, v___f_5054_);
v___x_5058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5058_, 0, v___x_5057_);
lean_ctor_set(v___x_5058_, 1, v___f_5055_);
v___x_5059_ = ((lean_object*)(l_Lean_Elab_instInhabitedFixedParamPerms_default));
v___x_5060_ = lean_obj_once(&l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0___closed__0, &l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0___closed__0_once, _init_l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0___closed__0);
v___x_5061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5061_, 0, v___x_5059_);
lean_ctor_set(v___x_5061_, 1, v___x_5060_);
v___x_5062_ = l_instInhabitedOfMonad___redArg(v___x_5058_, v___x_5061_);
v___x_5063_ = lean_panic_fn_borrowed(v___x_5062_, v_msg_5048_);
lean_dec(v___x_5062_);
return v___x_5063_;
}
}
static lean_object* _init_l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3___closed__0(void){
_start:
{
lean_object* v___x_5064_; lean_object* v___x_5065_; 
v___x_5064_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_5065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5065_, 0, v___x_5064_);
return v___x_5065_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3(lean_object* v_msg_5066_){
_start:
{
lean_object* v___f_5067_; lean_object* v___f_5068_; lean_object* v___f_5069_; lean_object* v___f_5070_; lean_object* v___f_5071_; lean_object* v___f_5072_; lean_object* v___f_5073_; lean_object* v___x_5074_; lean_object* v___x_5075_; lean_object* v___x_5076_; lean_object* v___x_5077_; lean_object* v___x_5078_; lean_object* v___x_5079_; 
v___f_5067_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__0));
v___f_5068_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__1));
v___f_5069_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__2));
v___f_5070_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__3));
v___f_5071_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__4));
v___f_5072_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__5));
v___f_5073_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__6));
v___x_5074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5074_, 0, v___f_5067_);
lean_ctor_set(v___x_5074_, 1, v___f_5068_);
v___x_5075_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5075_, 0, v___x_5074_);
lean_ctor_set(v___x_5075_, 1, v___f_5069_);
lean_ctor_set(v___x_5075_, 2, v___f_5070_);
lean_ctor_set(v___x_5075_, 3, v___f_5071_);
lean_ctor_set(v___x_5075_, 4, v___f_5072_);
v___x_5076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5076_, 0, v___x_5075_);
lean_ctor_set(v___x_5076_, 1, v___f_5073_);
v___x_5077_ = lean_obj_once(&l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3___closed__0, &l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3___closed__0_once, _init_l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3___closed__0);
v___x_5078_ = l_instInhabitedOfMonad___redArg(v___x_5076_, v___x_5077_);
v___x_5079_ = lean_panic_fn_borrowed(v___x_5078_, v_msg_5066_);
lean_dec(v___x_5078_);
return v___x_5079_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__5(lean_object* v___x_5080_, lean_object* v___x_5081_, lean_object* v___x_5082_, lean_object* v_as_5083_, size_t v_sz_5084_, size_t v_i_5085_, lean_object* v_b_5086_){
_start:
{
lean_object* v_a_5088_; uint8_t v___x_5092_; 
v___x_5092_ = lean_usize_dec_lt(v_i_5085_, v_sz_5084_);
if (v___x_5092_ == 0)
{
return v_b_5086_;
}
else
{
lean_object* v_fst_5093_; lean_object* v_snd_5094_; lean_object* v___x_5096_; uint8_t v_isShared_5097_; uint8_t v_isSharedCheck_5119_; 
v_fst_5093_ = lean_ctor_get(v_b_5086_, 0);
v_snd_5094_ = lean_ctor_get(v_b_5086_, 1);
v_isSharedCheck_5119_ = !lean_is_exclusive(v_b_5086_);
if (v_isSharedCheck_5119_ == 0)
{
v___x_5096_ = v_b_5086_;
v_isShared_5097_ = v_isSharedCheck_5119_;
goto v_resetjp_5095_;
}
else
{
lean_inc(v_snd_5094_);
lean_inc(v_fst_5093_);
lean_dec(v_b_5086_);
v___x_5096_ = lean_box(0);
v_isShared_5097_ = v_isSharedCheck_5119_;
goto v_resetjp_5095_;
}
v_resetjp_5095_:
{
lean_object* v___x_5098_; lean_object* v_a_5099_; lean_object* v___x_5100_; 
v___x_5098_ = lean_box(0);
v_a_5099_ = lean_array_uget_borrowed(v_as_5083_, v_i_5085_);
v___x_5100_ = lean_array_get_borrowed(v___x_5098_, v___x_5080_, v_a_5099_);
if (lean_obj_tag(v___x_5100_) == 1)
{
lean_object* v_val_5101_; uint8_t v___x_5102_; lean_object* v___x_5103_; lean_object* v___x_5104_; uint8_t v___x_5105_; 
v_val_5101_ = lean_ctor_get(v___x_5100_, 0);
v___x_5102_ = 0;
v___x_5103_ = lean_box(v___x_5102_);
v___x_5104_ = lean_array_get(v___x_5103_, v_fst_5093_, v_val_5101_);
lean_dec(v___x_5103_);
v___x_5105_ = lean_unbox(v___x_5104_);
lean_dec(v___x_5104_);
if (v___x_5105_ == 0)
{
uint8_t v_changed_5106_; lean_object* v___x_5107_; lean_object* v___x_5108_; lean_object* v___x_5109_; lean_object* v___x_5111_; 
lean_dec(v_snd_5094_);
v_changed_5106_ = lean_nat_dec_eq(v___x_5081_, v___x_5082_);
v___x_5107_ = lean_box(v_changed_5106_);
v___x_5108_ = lean_array_set(v_fst_5093_, v_val_5101_, v___x_5107_);
v___x_5109_ = lean_box(v_changed_5106_);
if (v_isShared_5097_ == 0)
{
lean_ctor_set(v___x_5096_, 1, v___x_5109_);
lean_ctor_set(v___x_5096_, 0, v___x_5108_);
v___x_5111_ = v___x_5096_;
goto v_reusejp_5110_;
}
else
{
lean_object* v_reuseFailAlloc_5112_; 
v_reuseFailAlloc_5112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5112_, 0, v___x_5108_);
lean_ctor_set(v_reuseFailAlloc_5112_, 1, v___x_5109_);
v___x_5111_ = v_reuseFailAlloc_5112_;
goto v_reusejp_5110_;
}
v_reusejp_5110_:
{
v_a_5088_ = v___x_5111_;
goto v___jp_5087_;
}
}
else
{
lean_object* v___x_5114_; 
if (v_isShared_5097_ == 0)
{
v___x_5114_ = v___x_5096_;
goto v_reusejp_5113_;
}
else
{
lean_object* v_reuseFailAlloc_5115_; 
v_reuseFailAlloc_5115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5115_, 0, v_fst_5093_);
lean_ctor_set(v_reuseFailAlloc_5115_, 1, v_snd_5094_);
v___x_5114_ = v_reuseFailAlloc_5115_;
goto v_reusejp_5113_;
}
v_reusejp_5113_:
{
v_a_5088_ = v___x_5114_;
goto v___jp_5087_;
}
}
}
else
{
lean_object* v___x_5117_; 
if (v_isShared_5097_ == 0)
{
v___x_5117_ = v___x_5096_;
goto v_reusejp_5116_;
}
else
{
lean_object* v_reuseFailAlloc_5118_; 
v_reuseFailAlloc_5118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5118_, 0, v_fst_5093_);
lean_ctor_set(v_reuseFailAlloc_5118_, 1, v_snd_5094_);
v___x_5117_ = v_reuseFailAlloc_5118_;
goto v_reusejp_5116_;
}
v_reusejp_5116_:
{
v_a_5088_ = v___x_5117_;
goto v___jp_5087_;
}
}
}
}
v___jp_5087_:
{
size_t v___x_5089_; size_t v___x_5090_; 
v___x_5089_ = ((size_t)1ULL);
v___x_5090_ = lean_usize_add(v_i_5085_, v___x_5089_);
v_i_5085_ = v___x_5090_;
v_b_5086_ = v_a_5088_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__5___boxed(lean_object* v___x_5120_, lean_object* v___x_5121_, lean_object* v___x_5122_, lean_object* v_as_5123_, lean_object* v_sz_5124_, lean_object* v_i_5125_, lean_object* v_b_5126_){
_start:
{
size_t v_sz_boxed_5127_; size_t v_i_boxed_5128_; lean_object* v_res_5129_; 
v_sz_boxed_5127_ = lean_unbox_usize(v_sz_5124_);
lean_dec(v_sz_5124_);
v_i_boxed_5128_ = lean_unbox_usize(v_i_5125_);
lean_dec(v_i_5125_);
v_res_5129_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__5(v___x_5120_, v___x_5121_, v___x_5122_, v_as_5123_, v_sz_boxed_5127_, v_i_boxed_5128_, v_b_5126_);
lean_dec_ref(v_as_5123_);
lean_dec(v___x_5122_);
lean_dec(v___x_5121_);
lean_dec_ref(v___x_5120_);
return v_res_5129_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg(lean_object* v_upperBound_5130_, lean_object* v___x_5131_, lean_object* v_fixedParamPerms_5132_, lean_object* v_next_5133_, lean_object* v___x_5134_, lean_object* v___x_5135_, lean_object* v_a_5136_, lean_object* v_b_5137_){
_start:
{
lean_object* v_a_5139_; uint8_t v___x_5143_; 
v___x_5143_ = lean_nat_dec_lt(v_a_5136_, v_upperBound_5130_);
if (v___x_5143_ == 0)
{
lean_dec(v_a_5136_);
return v_b_5137_;
}
else
{
lean_object* v_fst_5144_; lean_object* v_snd_5145_; lean_object* v___x_5147_; uint8_t v_isShared_5148_; uint8_t v_isSharedCheck_5180_; 
v_fst_5144_ = lean_ctor_get(v_b_5137_, 0);
v_snd_5145_ = lean_ctor_get(v_b_5137_, 1);
v_isSharedCheck_5180_ = !lean_is_exclusive(v_b_5137_);
if (v_isSharedCheck_5180_ == 0)
{
v___x_5147_ = v_b_5137_;
v_isShared_5148_ = v_isSharedCheck_5180_;
goto v_resetjp_5146_;
}
else
{
lean_inc(v_snd_5145_);
lean_inc(v_fst_5144_);
lean_dec(v_b_5137_);
v___x_5147_ = lean_box(0);
v_isShared_5148_ = v_isSharedCheck_5180_;
goto v_resetjp_5146_;
}
v_resetjp_5146_:
{
lean_object* v___x_5149_; 
v___x_5149_ = lean_array_fget_borrowed(v___x_5131_, v_a_5136_);
if (lean_obj_tag(v___x_5149_) == 1)
{
lean_object* v_val_5150_; uint8_t v___x_5151_; lean_object* v___x_5152_; lean_object* v___x_5153_; uint8_t v___x_5154_; 
v_val_5150_ = lean_ctor_get(v___x_5149_, 0);
v___x_5151_ = 0;
v___x_5152_ = lean_box(v___x_5151_);
v___x_5153_ = lean_array_get(v___x_5152_, v_fst_5144_, v_val_5150_);
lean_dec(v___x_5152_);
v___x_5154_ = lean_unbox(v___x_5153_);
lean_dec(v___x_5153_);
if (v___x_5154_ == 0)
{
lean_object* v___x_5156_; 
if (v_isShared_5148_ == 0)
{
v___x_5156_ = v___x_5147_;
goto v_reusejp_5155_;
}
else
{
lean_object* v_reuseFailAlloc_5157_; 
v_reuseFailAlloc_5157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5157_, 0, v_fst_5144_);
lean_ctor_set(v_reuseFailAlloc_5157_, 1, v_snd_5145_);
v___x_5156_ = v_reuseFailAlloc_5157_;
goto v_reusejp_5155_;
}
v_reusejp_5155_:
{
v_a_5139_ = v___x_5156_;
goto v___jp_5138_;
}
}
else
{
lean_object* v_revDeps_5158_; lean_object* v___x_5159_; lean_object* v___x_5160_; lean_object* v___x_5161_; lean_object* v___x_5163_; 
v_revDeps_5158_ = lean_ctor_get(v_fixedParamPerms_5132_, 2);
v___x_5159_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_5160_ = lean_array_get_borrowed(v___x_5159_, v_revDeps_5158_, v_next_5133_);
v___x_5161_ = lean_array_get_borrowed(v___x_5159_, v___x_5160_, v_a_5136_);
if (v_isShared_5148_ == 0)
{
v___x_5163_ = v___x_5147_;
goto v_reusejp_5162_;
}
else
{
lean_object* v_reuseFailAlloc_5176_; 
v_reuseFailAlloc_5176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5176_, 0, v_fst_5144_);
lean_ctor_set(v_reuseFailAlloc_5176_, 1, v_snd_5145_);
v___x_5163_ = v_reuseFailAlloc_5176_;
goto v_reusejp_5162_;
}
v_reusejp_5162_:
{
size_t v_sz_5164_; size_t v___x_5165_; lean_object* v___x_5166_; lean_object* v_fst_5167_; lean_object* v_snd_5168_; lean_object* v___x_5170_; uint8_t v_isShared_5171_; uint8_t v_isSharedCheck_5175_; 
v_sz_5164_ = lean_array_size(v___x_5161_);
v___x_5165_ = ((size_t)0ULL);
v___x_5166_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__5(v___x_5131_, v___x_5134_, v___x_5135_, v___x_5161_, v_sz_5164_, v___x_5165_, v___x_5163_);
v_fst_5167_ = lean_ctor_get(v___x_5166_, 0);
v_snd_5168_ = lean_ctor_get(v___x_5166_, 1);
v_isSharedCheck_5175_ = !lean_is_exclusive(v___x_5166_);
if (v_isSharedCheck_5175_ == 0)
{
v___x_5170_ = v___x_5166_;
v_isShared_5171_ = v_isSharedCheck_5175_;
goto v_resetjp_5169_;
}
else
{
lean_inc(v_snd_5168_);
lean_inc(v_fst_5167_);
lean_dec(v___x_5166_);
v___x_5170_ = lean_box(0);
v_isShared_5171_ = v_isSharedCheck_5175_;
goto v_resetjp_5169_;
}
v_resetjp_5169_:
{
lean_object* v___x_5173_; 
if (v_isShared_5171_ == 0)
{
v___x_5173_ = v___x_5170_;
goto v_reusejp_5172_;
}
else
{
lean_object* v_reuseFailAlloc_5174_; 
v_reuseFailAlloc_5174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5174_, 0, v_fst_5167_);
lean_ctor_set(v_reuseFailAlloc_5174_, 1, v_snd_5168_);
v___x_5173_ = v_reuseFailAlloc_5174_;
goto v_reusejp_5172_;
}
v_reusejp_5172_:
{
v_a_5139_ = v___x_5173_;
goto v___jp_5138_;
}
}
}
}
}
else
{
lean_object* v___x_5178_; 
if (v_isShared_5148_ == 0)
{
v___x_5178_ = v___x_5147_;
goto v_reusejp_5177_;
}
else
{
lean_object* v_reuseFailAlloc_5179_; 
v_reuseFailAlloc_5179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5179_, 0, v_fst_5144_);
lean_ctor_set(v_reuseFailAlloc_5179_, 1, v_snd_5145_);
v___x_5178_ = v_reuseFailAlloc_5179_;
goto v_reusejp_5177_;
}
v_reusejp_5177_:
{
v_a_5139_ = v___x_5178_;
goto v___jp_5138_;
}
}
}
}
v___jp_5138_:
{
lean_object* v___x_5140_; lean_object* v___x_5141_; 
v___x_5140_ = lean_unsigned_to_nat(1u);
v___x_5141_ = lean_nat_add(v_a_5136_, v___x_5140_);
lean_dec(v_a_5136_);
v_a_5136_ = v___x_5141_;
v_b_5137_ = v_a_5139_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg___boxed(lean_object* v_upperBound_5181_, lean_object* v___x_5182_, lean_object* v_fixedParamPerms_5183_, lean_object* v_next_5184_, lean_object* v___x_5185_, lean_object* v___x_5186_, lean_object* v_a_5187_, lean_object* v_b_5188_){
_start:
{
lean_object* v_res_5189_; 
v_res_5189_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg(v_upperBound_5181_, v___x_5182_, v_fixedParamPerms_5183_, v_next_5184_, v___x_5185_, v___x_5186_, v_a_5187_, v_b_5188_);
lean_dec(v___x_5186_);
lean_dec(v___x_5185_);
lean_dec(v_next_5184_);
lean_dec_ref(v_fixedParamPerms_5183_);
lean_dec_ref(v___x_5182_);
lean_dec(v_upperBound_5181_);
return v_res_5189_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg(lean_object* v_upperBound_5190_, lean_object* v___x_5191_, lean_object* v_fixedParamPerms_5192_, lean_object* v___x_5193_, lean_object* v___x_5194_, lean_object* v_a_5195_, lean_object* v_b_5196_){
_start:
{
uint8_t v___x_5197_; 
v___x_5197_ = lean_nat_dec_lt(v_a_5195_, v_upperBound_5190_);
if (v___x_5197_ == 0)
{
lean_dec(v_a_5195_);
return v_b_5196_;
}
else
{
lean_object* v_fst_5198_; lean_object* v_snd_5199_; lean_object* v___x_5201_; uint8_t v_isShared_5202_; uint8_t v_isSharedCheck_5222_; 
v_fst_5198_ = lean_ctor_get(v_b_5196_, 0);
v_snd_5199_ = lean_ctor_get(v_b_5196_, 1);
v_isSharedCheck_5222_ = !lean_is_exclusive(v_b_5196_);
if (v_isSharedCheck_5222_ == 0)
{
v___x_5201_ = v_b_5196_;
v_isShared_5202_ = v_isSharedCheck_5222_;
goto v_resetjp_5200_;
}
else
{
lean_inc(v_snd_5199_);
lean_inc(v_fst_5198_);
lean_dec(v_b_5196_);
v___x_5201_ = lean_box(0);
v_isShared_5202_ = v_isSharedCheck_5222_;
goto v_resetjp_5200_;
}
v_resetjp_5200_:
{
lean_object* v___x_5203_; lean_object* v___x_5204_; lean_object* v___x_5205_; lean_object* v___x_5207_; 
v___x_5203_ = lean_array_fget_borrowed(v___x_5191_, v_a_5195_);
v___x_5204_ = lean_array_get_size(v___x_5203_);
v___x_5205_ = lean_unsigned_to_nat(0u);
if (v_isShared_5202_ == 0)
{
v___x_5207_ = v___x_5201_;
goto v_reusejp_5206_;
}
else
{
lean_object* v_reuseFailAlloc_5221_; 
v_reuseFailAlloc_5221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5221_, 0, v_fst_5198_);
lean_ctor_set(v_reuseFailAlloc_5221_, 1, v_snd_5199_);
v___x_5207_ = v_reuseFailAlloc_5221_;
goto v_reusejp_5206_;
}
v_reusejp_5206_:
{
lean_object* v___x_5208_; lean_object* v_fst_5209_; lean_object* v_snd_5210_; lean_object* v___x_5212_; uint8_t v_isShared_5213_; uint8_t v_isSharedCheck_5220_; 
v___x_5208_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg(v___x_5204_, v___x_5203_, v_fixedParamPerms_5192_, v_a_5195_, v___x_5193_, v___x_5194_, v___x_5205_, v___x_5207_);
v_fst_5209_ = lean_ctor_get(v___x_5208_, 0);
v_snd_5210_ = lean_ctor_get(v___x_5208_, 1);
v_isSharedCheck_5220_ = !lean_is_exclusive(v___x_5208_);
if (v_isSharedCheck_5220_ == 0)
{
v___x_5212_ = v___x_5208_;
v_isShared_5213_ = v_isSharedCheck_5220_;
goto v_resetjp_5211_;
}
else
{
lean_inc(v_snd_5210_);
lean_inc(v_fst_5209_);
lean_dec(v___x_5208_);
v___x_5212_ = lean_box(0);
v_isShared_5213_ = v_isSharedCheck_5220_;
goto v_resetjp_5211_;
}
v_resetjp_5211_:
{
lean_object* v___x_5215_; 
if (v_isShared_5213_ == 0)
{
v___x_5215_ = v___x_5212_;
goto v_reusejp_5214_;
}
else
{
lean_object* v_reuseFailAlloc_5219_; 
v_reuseFailAlloc_5219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5219_, 0, v_fst_5209_);
lean_ctor_set(v_reuseFailAlloc_5219_, 1, v_snd_5210_);
v___x_5215_ = v_reuseFailAlloc_5219_;
goto v_reusejp_5214_;
}
v_reusejp_5214_:
{
lean_object* v___x_5216_; lean_object* v___x_5217_; 
v___x_5216_ = lean_unsigned_to_nat(1u);
v___x_5217_ = lean_nat_add(v_a_5195_, v___x_5216_);
lean_dec(v_a_5195_);
v_a_5195_ = v___x_5217_;
v_b_5196_ = v___x_5215_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg___boxed(lean_object* v_upperBound_5223_, lean_object* v___x_5224_, lean_object* v_fixedParamPerms_5225_, lean_object* v___x_5226_, lean_object* v___x_5227_, lean_object* v_a_5228_, lean_object* v_b_5229_){
_start:
{
lean_object* v_res_5230_; 
v_res_5230_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg(v_upperBound_5223_, v___x_5224_, v_fixedParamPerms_5225_, v___x_5226_, v___x_5227_, v_a_5228_, v_b_5229_);
lean_dec(v___x_5227_);
lean_dec(v___x_5226_);
lean_dec_ref(v_fixedParamPerms_5225_);
lean_dec_ref(v___x_5224_);
lean_dec(v_upperBound_5223_);
return v_res_5230_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg(lean_object* v_upperBound_5231_, lean_object* v___x_5232_, lean_object* v___x_5233_, lean_object* v___x_5234_, lean_object* v_fixedParamPerms_5235_, lean_object* v_a_5236_, lean_object* v_b_5237_){
_start:
{
uint8_t v___x_5238_; 
v___x_5238_ = lean_nat_dec_lt(v_a_5236_, v_upperBound_5231_);
if (v___x_5238_ == 0)
{
return v_b_5237_;
}
else
{
lean_object* v_fst_5239_; lean_object* v_snd_5240_; lean_object* v___x_5242_; uint8_t v_isShared_5243_; uint8_t v_isSharedCheck_5263_; 
v_fst_5239_ = lean_ctor_get(v_b_5237_, 0);
v_snd_5240_ = lean_ctor_get(v_b_5237_, 1);
v_isSharedCheck_5263_ = !lean_is_exclusive(v_b_5237_);
if (v_isSharedCheck_5263_ == 0)
{
v___x_5242_ = v_b_5237_;
v_isShared_5243_ = v_isSharedCheck_5263_;
goto v_resetjp_5241_;
}
else
{
lean_inc(v_snd_5240_);
lean_inc(v_fst_5239_);
lean_dec(v_b_5237_);
v___x_5242_ = lean_box(0);
v_isShared_5243_ = v_isSharedCheck_5263_;
goto v_resetjp_5241_;
}
v_resetjp_5241_:
{
lean_object* v___x_5244_; lean_object* v___x_5245_; lean_object* v___x_5246_; lean_object* v___x_5248_; 
v___x_5244_ = lean_array_fget_borrowed(v___x_5232_, v_a_5236_);
v___x_5245_ = lean_array_get_size(v___x_5244_);
v___x_5246_ = lean_unsigned_to_nat(0u);
if (v_isShared_5243_ == 0)
{
v___x_5248_ = v___x_5242_;
goto v_reusejp_5247_;
}
else
{
lean_object* v_reuseFailAlloc_5262_; 
v_reuseFailAlloc_5262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5262_, 0, v_fst_5239_);
lean_ctor_set(v_reuseFailAlloc_5262_, 1, v_snd_5240_);
v___x_5248_ = v_reuseFailAlloc_5262_;
goto v_reusejp_5247_;
}
v_reusejp_5247_:
{
lean_object* v___x_5249_; lean_object* v_fst_5250_; lean_object* v_snd_5251_; lean_object* v___x_5253_; uint8_t v_isShared_5254_; uint8_t v_isSharedCheck_5261_; 
v___x_5249_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg(v___x_5245_, v___x_5244_, v_fixedParamPerms_5235_, v_a_5236_, v___x_5233_, v___x_5234_, v___x_5246_, v___x_5248_);
v_fst_5250_ = lean_ctor_get(v___x_5249_, 0);
v_snd_5251_ = lean_ctor_get(v___x_5249_, 1);
v_isSharedCheck_5261_ = !lean_is_exclusive(v___x_5249_);
if (v_isSharedCheck_5261_ == 0)
{
v___x_5253_ = v___x_5249_;
v_isShared_5254_ = v_isSharedCheck_5261_;
goto v_resetjp_5252_;
}
else
{
lean_inc(v_snd_5251_);
lean_inc(v_fst_5250_);
lean_dec(v___x_5249_);
v___x_5253_ = lean_box(0);
v_isShared_5254_ = v_isSharedCheck_5261_;
goto v_resetjp_5252_;
}
v_resetjp_5252_:
{
lean_object* v___x_5256_; 
if (v_isShared_5254_ == 0)
{
v___x_5256_ = v___x_5253_;
goto v_reusejp_5255_;
}
else
{
lean_object* v_reuseFailAlloc_5260_; 
v_reuseFailAlloc_5260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5260_, 0, v_fst_5250_);
lean_ctor_set(v_reuseFailAlloc_5260_, 1, v_snd_5251_);
v___x_5256_ = v_reuseFailAlloc_5260_;
goto v_reusejp_5255_;
}
v_reusejp_5255_:
{
lean_object* v___x_5257_; lean_object* v___x_5258_; lean_object* v___x_5259_; 
v___x_5257_ = lean_unsigned_to_nat(1u);
v___x_5258_ = lean_nat_add(v_a_5236_, v___x_5257_);
v___x_5259_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg(v_upperBound_5231_, v___x_5232_, v_fixedParamPerms_5235_, v___x_5233_, v___x_5234_, v___x_5258_, v___x_5256_);
return v___x_5259_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg___boxed(lean_object* v_upperBound_5264_, lean_object* v___x_5265_, lean_object* v___x_5266_, lean_object* v___x_5267_, lean_object* v_fixedParamPerms_5268_, lean_object* v_a_5269_, lean_object* v_b_5270_){
_start:
{
lean_object* v_res_5271_; 
v_res_5271_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg(v_upperBound_5264_, v___x_5265_, v___x_5266_, v___x_5267_, v_fixedParamPerms_5268_, v_a_5269_, v_b_5270_);
lean_dec(v_a_5269_);
lean_dec_ref(v_fixedParamPerms_5268_);
lean_dec(v___x_5267_);
lean_dec(v___x_5266_);
lean_dec_ref(v___x_5265_);
lean_dec(v_upperBound_5264_);
return v_res_5271_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg(lean_object* v___x_5272_, lean_object* v___x_5273_, lean_object* v___x_5274_, lean_object* v_fixedParamPerms_5275_, lean_object* v_a_5276_){
_start:
{
lean_object* v_snd_5277_; uint8_t v___x_5278_; 
v_snd_5277_ = lean_ctor_get(v_a_5276_, 1);
v___x_5278_ = lean_unbox(v_snd_5277_);
if (v___x_5278_ == 0)
{
lean_object* v_fst_5279_; lean_object* v___x_5281_; uint8_t v_isShared_5282_; uint8_t v_isSharedCheck_5286_; 
lean_inc(v_snd_5277_);
v_fst_5279_ = lean_ctor_get(v_a_5276_, 0);
v_isSharedCheck_5286_ = !lean_is_exclusive(v_a_5276_);
if (v_isSharedCheck_5286_ == 0)
{
lean_object* v_unused_5287_; 
v_unused_5287_ = lean_ctor_get(v_a_5276_, 1);
lean_dec(v_unused_5287_);
v___x_5281_ = v_a_5276_;
v_isShared_5282_ = v_isSharedCheck_5286_;
goto v_resetjp_5280_;
}
else
{
lean_inc(v_fst_5279_);
lean_dec(v_a_5276_);
v___x_5281_ = lean_box(0);
v_isShared_5282_ = v_isSharedCheck_5286_;
goto v_resetjp_5280_;
}
v_resetjp_5280_:
{
lean_object* v___x_5284_; 
if (v_isShared_5282_ == 0)
{
v___x_5284_ = v___x_5281_;
goto v_reusejp_5283_;
}
else
{
lean_object* v_reuseFailAlloc_5285_; 
v_reuseFailAlloc_5285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5285_, 0, v_fst_5279_);
lean_ctor_set(v_reuseFailAlloc_5285_, 1, v_snd_5277_);
v___x_5284_ = v_reuseFailAlloc_5285_;
goto v_reusejp_5283_;
}
v_reusejp_5283_:
{
return v___x_5284_;
}
}
}
else
{
lean_object* v_fst_5288_; lean_object* v___x_5290_; uint8_t v_isShared_5291_; uint8_t v_isSharedCheck_5309_; 
v_fst_5288_ = lean_ctor_get(v_a_5276_, 0);
v_isSharedCheck_5309_ = !lean_is_exclusive(v_a_5276_);
if (v_isSharedCheck_5309_ == 0)
{
lean_object* v_unused_5310_; 
v_unused_5310_ = lean_ctor_get(v_a_5276_, 1);
lean_dec(v_unused_5310_);
v___x_5290_ = v_a_5276_;
v_isShared_5291_ = v_isSharedCheck_5309_;
goto v_resetjp_5289_;
}
else
{
lean_inc(v_fst_5288_);
lean_dec(v_a_5276_);
v___x_5290_ = lean_box(0);
v_isShared_5291_ = v_isSharedCheck_5309_;
goto v_resetjp_5289_;
}
v_resetjp_5289_:
{
uint8_t v_changed_5292_; lean_object* v___x_5293_; lean_object* v___x_5294_; lean_object* v___x_5296_; 
v_changed_5292_ = 0;
v___x_5293_ = lean_unsigned_to_nat(0u);
v___x_5294_ = lean_box(v_changed_5292_);
if (v_isShared_5291_ == 0)
{
lean_ctor_set(v___x_5290_, 1, v___x_5294_);
v___x_5296_ = v___x_5290_;
goto v_reusejp_5295_;
}
else
{
lean_object* v_reuseFailAlloc_5308_; 
v_reuseFailAlloc_5308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5308_, 0, v_fst_5288_);
lean_ctor_set(v_reuseFailAlloc_5308_, 1, v___x_5294_);
v___x_5296_ = v_reuseFailAlloc_5308_;
goto v_reusejp_5295_;
}
v_reusejp_5295_:
{
lean_object* v___x_5297_; lean_object* v_fst_5298_; lean_object* v_snd_5299_; lean_object* v___x_5301_; uint8_t v_isShared_5302_; uint8_t v_isSharedCheck_5307_; 
v___x_5297_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg(v___x_5272_, v___x_5273_, v___x_5274_, v___x_5272_, v_fixedParamPerms_5275_, v___x_5293_, v___x_5296_);
v_fst_5298_ = lean_ctor_get(v___x_5297_, 0);
v_snd_5299_ = lean_ctor_get(v___x_5297_, 1);
v_isSharedCheck_5307_ = !lean_is_exclusive(v___x_5297_);
if (v_isSharedCheck_5307_ == 0)
{
v___x_5301_ = v___x_5297_;
v_isShared_5302_ = v_isSharedCheck_5307_;
goto v_resetjp_5300_;
}
else
{
lean_inc(v_snd_5299_);
lean_inc(v_fst_5298_);
lean_dec(v___x_5297_);
v___x_5301_ = lean_box(0);
v_isShared_5302_ = v_isSharedCheck_5307_;
goto v_resetjp_5300_;
}
v_resetjp_5300_:
{
lean_object* v___x_5304_; 
if (v_isShared_5302_ == 0)
{
v___x_5304_ = v___x_5301_;
goto v_reusejp_5303_;
}
else
{
lean_object* v_reuseFailAlloc_5306_; 
v_reuseFailAlloc_5306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5306_, 0, v_fst_5298_);
lean_ctor_set(v_reuseFailAlloc_5306_, 1, v_snd_5299_);
v___x_5304_ = v_reuseFailAlloc_5306_;
goto v_reusejp_5303_;
}
v_reusejp_5303_:
{
v_a_5276_ = v___x_5304_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg___boxed(lean_object* v___x_5311_, lean_object* v___x_5312_, lean_object* v___x_5313_, lean_object* v_fixedParamPerms_5314_, lean_object* v_a_5315_){
_start:
{
lean_object* v_res_5316_; 
v_res_5316_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg(v___x_5311_, v___x_5312_, v___x_5313_, v_fixedParamPerms_5314_, v_a_5315_);
lean_dec_ref(v_fixedParamPerms_5314_);
lean_dec(v___x_5313_);
lean_dec_ref(v___x_5312_);
lean_dec(v___x_5311_);
return v_res_5316_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg(lean_object* v_upperBound_5317_, lean_object* v_a_5318_, lean_object* v_b_5319_){
_start:
{
lean_object* v_a_5321_; uint8_t v___x_5325_; 
v___x_5325_ = lean_nat_dec_lt(v_a_5318_, v_upperBound_5317_);
if (v___x_5325_ == 0)
{
lean_dec(v_a_5318_);
return v_b_5319_;
}
else
{
lean_object* v_snd_5326_; lean_object* v_snd_5327_; lean_object* v_snd_5328_; lean_object* v_snd_5329_; lean_object* v_fst_5330_; lean_object* v___x_5332_; uint8_t v_isShared_5333_; uint8_t v_isSharedCheck_5442_; 
v_snd_5326_ = lean_ctor_get(v_b_5319_, 1);
lean_inc(v_snd_5326_);
v_snd_5327_ = lean_ctor_get(v_snd_5326_, 1);
lean_inc(v_snd_5327_);
v_snd_5328_ = lean_ctor_get(v_snd_5327_, 1);
lean_inc(v_snd_5328_);
v_snd_5329_ = lean_ctor_get(v_snd_5328_, 1);
lean_inc(v_snd_5329_);
v_fst_5330_ = lean_ctor_get(v_b_5319_, 0);
v_isSharedCheck_5442_ = !lean_is_exclusive(v_b_5319_);
if (v_isSharedCheck_5442_ == 0)
{
lean_object* v_unused_5443_; 
v_unused_5443_ = lean_ctor_get(v_b_5319_, 1);
lean_dec(v_unused_5443_);
v___x_5332_ = v_b_5319_;
v_isShared_5333_ = v_isSharedCheck_5442_;
goto v_resetjp_5331_;
}
else
{
lean_inc(v_fst_5330_);
lean_dec(v_b_5319_);
v___x_5332_ = lean_box(0);
v_isShared_5333_ = v_isSharedCheck_5442_;
goto v_resetjp_5331_;
}
v_resetjp_5331_:
{
lean_object* v_fst_5334_; lean_object* v___x_5336_; uint8_t v_isShared_5337_; uint8_t v_isSharedCheck_5440_; 
v_fst_5334_ = lean_ctor_get(v_snd_5326_, 0);
v_isSharedCheck_5440_ = !lean_is_exclusive(v_snd_5326_);
if (v_isSharedCheck_5440_ == 0)
{
lean_object* v_unused_5441_; 
v_unused_5441_ = lean_ctor_get(v_snd_5326_, 1);
lean_dec(v_unused_5441_);
v___x_5336_ = v_snd_5326_;
v_isShared_5337_ = v_isSharedCheck_5440_;
goto v_resetjp_5335_;
}
else
{
lean_inc(v_fst_5334_);
lean_dec(v_snd_5326_);
v___x_5336_ = lean_box(0);
v_isShared_5337_ = v_isSharedCheck_5440_;
goto v_resetjp_5335_;
}
v_resetjp_5335_:
{
lean_object* v_fst_5338_; lean_object* v___x_5340_; uint8_t v_isShared_5341_; uint8_t v_isSharedCheck_5438_; 
v_fst_5338_ = lean_ctor_get(v_snd_5327_, 0);
v_isSharedCheck_5438_ = !lean_is_exclusive(v_snd_5327_);
if (v_isSharedCheck_5438_ == 0)
{
lean_object* v_unused_5439_; 
v_unused_5439_ = lean_ctor_get(v_snd_5327_, 1);
lean_dec(v_unused_5439_);
v___x_5340_ = v_snd_5327_;
v_isShared_5341_ = v_isSharedCheck_5438_;
goto v_resetjp_5339_;
}
else
{
lean_inc(v_fst_5338_);
lean_dec(v_snd_5327_);
v___x_5340_ = lean_box(0);
v_isShared_5341_ = v_isSharedCheck_5438_;
goto v_resetjp_5339_;
}
v_resetjp_5339_:
{
lean_object* v_fst_5342_; lean_object* v___x_5344_; uint8_t v_isShared_5345_; uint8_t v_isSharedCheck_5436_; 
v_fst_5342_ = lean_ctor_get(v_snd_5328_, 0);
v_isSharedCheck_5436_ = !lean_is_exclusive(v_snd_5328_);
if (v_isSharedCheck_5436_ == 0)
{
lean_object* v_unused_5437_; 
v_unused_5437_ = lean_ctor_get(v_snd_5328_, 1);
lean_dec(v_unused_5437_);
v___x_5344_ = v_snd_5328_;
v_isShared_5345_ = v_isSharedCheck_5436_;
goto v_resetjp_5343_;
}
else
{
lean_inc(v_fst_5342_);
lean_dec(v_snd_5328_);
v___x_5344_ = lean_box(0);
v_isShared_5345_ = v_isSharedCheck_5436_;
goto v_resetjp_5343_;
}
v_resetjp_5343_:
{
lean_object* v_array_5346_; lean_object* v_start_5347_; lean_object* v_stop_5348_; uint8_t v___x_5349_; 
v_array_5346_ = lean_ctor_get(v_snd_5329_, 0);
v_start_5347_ = lean_ctor_get(v_snd_5329_, 1);
v_stop_5348_ = lean_ctor_get(v_snd_5329_, 2);
v___x_5349_ = lean_nat_dec_lt(v_start_5347_, v_stop_5348_);
if (v___x_5349_ == 0)
{
lean_object* v___x_5351_; 
lean_dec(v_a_5318_);
if (v_isShared_5345_ == 0)
{
v___x_5351_ = v___x_5344_;
goto v_reusejp_5350_;
}
else
{
lean_object* v_reuseFailAlloc_5361_; 
v_reuseFailAlloc_5361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5361_, 0, v_fst_5342_);
lean_ctor_set(v_reuseFailAlloc_5361_, 1, v_snd_5329_);
v___x_5351_ = v_reuseFailAlloc_5361_;
goto v_reusejp_5350_;
}
v_reusejp_5350_:
{
lean_object* v___x_5353_; 
if (v_isShared_5341_ == 0)
{
lean_ctor_set(v___x_5340_, 1, v___x_5351_);
v___x_5353_ = v___x_5340_;
goto v_reusejp_5352_;
}
else
{
lean_object* v_reuseFailAlloc_5360_; 
v_reuseFailAlloc_5360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5360_, 0, v_fst_5338_);
lean_ctor_set(v_reuseFailAlloc_5360_, 1, v___x_5351_);
v___x_5353_ = v_reuseFailAlloc_5360_;
goto v_reusejp_5352_;
}
v_reusejp_5352_:
{
lean_object* v___x_5355_; 
if (v_isShared_5337_ == 0)
{
lean_ctor_set(v___x_5336_, 1, v___x_5353_);
v___x_5355_ = v___x_5336_;
goto v_reusejp_5354_;
}
else
{
lean_object* v_reuseFailAlloc_5359_; 
v_reuseFailAlloc_5359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5359_, 0, v_fst_5334_);
lean_ctor_set(v_reuseFailAlloc_5359_, 1, v___x_5353_);
v___x_5355_ = v_reuseFailAlloc_5359_;
goto v_reusejp_5354_;
}
v_reusejp_5354_:
{
lean_object* v___x_5357_; 
if (v_isShared_5333_ == 0)
{
lean_ctor_set(v___x_5332_, 1, v___x_5355_);
v___x_5357_ = v___x_5332_;
goto v_reusejp_5356_;
}
else
{
lean_object* v_reuseFailAlloc_5358_; 
v_reuseFailAlloc_5358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5358_, 0, v_fst_5330_);
lean_ctor_set(v_reuseFailAlloc_5358_, 1, v___x_5355_);
v___x_5357_ = v_reuseFailAlloc_5358_;
goto v_reusejp_5356_;
}
v_reusejp_5356_:
{
return v___x_5357_;
}
}
}
}
}
else
{
lean_object* v___x_5363_; uint8_t v_isShared_5364_; uint8_t v_isSharedCheck_5432_; 
lean_inc(v_stop_5348_);
lean_inc(v_start_5347_);
lean_inc_ref(v_array_5346_);
v_isSharedCheck_5432_ = !lean_is_exclusive(v_snd_5329_);
if (v_isSharedCheck_5432_ == 0)
{
lean_object* v_unused_5433_; lean_object* v_unused_5434_; lean_object* v_unused_5435_; 
v_unused_5433_ = lean_ctor_get(v_snd_5329_, 2);
lean_dec(v_unused_5433_);
v_unused_5434_ = lean_ctor_get(v_snd_5329_, 1);
lean_dec(v_unused_5434_);
v_unused_5435_ = lean_ctor_get(v_snd_5329_, 0);
lean_dec(v_unused_5435_);
v___x_5363_ = v_snd_5329_;
v_isShared_5364_ = v_isSharedCheck_5432_;
goto v_resetjp_5362_;
}
else
{
lean_dec(v_snd_5329_);
v___x_5363_ = lean_box(0);
v_isShared_5364_ = v_isSharedCheck_5432_;
goto v_resetjp_5362_;
}
v_resetjp_5362_:
{
lean_object* v_array_5365_; lean_object* v_start_5366_; lean_object* v_stop_5367_; lean_object* v___x_5368_; lean_object* v___x_5369_; lean_object* v___x_5370_; lean_object* v___x_5372_; 
v_array_5365_ = lean_ctor_get(v_fst_5342_, 0);
v_start_5366_ = lean_ctor_get(v_fst_5342_, 1);
v_stop_5367_ = lean_ctor_get(v_fst_5342_, 2);
v___x_5368_ = lean_array_fget(v_array_5346_, v_start_5347_);
v___x_5369_ = lean_unsigned_to_nat(1u);
v___x_5370_ = lean_nat_add(v_start_5347_, v___x_5369_);
lean_dec(v_start_5347_);
if (v_isShared_5364_ == 0)
{
lean_ctor_set(v___x_5363_, 1, v___x_5370_);
v___x_5372_ = v___x_5363_;
goto v_reusejp_5371_;
}
else
{
lean_object* v_reuseFailAlloc_5431_; 
v_reuseFailAlloc_5431_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5431_, 0, v_array_5346_);
lean_ctor_set(v_reuseFailAlloc_5431_, 1, v___x_5370_);
lean_ctor_set(v_reuseFailAlloc_5431_, 2, v_stop_5348_);
v___x_5372_ = v_reuseFailAlloc_5431_;
goto v_reusejp_5371_;
}
v_reusejp_5371_:
{
uint8_t v___x_5373_; 
v___x_5373_ = lean_nat_dec_lt(v_start_5366_, v_stop_5367_);
if (v___x_5373_ == 0)
{
lean_object* v___x_5375_; 
lean_dec(v___x_5368_);
lean_dec(v_a_5318_);
if (v_isShared_5345_ == 0)
{
lean_ctor_set(v___x_5344_, 1, v___x_5372_);
v___x_5375_ = v___x_5344_;
goto v_reusejp_5374_;
}
else
{
lean_object* v_reuseFailAlloc_5385_; 
v_reuseFailAlloc_5385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5385_, 0, v_fst_5342_);
lean_ctor_set(v_reuseFailAlloc_5385_, 1, v___x_5372_);
v___x_5375_ = v_reuseFailAlloc_5385_;
goto v_reusejp_5374_;
}
v_reusejp_5374_:
{
lean_object* v___x_5377_; 
if (v_isShared_5341_ == 0)
{
lean_ctor_set(v___x_5340_, 1, v___x_5375_);
v___x_5377_ = v___x_5340_;
goto v_reusejp_5376_;
}
else
{
lean_object* v_reuseFailAlloc_5384_; 
v_reuseFailAlloc_5384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5384_, 0, v_fst_5338_);
lean_ctor_set(v_reuseFailAlloc_5384_, 1, v___x_5375_);
v___x_5377_ = v_reuseFailAlloc_5384_;
goto v_reusejp_5376_;
}
v_reusejp_5376_:
{
lean_object* v___x_5379_; 
if (v_isShared_5337_ == 0)
{
lean_ctor_set(v___x_5336_, 1, v___x_5377_);
v___x_5379_ = v___x_5336_;
goto v_reusejp_5378_;
}
else
{
lean_object* v_reuseFailAlloc_5383_; 
v_reuseFailAlloc_5383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5383_, 0, v_fst_5334_);
lean_ctor_set(v_reuseFailAlloc_5383_, 1, v___x_5377_);
v___x_5379_ = v_reuseFailAlloc_5383_;
goto v_reusejp_5378_;
}
v_reusejp_5378_:
{
lean_object* v___x_5381_; 
if (v_isShared_5333_ == 0)
{
lean_ctor_set(v___x_5332_, 1, v___x_5379_);
v___x_5381_ = v___x_5332_;
goto v_reusejp_5380_;
}
else
{
lean_object* v_reuseFailAlloc_5382_; 
v_reuseFailAlloc_5382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5382_, 0, v_fst_5330_);
lean_ctor_set(v_reuseFailAlloc_5382_, 1, v___x_5379_);
v___x_5381_ = v_reuseFailAlloc_5382_;
goto v_reusejp_5380_;
}
v_reusejp_5380_:
{
return v___x_5381_;
}
}
}
}
}
else
{
lean_object* v___x_5387_; uint8_t v_isShared_5388_; uint8_t v_isSharedCheck_5427_; 
lean_inc(v_stop_5367_);
lean_inc(v_start_5366_);
lean_inc_ref(v_array_5365_);
v_isSharedCheck_5427_ = !lean_is_exclusive(v_fst_5342_);
if (v_isSharedCheck_5427_ == 0)
{
lean_object* v_unused_5428_; lean_object* v_unused_5429_; lean_object* v_unused_5430_; 
v_unused_5428_ = lean_ctor_get(v_fst_5342_, 2);
lean_dec(v_unused_5428_);
v_unused_5429_ = lean_ctor_get(v_fst_5342_, 1);
lean_dec(v_unused_5429_);
v_unused_5430_ = lean_ctor_get(v_fst_5342_, 0);
lean_dec(v_unused_5430_);
v___x_5387_ = v_fst_5342_;
v_isShared_5388_ = v_isSharedCheck_5427_;
goto v_resetjp_5386_;
}
else
{
lean_dec(v_fst_5342_);
v___x_5387_ = lean_box(0);
v_isShared_5388_ = v_isSharedCheck_5427_;
goto v_resetjp_5386_;
}
v_resetjp_5386_:
{
lean_object* v___x_5389_; lean_object* v___x_5390_; lean_object* v___x_5392_; 
v___x_5389_ = lean_array_fget(v_array_5365_, v_start_5366_);
v___x_5390_ = lean_nat_add(v_start_5366_, v___x_5369_);
lean_dec(v_start_5366_);
if (v_isShared_5388_ == 0)
{
lean_ctor_set(v___x_5387_, 1, v___x_5390_);
v___x_5392_ = v___x_5387_;
goto v_reusejp_5391_;
}
else
{
lean_object* v_reuseFailAlloc_5426_; 
v_reuseFailAlloc_5426_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5426_, 0, v_array_5365_);
lean_ctor_set(v_reuseFailAlloc_5426_, 1, v___x_5390_);
lean_ctor_set(v_reuseFailAlloc_5426_, 2, v_stop_5367_);
v___x_5392_ = v_reuseFailAlloc_5426_;
goto v_reusejp_5391_;
}
v_reusejp_5391_:
{
uint8_t v___x_5393_; 
v___x_5393_ = lean_unbox(v___x_5389_);
lean_dec(v___x_5389_);
if (v___x_5393_ == 0)
{
lean_object* v___x_5394_; lean_object* v___x_5395_; lean_object* v___x_5396_; lean_object* v___x_5397_; lean_object* v___x_5399_; 
v___x_5394_ = lean_array_get_size(v_fst_5338_);
v___x_5395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5395_, 0, v___x_5394_);
v___x_5396_ = lean_array_push(v_fst_5330_, v___x_5395_);
v___x_5397_ = lean_array_push(v_fst_5338_, v___x_5368_);
if (v_isShared_5345_ == 0)
{
lean_ctor_set(v___x_5344_, 1, v___x_5372_);
lean_ctor_set(v___x_5344_, 0, v___x_5392_);
v___x_5399_ = v___x_5344_;
goto v_reusejp_5398_;
}
else
{
lean_object* v_reuseFailAlloc_5409_; 
v_reuseFailAlloc_5409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5409_, 0, v___x_5392_);
lean_ctor_set(v_reuseFailAlloc_5409_, 1, v___x_5372_);
v___x_5399_ = v_reuseFailAlloc_5409_;
goto v_reusejp_5398_;
}
v_reusejp_5398_:
{
lean_object* v___x_5401_; 
if (v_isShared_5341_ == 0)
{
lean_ctor_set(v___x_5340_, 1, v___x_5399_);
lean_ctor_set(v___x_5340_, 0, v___x_5397_);
v___x_5401_ = v___x_5340_;
goto v_reusejp_5400_;
}
else
{
lean_object* v_reuseFailAlloc_5408_; 
v_reuseFailAlloc_5408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5408_, 0, v___x_5397_);
lean_ctor_set(v_reuseFailAlloc_5408_, 1, v___x_5399_);
v___x_5401_ = v_reuseFailAlloc_5408_;
goto v_reusejp_5400_;
}
v_reusejp_5400_:
{
lean_object* v___x_5403_; 
if (v_isShared_5337_ == 0)
{
lean_ctor_set(v___x_5336_, 1, v___x_5401_);
v___x_5403_ = v___x_5336_;
goto v_reusejp_5402_;
}
else
{
lean_object* v_reuseFailAlloc_5407_; 
v_reuseFailAlloc_5407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5407_, 0, v_fst_5334_);
lean_ctor_set(v_reuseFailAlloc_5407_, 1, v___x_5401_);
v___x_5403_ = v_reuseFailAlloc_5407_;
goto v_reusejp_5402_;
}
v_reusejp_5402_:
{
lean_object* v___x_5405_; 
if (v_isShared_5333_ == 0)
{
lean_ctor_set(v___x_5332_, 1, v___x_5403_);
lean_ctor_set(v___x_5332_, 0, v___x_5396_);
v___x_5405_ = v___x_5332_;
goto v_reusejp_5404_;
}
else
{
lean_object* v_reuseFailAlloc_5406_; 
v_reuseFailAlloc_5406_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5406_, 0, v___x_5396_);
lean_ctor_set(v_reuseFailAlloc_5406_, 1, v___x_5403_);
v___x_5405_ = v_reuseFailAlloc_5406_;
goto v_reusejp_5404_;
}
v_reusejp_5404_:
{
v_a_5321_ = v___x_5405_;
goto v___jp_5320_;
}
}
}
}
}
else
{
lean_object* v___x_5410_; lean_object* v___x_5411_; lean_object* v___x_5412_; lean_object* v___x_5413_; lean_object* v___x_5415_; 
v___x_5410_ = lean_box(0);
v___x_5411_ = lean_array_push(v_fst_5330_, v___x_5410_);
v___x_5412_ = l_Lean_Expr_fvarId_x21(v___x_5368_);
lean_dec(v___x_5368_);
v___x_5413_ = lean_array_push(v_fst_5334_, v___x_5412_);
if (v_isShared_5345_ == 0)
{
lean_ctor_set(v___x_5344_, 1, v___x_5372_);
lean_ctor_set(v___x_5344_, 0, v___x_5392_);
v___x_5415_ = v___x_5344_;
goto v_reusejp_5414_;
}
else
{
lean_object* v_reuseFailAlloc_5425_; 
v_reuseFailAlloc_5425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5425_, 0, v___x_5392_);
lean_ctor_set(v_reuseFailAlloc_5425_, 1, v___x_5372_);
v___x_5415_ = v_reuseFailAlloc_5425_;
goto v_reusejp_5414_;
}
v_reusejp_5414_:
{
lean_object* v___x_5417_; 
if (v_isShared_5341_ == 0)
{
lean_ctor_set(v___x_5340_, 1, v___x_5415_);
v___x_5417_ = v___x_5340_;
goto v_reusejp_5416_;
}
else
{
lean_object* v_reuseFailAlloc_5424_; 
v_reuseFailAlloc_5424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5424_, 0, v_fst_5338_);
lean_ctor_set(v_reuseFailAlloc_5424_, 1, v___x_5415_);
v___x_5417_ = v_reuseFailAlloc_5424_;
goto v_reusejp_5416_;
}
v_reusejp_5416_:
{
lean_object* v___x_5419_; 
if (v_isShared_5337_ == 0)
{
lean_ctor_set(v___x_5336_, 1, v___x_5417_);
lean_ctor_set(v___x_5336_, 0, v___x_5413_);
v___x_5419_ = v___x_5336_;
goto v_reusejp_5418_;
}
else
{
lean_object* v_reuseFailAlloc_5423_; 
v_reuseFailAlloc_5423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5423_, 0, v___x_5413_);
lean_ctor_set(v_reuseFailAlloc_5423_, 1, v___x_5417_);
v___x_5419_ = v_reuseFailAlloc_5423_;
goto v_reusejp_5418_;
}
v_reusejp_5418_:
{
lean_object* v___x_5421_; 
if (v_isShared_5333_ == 0)
{
lean_ctor_set(v___x_5332_, 1, v___x_5419_);
lean_ctor_set(v___x_5332_, 0, v___x_5411_);
v___x_5421_ = v___x_5332_;
goto v_reusejp_5420_;
}
else
{
lean_object* v_reuseFailAlloc_5422_; 
v_reuseFailAlloc_5422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5422_, 0, v___x_5411_);
lean_ctor_set(v_reuseFailAlloc_5422_, 1, v___x_5419_);
v___x_5421_ = v_reuseFailAlloc_5422_;
goto v_reusejp_5420_;
}
v_reusejp_5420_:
{
v_a_5321_ = v___x_5421_;
goto v___jp_5320_;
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
}
}
}
}
}
}
v___jp_5320_:
{
lean_object* v___x_5322_; lean_object* v___x_5323_; 
v___x_5322_ = lean_unsigned_to_nat(1u);
v___x_5323_ = lean_nat_add(v_a_5318_, v___x_5322_);
lean_dec(v_a_5318_);
v_a_5318_ = v___x_5323_;
v_b_5319_ = v_a_5321_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg___boxed(lean_object* v_upperBound_5444_, lean_object* v_a_5445_, lean_object* v_b_5446_){
_start:
{
lean_object* v_res_5447_; 
v_res_5447_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg(v_upperBound_5444_, v_a_5445_, v_b_5446_);
lean_dec(v_upperBound_5444_);
return v_res_5447_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_erase_spec__11(lean_object* v_as_5448_, size_t v_i_5449_, size_t v_stop_5450_){
_start:
{
uint8_t v___x_5451_; 
v___x_5451_ = lean_usize_dec_eq(v_i_5449_, v_stop_5450_);
if (v___x_5451_ == 0)
{
lean_object* v___x_5452_; uint8_t v___x_5453_; 
v___x_5452_ = lean_array_uget_borrowed(v_as_5448_, v_i_5449_);
v___x_5453_ = l_Lean_Expr_isFVar(v___x_5452_);
if (v___x_5453_ == 0)
{
uint8_t v___x_5454_; 
v___x_5454_ = 1;
return v___x_5454_;
}
else
{
size_t v___x_5455_; size_t v___x_5456_; 
v___x_5455_ = ((size_t)1ULL);
v___x_5456_ = lean_usize_add(v_i_5449_, v___x_5455_);
v_i_5449_ = v___x_5456_;
goto _start;
}
}
else
{
uint8_t v___x_5458_; 
v___x_5458_ = 0;
return v___x_5458_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_erase_spec__11___boxed(lean_object* v_as_5459_, lean_object* v_i_5460_, lean_object* v_stop_5461_){
_start:
{
size_t v_i_boxed_5462_; size_t v_stop_boxed_5463_; uint8_t v_res_5464_; lean_object* v_r_5465_; 
v_i_boxed_5462_ = lean_unbox_usize(v_i_5460_);
lean_dec(v_i_5460_);
v_stop_boxed_5463_ = lean_unbox_usize(v_stop_5461_);
lean_dec(v_stop_5461_);
v_res_5464_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_erase_spec__11(v_as_5459_, v_i_boxed_5462_, v_stop_boxed_5463_);
lean_dec_ref(v_as_5459_);
v_r_5465_ = lean_box(v_res_5464_);
return v_r_5465_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__1(lean_object* v___x_5466_, size_t v_sz_5467_, size_t v_i_5468_, lean_object* v_bs_5469_){
_start:
{
uint8_t v___x_5470_; 
v___x_5470_ = lean_usize_dec_lt(v_i_5468_, v_sz_5467_);
if (v___x_5470_ == 0)
{
return v_bs_5469_;
}
else
{
lean_object* v_v_5471_; lean_object* v___x_5472_; lean_object* v_bs_x27_5473_; lean_object* v___y_5475_; 
v_v_5471_ = lean_array_uget(v_bs_5469_, v_i_5468_);
v___x_5472_ = lean_unsigned_to_nat(0u);
v_bs_x27_5473_ = lean_array_uset(v_bs_5469_, v_i_5468_, v___x_5472_);
if (!lean_is_scalar(v_v_5471_))
{
lean_object* v_val_5480_; lean_object* v___x_5481_; lean_object* v___x_5482_; 
v_val_5480_ = lean_ctor_get(v_v_5471_, 0);
lean_inc(v_val_5480_);
lean_dec_ref_known(v_v_5471_, 1);
v___x_5481_ = lean_box(0);
v___x_5482_ = lean_array_get_borrowed(v___x_5481_, v___x_5466_, v_val_5480_);
lean_dec(v_val_5480_);
lean_inc(v___x_5482_);
v___y_5475_ = v___x_5482_;
goto v___jp_5474_;
}
else
{
v___y_5475_ = v_v_5471_;
goto v___jp_5474_;
}
v___jp_5474_:
{
size_t v___x_5476_; size_t v___x_5477_; lean_object* v___x_5478_; 
v___x_5476_ = ((size_t)1ULL);
v___x_5477_ = lean_usize_add(v_i_5468_, v___x_5476_);
v___x_5478_ = lean_array_uset(v_bs_x27_5473_, v_i_5468_, v___y_5475_);
v_i_5468_ = v___x_5477_;
v_bs_5469_ = v___x_5478_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__1___boxed(lean_object* v___x_5483_, lean_object* v_sz_5484_, lean_object* v_i_5485_, lean_object* v_bs_5486_){
_start:
{
size_t v_sz_boxed_5487_; size_t v_i_boxed_5488_; lean_object* v_res_5489_; 
v_sz_boxed_5487_ = lean_unbox_usize(v_sz_5484_);
lean_dec(v_sz_5484_);
v_i_boxed_5488_ = lean_unbox_usize(v_i_5485_);
lean_dec(v_i_5485_);
v_res_5489_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__1(v___x_5483_, v_sz_boxed_5487_, v_i_boxed_5488_, v_bs_5486_);
lean_dec_ref(v___x_5483_);
return v_res_5489_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__2(lean_object* v___x_5490_, size_t v_sz_5491_, size_t v_i_5492_, lean_object* v_bs_5493_){
_start:
{
uint8_t v___x_5494_; 
v___x_5494_ = lean_usize_dec_lt(v_i_5492_, v_sz_5491_);
if (v___x_5494_ == 0)
{
return v_bs_5493_;
}
else
{
lean_object* v_v_5495_; lean_object* v___x_5496_; lean_object* v_bs_x27_5497_; size_t v_sz_5498_; size_t v___x_5499_; lean_object* v___x_5500_; size_t v___x_5501_; size_t v___x_5502_; lean_object* v___x_5503_; 
v_v_5495_ = lean_array_uget(v_bs_5493_, v_i_5492_);
v___x_5496_ = lean_unsigned_to_nat(0u);
v_bs_x27_5497_ = lean_array_uset(v_bs_5493_, v_i_5492_, v___x_5496_);
v_sz_5498_ = lean_array_size(v_v_5495_);
v___x_5499_ = ((size_t)0ULL);
v___x_5500_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__1(v___x_5490_, v_sz_5498_, v___x_5499_, v_v_5495_);
v___x_5501_ = ((size_t)1ULL);
v___x_5502_ = lean_usize_add(v_i_5492_, v___x_5501_);
v___x_5503_ = lean_array_uset(v_bs_x27_5497_, v_i_5492_, v___x_5500_);
v_i_5492_ = v___x_5502_;
v_bs_5493_ = v___x_5503_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__2___boxed(lean_object* v___x_5505_, lean_object* v_sz_5506_, lean_object* v_i_5507_, lean_object* v_bs_5508_){
_start:
{
size_t v_sz_boxed_5509_; size_t v_i_boxed_5510_; lean_object* v_res_5511_; 
v_sz_boxed_5509_ = lean_unbox_usize(v_sz_5506_);
lean_dec(v_sz_5506_);
v_i_boxed_5510_ = lean_unbox_usize(v_i_5507_);
lean_dec(v_i_5507_);
v_res_5511_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__2(v___x_5505_, v_sz_boxed_5509_, v_i_boxed_5510_, v_bs_5508_);
lean_dec_ref(v___x_5505_);
return v_res_5511_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__2(void){
_start:
{
lean_object* v___x_5514_; lean_object* v___x_5515_; lean_object* v___x_5516_; lean_object* v___x_5517_; lean_object* v___x_5518_; lean_object* v___x_5519_; 
v___x_5514_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__1));
v___x_5515_ = lean_unsigned_to_nat(6u);
v___x_5516_ = lean_unsigned_to_nat(463u);
v___x_5517_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__0));
v___x_5518_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5519_ = l_mkPanicMessageWithDecl(v___x_5518_, v___x_5517_, v___x_5516_, v___x_5515_, v___x_5514_);
return v___x_5519_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4(lean_object* v___x_5520_, lean_object* v___x_5521_, lean_object* v___x_5522_, lean_object* v_as_5523_, size_t v_sz_5524_, size_t v_i_5525_, lean_object* v_b_5526_){
_start:
{
lean_object* v_a_5528_; uint8_t v___x_5532_; 
v___x_5532_ = lean_usize_dec_lt(v_i_5525_, v_sz_5524_);
if (v___x_5532_ == 0)
{
return v_b_5526_;
}
else
{
lean_object* v_a_5533_; lean_object* v___x_5534_; uint8_t v___x_5535_; 
v_a_5533_ = lean_array_uget_borrowed(v_as_5523_, v_i_5525_);
v___x_5534_ = lean_array_get_size(v___x_5520_);
v___x_5535_ = lean_nat_dec_lt(v_a_5533_, v___x_5534_);
if (v___x_5535_ == 0)
{
lean_object* v___x_5536_; lean_object* v___x_5537_; 
lean_dec_ref(v_b_5526_);
v___x_5536_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__2);
v___x_5537_ = l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3(v___x_5536_);
if (lean_ptr_tag(v___x_5537_) == 0)
{
lean_object* v_a_5538_; 
v_a_5538_ = lean_ctor_get(v___x_5537_, 0);
lean_inc(v_a_5538_);
lean_dec_ref_known(v___x_5537_, 1);
return v_a_5538_;
}
else
{
lean_object* v_a_5539_; 
v_a_5539_ = lean_ctor_get(v___x_5537_, 0);
lean_inc(v_a_5539_);
lean_dec_ref_known(v___x_5537_, 1);
v_a_5528_ = v_a_5539_;
goto v___jp_5527_;
}
}
else
{
lean_object* v___x_5540_; lean_object* v___x_5541_; 
v___x_5540_ = lean_box(0);
v___x_5541_ = lean_array_get_borrowed(v___x_5540_, v___x_5520_, v_a_5533_);
if (lean_obj_tag(v___x_5541_) == 1)
{
lean_object* v_val_5542_; uint8_t v_changed_5543_; lean_object* v___x_5544_; lean_object* v___x_5545_; 
v_val_5542_ = lean_ctor_get(v___x_5541_, 0);
v_changed_5543_ = lean_nat_dec_eq(v___x_5521_, v___x_5522_);
v___x_5544_ = lean_box(v_changed_5543_);
v___x_5545_ = lean_array_set(v_b_5526_, v_val_5542_, v___x_5544_);
v_a_5528_ = v___x_5545_;
goto v___jp_5527_;
}
else
{
v_a_5528_ = v_b_5526_;
goto v___jp_5527_;
}
}
}
v___jp_5527_:
{
size_t v___x_5529_; size_t v___x_5530_; 
v___x_5529_ = ((size_t)1ULL);
v___x_5530_ = lean_usize_add(v_i_5525_, v___x_5529_);
v_i_5525_ = v___x_5530_;
v_b_5526_ = v_a_5528_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___boxed(lean_object* v___x_5546_, lean_object* v___x_5547_, lean_object* v___x_5548_, lean_object* v_as_5549_, lean_object* v_sz_5550_, lean_object* v_i_5551_, lean_object* v_b_5552_){
_start:
{
size_t v_sz_boxed_5553_; size_t v_i_boxed_5554_; lean_object* v_res_5555_; 
v_sz_boxed_5553_ = lean_unbox_usize(v_sz_5550_);
lean_dec(v_sz_5550_);
v_i_boxed_5554_ = lean_unbox_usize(v_i_5551_);
lean_dec(v_i_5551_);
v_res_5555_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4(v___x_5546_, v___x_5547_, v___x_5548_, v_as_5549_, v_sz_boxed_5553_, v_i_boxed_5554_, v_b_5552_);
lean_dec_ref(v_as_5549_);
lean_dec(v___x_5548_);
lean_dec(v___x_5547_);
lean_dec_ref(v___x_5546_);
return v_res_5555_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg(lean_object* v_upperBound_5556_, lean_object* v___x_5557_, lean_object* v___x_5558_, lean_object* v_a_5559_, lean_object* v_b_5560_){
_start:
{
uint8_t v___x_5561_; 
v___x_5561_ = lean_nat_dec_lt(v_a_5559_, v_upperBound_5556_);
if (v___x_5561_ == 0)
{
lean_dec(v_a_5559_);
return v_b_5560_;
}
else
{
lean_object* v_snd_5562_; lean_object* v_snd_5563_; lean_object* v_fst_5564_; lean_object* v___x_5566_; uint8_t v_isShared_5567_; uint8_t v_isSharedCheck_5630_; 
v_snd_5562_ = lean_ctor_get(v_b_5560_, 1);
lean_inc(v_snd_5562_);
v_snd_5563_ = lean_ctor_get(v_snd_5562_, 1);
lean_inc(v_snd_5563_);
v_fst_5564_ = lean_ctor_get(v_b_5560_, 0);
v_isSharedCheck_5630_ = !lean_is_exclusive(v_b_5560_);
if (v_isSharedCheck_5630_ == 0)
{
lean_object* v_unused_5631_; 
v_unused_5631_ = lean_ctor_get(v_b_5560_, 1);
lean_dec(v_unused_5631_);
v___x_5566_ = v_b_5560_;
v_isShared_5567_ = v_isSharedCheck_5630_;
goto v_resetjp_5565_;
}
else
{
lean_inc(v_fst_5564_);
lean_dec(v_b_5560_);
v___x_5566_ = lean_box(0);
v_isShared_5567_ = v_isSharedCheck_5630_;
goto v_resetjp_5565_;
}
v_resetjp_5565_:
{
lean_object* v_fst_5568_; lean_object* v___x_5570_; uint8_t v_isShared_5571_; uint8_t v_isSharedCheck_5628_; 
v_fst_5568_ = lean_ctor_get(v_snd_5562_, 0);
v_isSharedCheck_5628_ = !lean_is_exclusive(v_snd_5562_);
if (v_isSharedCheck_5628_ == 0)
{
lean_object* v_unused_5629_; 
v_unused_5629_ = lean_ctor_get(v_snd_5562_, 1);
lean_dec(v_unused_5629_);
v___x_5570_ = v_snd_5562_;
v_isShared_5571_ = v_isSharedCheck_5628_;
goto v_resetjp_5569_;
}
else
{
lean_inc(v_fst_5568_);
lean_dec(v_snd_5562_);
v___x_5570_ = lean_box(0);
v_isShared_5571_ = v_isSharedCheck_5628_;
goto v_resetjp_5569_;
}
v_resetjp_5569_:
{
lean_object* v_array_5572_; lean_object* v_start_5573_; lean_object* v_stop_5574_; uint8_t v___x_5575_; 
v_array_5572_ = lean_ctor_get(v_snd_5563_, 0);
v_start_5573_ = lean_ctor_get(v_snd_5563_, 1);
v_stop_5574_ = lean_ctor_get(v_snd_5563_, 2);
v___x_5575_ = lean_nat_dec_lt(v_start_5573_, v_stop_5574_);
if (v___x_5575_ == 0)
{
lean_object* v___x_5577_; 
lean_dec(v_a_5559_);
if (v_isShared_5571_ == 0)
{
v___x_5577_ = v___x_5570_;
goto v_reusejp_5576_;
}
else
{
lean_object* v_reuseFailAlloc_5581_; 
v_reuseFailAlloc_5581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5581_, 0, v_fst_5568_);
lean_ctor_set(v_reuseFailAlloc_5581_, 1, v_snd_5563_);
v___x_5577_ = v_reuseFailAlloc_5581_;
goto v_reusejp_5576_;
}
v_reusejp_5576_:
{
lean_object* v___x_5579_; 
if (v_isShared_5567_ == 0)
{
lean_ctor_set(v___x_5566_, 1, v___x_5577_);
v___x_5579_ = v___x_5566_;
goto v_reusejp_5578_;
}
else
{
lean_object* v_reuseFailAlloc_5580_; 
v_reuseFailAlloc_5580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5580_, 0, v_fst_5564_);
lean_ctor_set(v_reuseFailAlloc_5580_, 1, v___x_5577_);
v___x_5579_ = v_reuseFailAlloc_5580_;
goto v_reusejp_5578_;
}
v_reusejp_5578_:
{
return v___x_5579_;
}
}
}
else
{
lean_object* v___x_5583_; uint8_t v_isShared_5584_; uint8_t v_isSharedCheck_5624_; 
lean_inc(v_stop_5574_);
lean_inc(v_start_5573_);
lean_inc_ref(v_array_5572_);
v_isSharedCheck_5624_ = !lean_is_exclusive(v_snd_5563_);
if (v_isSharedCheck_5624_ == 0)
{
lean_object* v_unused_5625_; lean_object* v_unused_5626_; lean_object* v_unused_5627_; 
v_unused_5625_ = lean_ctor_get(v_snd_5563_, 2);
lean_dec(v_unused_5625_);
v_unused_5626_ = lean_ctor_get(v_snd_5563_, 1);
lean_dec(v_unused_5626_);
v_unused_5627_ = lean_ctor_get(v_snd_5563_, 0);
lean_dec(v_unused_5627_);
v___x_5583_ = v_snd_5563_;
v_isShared_5584_ = v_isSharedCheck_5624_;
goto v_resetjp_5582_;
}
else
{
lean_dec(v_snd_5563_);
v___x_5583_ = lean_box(0);
v_isShared_5584_ = v_isSharedCheck_5624_;
goto v_resetjp_5582_;
}
v_resetjp_5582_:
{
lean_object* v_array_5585_; lean_object* v_start_5586_; lean_object* v_stop_5587_; lean_object* v___x_5588_; lean_object* v___x_5589_; lean_object* v___x_5590_; lean_object* v___x_5592_; 
v_array_5585_ = lean_ctor_get(v_fst_5568_, 0);
v_start_5586_ = lean_ctor_get(v_fst_5568_, 1);
v_stop_5587_ = lean_ctor_get(v_fst_5568_, 2);
v___x_5588_ = lean_array_fget(v_array_5572_, v_start_5573_);
v___x_5589_ = lean_unsigned_to_nat(1u);
v___x_5590_ = lean_nat_add(v_start_5573_, v___x_5589_);
lean_dec(v_start_5573_);
if (v_isShared_5584_ == 0)
{
lean_ctor_set(v___x_5583_, 1, v___x_5590_);
v___x_5592_ = v___x_5583_;
goto v_reusejp_5591_;
}
else
{
lean_object* v_reuseFailAlloc_5623_; 
v_reuseFailAlloc_5623_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5623_, 0, v_array_5572_);
lean_ctor_set(v_reuseFailAlloc_5623_, 1, v___x_5590_);
lean_ctor_set(v_reuseFailAlloc_5623_, 2, v_stop_5574_);
v___x_5592_ = v_reuseFailAlloc_5623_;
goto v_reusejp_5591_;
}
v_reusejp_5591_:
{
uint8_t v___x_5593_; 
v___x_5593_ = lean_nat_dec_lt(v_start_5586_, v_stop_5587_);
if (v___x_5593_ == 0)
{
lean_object* v___x_5595_; 
lean_dec(v___x_5588_);
lean_dec(v_a_5559_);
if (v_isShared_5571_ == 0)
{
lean_ctor_set(v___x_5570_, 1, v___x_5592_);
v___x_5595_ = v___x_5570_;
goto v_reusejp_5594_;
}
else
{
lean_object* v_reuseFailAlloc_5599_; 
v_reuseFailAlloc_5599_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5599_, 0, v_fst_5568_);
lean_ctor_set(v_reuseFailAlloc_5599_, 1, v___x_5592_);
v___x_5595_ = v_reuseFailAlloc_5599_;
goto v_reusejp_5594_;
}
v_reusejp_5594_:
{
lean_object* v___x_5597_; 
if (v_isShared_5567_ == 0)
{
lean_ctor_set(v___x_5566_, 1, v___x_5595_);
v___x_5597_ = v___x_5566_;
goto v_reusejp_5596_;
}
else
{
lean_object* v_reuseFailAlloc_5598_; 
v_reuseFailAlloc_5598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5598_, 0, v_fst_5564_);
lean_ctor_set(v_reuseFailAlloc_5598_, 1, v___x_5595_);
v___x_5597_ = v_reuseFailAlloc_5598_;
goto v_reusejp_5596_;
}
v_reusejp_5596_:
{
return v___x_5597_;
}
}
}
else
{
lean_object* v___x_5601_; uint8_t v_isShared_5602_; uint8_t v_isSharedCheck_5619_; 
lean_inc(v_stop_5587_);
lean_inc(v_start_5586_);
lean_inc_ref(v_array_5585_);
v_isSharedCheck_5619_ = !lean_is_exclusive(v_fst_5568_);
if (v_isSharedCheck_5619_ == 0)
{
lean_object* v_unused_5620_; lean_object* v_unused_5621_; lean_object* v_unused_5622_; 
v_unused_5620_ = lean_ctor_get(v_fst_5568_, 2);
lean_dec(v_unused_5620_);
v_unused_5621_ = lean_ctor_get(v_fst_5568_, 1);
lean_dec(v_unused_5621_);
v_unused_5622_ = lean_ctor_get(v_fst_5568_, 0);
lean_dec(v_unused_5622_);
v___x_5601_ = v_fst_5568_;
v_isShared_5602_ = v_isSharedCheck_5619_;
goto v_resetjp_5600_;
}
else
{
lean_dec(v_fst_5568_);
v___x_5601_ = lean_box(0);
v_isShared_5602_ = v_isSharedCheck_5619_;
goto v_resetjp_5600_;
}
v_resetjp_5600_:
{
lean_object* v___x_5603_; lean_object* v___x_5604_; lean_object* v___x_5606_; 
v___x_5603_ = lean_array_fget(v_array_5585_, v_start_5586_);
v___x_5604_ = lean_nat_add(v_start_5586_, v___x_5589_);
lean_dec(v_start_5586_);
if (v_isShared_5602_ == 0)
{
lean_ctor_set(v___x_5601_, 1, v___x_5604_);
v___x_5606_ = v___x_5601_;
goto v_reusejp_5605_;
}
else
{
lean_object* v_reuseFailAlloc_5618_; 
v_reuseFailAlloc_5618_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5618_, 0, v_array_5585_);
lean_ctor_set(v_reuseFailAlloc_5618_, 1, v___x_5604_);
lean_ctor_set(v_reuseFailAlloc_5618_, 2, v_stop_5587_);
v___x_5606_ = v_reuseFailAlloc_5618_;
goto v_reusejp_5605_;
}
v_reusejp_5605_:
{
size_t v_sz_5607_; size_t v___x_5608_; lean_object* v___x_5609_; lean_object* v___x_5611_; 
v_sz_5607_ = lean_array_size(v___x_5603_);
v___x_5608_ = ((size_t)0ULL);
v___x_5609_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4(v___x_5588_, v___x_5557_, v___x_5558_, v___x_5603_, v_sz_5607_, v___x_5608_, v_fst_5564_);
lean_dec(v___x_5603_);
lean_dec(v___x_5588_);
if (v_isShared_5571_ == 0)
{
lean_ctor_set(v___x_5570_, 1, v___x_5592_);
lean_ctor_set(v___x_5570_, 0, v___x_5606_);
v___x_5611_ = v___x_5570_;
goto v_reusejp_5610_;
}
else
{
lean_object* v_reuseFailAlloc_5617_; 
v_reuseFailAlloc_5617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5617_, 0, v___x_5606_);
lean_ctor_set(v_reuseFailAlloc_5617_, 1, v___x_5592_);
v___x_5611_ = v_reuseFailAlloc_5617_;
goto v_reusejp_5610_;
}
v_reusejp_5610_:
{
lean_object* v___x_5613_; 
if (v_isShared_5567_ == 0)
{
lean_ctor_set(v___x_5566_, 1, v___x_5611_);
lean_ctor_set(v___x_5566_, 0, v___x_5609_);
v___x_5613_ = v___x_5566_;
goto v_reusejp_5612_;
}
else
{
lean_object* v_reuseFailAlloc_5616_; 
v_reuseFailAlloc_5616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5616_, 0, v___x_5609_);
lean_ctor_set(v_reuseFailAlloc_5616_, 1, v___x_5611_);
v___x_5613_ = v_reuseFailAlloc_5616_;
goto v_reusejp_5612_;
}
v_reusejp_5612_:
{
lean_object* v___x_5614_; 
v___x_5614_ = lean_nat_add(v_a_5559_, v___x_5589_);
lean_dec(v_a_5559_);
v_a_5559_ = v___x_5614_;
v_b_5560_ = v___x_5613_;
goto _start;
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
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg___boxed(lean_object* v_upperBound_5632_, lean_object* v___x_5633_, lean_object* v___x_5634_, lean_object* v_a_5635_, lean_object* v_b_5636_){
_start:
{
lean_object* v_res_5637_; 
v_res_5637_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg(v_upperBound_5632_, v___x_5633_, v___x_5634_, v_a_5635_, v_b_5636_);
lean_dec(v___x_5634_);
lean_dec(v___x_5633_);
lean_dec(v_upperBound_5632_);
return v_res_5637_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerms_erase___closed__1(void){
_start:
{
lean_object* v___x_5639_; lean_object* v___x_5640_; lean_object* v___x_5641_; lean_object* v___x_5642_; lean_object* v___x_5643_; lean_object* v___x_5644_; 
v___x_5639_ = ((lean_object*)(l_Lean_Elab_FixedParamPerms_erase___closed__0));
v___x_5640_ = lean_unsigned_to_nat(2u);
v___x_5641_ = lean_unsigned_to_nat(457u);
v___x_5642_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__0));
v___x_5643_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5644_ = l_mkPanicMessageWithDecl(v___x_5643_, v___x_5642_, v___x_5641_, v___x_5640_, v___x_5639_);
return v___x_5644_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerms_erase___closed__3(void){
_start:
{
lean_object* v___x_5646_; lean_object* v___x_5647_; lean_object* v___x_5648_; lean_object* v___x_5649_; lean_object* v___x_5650_; lean_object* v___x_5651_; 
v___x_5646_ = ((lean_object*)(l_Lean_Elab_FixedParamPerms_erase___closed__2));
v___x_5647_ = lean_unsigned_to_nat(2u);
v___x_5648_ = lean_unsigned_to_nat(458u);
v___x_5649_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__0));
v___x_5650_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5651_ = l_mkPanicMessageWithDecl(v___x_5650_, v___x_5649_, v___x_5648_, v___x_5647_, v___x_5646_);
return v___x_5651_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerms_erase___closed__5(void){
_start:
{
lean_object* v___x_5653_; lean_object* v___x_5654_; lean_object* v___x_5655_; lean_object* v___x_5656_; lean_object* v___x_5657_; lean_object* v___x_5658_; 
v___x_5653_ = ((lean_object*)(l_Lean_Elab_FixedParamPerms_erase___closed__4));
v___x_5654_ = lean_unsigned_to_nat(2u);
v___x_5655_ = lean_unsigned_to_nat(456u);
v___x_5656_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__0));
v___x_5657_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5658_ = l_mkPanicMessageWithDecl(v___x_5657_, v___x_5656_, v___x_5655_, v___x_5654_, v___x_5653_);
return v___x_5658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerms_erase(lean_object* v_fixedParamPerms_5659_, lean_object* v_xs_5660_, lean_object* v_toErase_5661_){
_start:
{
lean_object* v___x_5662_; lean_object* v___x_5663_; uint8_t v___x_5747_; 
v___x_5662_ = lean_unsigned_to_nat(0u);
v___x_5663_ = lean_array_get_size(v_xs_5660_);
v___x_5747_ = lean_nat_dec_lt(v___x_5662_, v___x_5663_);
if (v___x_5747_ == 0)
{
goto v___jp_5664_;
}
else
{
if (v___x_5747_ == 0)
{
goto v___jp_5664_;
}
else
{
size_t v___x_5748_; size_t v___x_5749_; uint8_t v___x_5750_; 
v___x_5748_ = ((size_t)0ULL);
v___x_5749_ = lean_usize_of_nat(v___x_5663_);
v___x_5750_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_erase_spec__11(v_xs_5660_, v___x_5748_, v___x_5749_);
if (v___x_5750_ == 0)
{
goto v___jp_5664_;
}
else
{
lean_object* v___x_5751_; lean_object* v___x_5752_; 
lean_dec_ref(v_toErase_5661_);
lean_dec_ref(v_xs_5660_);
lean_dec_ref(v_fixedParamPerms_5659_);
v___x_5751_ = lean_obj_once(&l_Lean_Elab_FixedParamPerms_erase___closed__5, &l_Lean_Elab_FixedParamPerms_erase___closed__5_once, _init_l_Lean_Elab_FixedParamPerms_erase___closed__5);
v___x_5752_ = l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0(v___x_5751_);
return v___x_5752_;
}
}
}
v___jp_5664_:
{
lean_object* v_numFixed_5665_; lean_object* v_perms_5666_; lean_object* v_revDeps_5667_; uint8_t v___x_5668_; 
v_numFixed_5665_ = lean_ctor_get(v_fixedParamPerms_5659_, 0);
v_perms_5666_ = lean_ctor_get(v_fixedParamPerms_5659_, 1);
lean_inc_ref(v_perms_5666_);
v_revDeps_5667_ = lean_ctor_get(v_fixedParamPerms_5659_, 2);
lean_inc_ref(v_revDeps_5667_);
v___x_5668_ = lean_nat_dec_eq(v_numFixed_5665_, v___x_5663_);
if (v___x_5668_ == 0)
{
lean_object* v___x_5669_; lean_object* v___x_5670_; 
lean_dec_ref(v_revDeps_5667_);
lean_dec_ref(v_perms_5666_);
lean_dec_ref(v_toErase_5661_);
lean_dec_ref(v_xs_5660_);
lean_dec_ref(v_fixedParamPerms_5659_);
v___x_5669_ = lean_obj_once(&l_Lean_Elab_FixedParamPerms_erase___closed__1, &l_Lean_Elab_FixedParamPerms_erase___closed__1_once, _init_l_Lean_Elab_FixedParamPerms_erase___closed__1);
v___x_5670_ = l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0(v___x_5669_);
return v___x_5670_;
}
else
{
lean_object* v___x_5671_; lean_object* v___x_5672_; uint8_t v_changed_5673_; 
v___x_5671_ = lean_array_get_size(v_toErase_5661_);
v___x_5672_ = lean_array_get_size(v_perms_5666_);
v_changed_5673_ = lean_nat_dec_eq(v___x_5671_, v___x_5672_);
if (v_changed_5673_ == 0)
{
lean_object* v___x_5674_; lean_object* v___x_5675_; 
lean_dec_ref(v_revDeps_5667_);
lean_dec_ref(v_perms_5666_);
lean_dec_ref(v_toErase_5661_);
lean_dec_ref(v_xs_5660_);
lean_dec_ref(v_fixedParamPerms_5659_);
v___x_5674_ = lean_obj_once(&l_Lean_Elab_FixedParamPerms_erase___closed__3, &l_Lean_Elab_FixedParamPerms_erase___closed__3_once, _init_l_Lean_Elab_FixedParamPerms_erase___closed__3);
v___x_5675_ = l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0(v___x_5674_);
return v___x_5675_;
}
else
{
uint8_t v_changed_5676_; lean_object* v___x_5677_; lean_object* v_mask_5678_; lean_object* v___x_5679_; lean_object* v___x_5680_; lean_object* v___x_5681_; lean_object* v___x_5682_; lean_object* v___x_5683_; lean_object* v_fst_5684_; lean_object* v___x_5686_; uint8_t v_isShared_5687_; uint8_t v_isSharedCheck_5745_; 
v_changed_5676_ = 0;
v___x_5677_ = lean_box(v_changed_5676_);
lean_inc(v_numFixed_5665_);
v_mask_5678_ = lean_mk_array(v_numFixed_5665_, v___x_5677_);
v___x_5679_ = l_Array_toSubarray___redArg(v_toErase_5661_, v___x_5662_, v___x_5671_);
lean_inc_ref(v_perms_5666_);
v___x_5680_ = l_Array_toSubarray___redArg(v_perms_5666_, v___x_5662_, v___x_5672_);
v___x_5681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5681_, 0, v___x_5679_);
lean_ctor_set(v___x_5681_, 1, v___x_5680_);
v___x_5682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5682_, 0, v_mask_5678_);
lean_ctor_set(v___x_5682_, 1, v___x_5681_);
v___x_5683_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg(v___x_5671_, v___x_5671_, v___x_5672_, v___x_5662_, v___x_5682_);
v_fst_5684_ = lean_ctor_get(v___x_5683_, 0);
v_isSharedCheck_5745_ = !lean_is_exclusive(v___x_5683_);
if (v_isSharedCheck_5745_ == 0)
{
lean_object* v_unused_5746_; 
v_unused_5746_ = lean_ctor_get(v___x_5683_, 1);
lean_dec(v_unused_5746_);
v___x_5686_ = v___x_5683_;
v_isShared_5687_ = v_isSharedCheck_5745_;
goto v_resetjp_5685_;
}
else
{
lean_inc(v_fst_5684_);
lean_dec(v___x_5683_);
v___x_5686_ = lean_box(0);
v_isShared_5687_ = v_isSharedCheck_5745_;
goto v_resetjp_5685_;
}
v_resetjp_5685_:
{
lean_object* v___x_5688_; lean_object* v___x_5690_; 
v___x_5688_ = lean_box(v_changed_5673_);
if (v_isShared_5687_ == 0)
{
lean_ctor_set(v___x_5686_, 1, v___x_5688_);
v___x_5690_ = v___x_5686_;
goto v_reusejp_5689_;
}
else
{
lean_object* v_reuseFailAlloc_5744_; 
v_reuseFailAlloc_5744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5744_, 0, v_fst_5684_);
lean_ctor_set(v_reuseFailAlloc_5744_, 1, v___x_5688_);
v___x_5690_ = v_reuseFailAlloc_5744_;
goto v_reusejp_5689_;
}
v_reusejp_5689_:
{
lean_object* v___x_5691_; lean_object* v___x_5693_; uint8_t v_isShared_5694_; uint8_t v_isSharedCheck_5740_; 
v___x_5691_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg(v___x_5672_, v_perms_5666_, v___x_5671_, v_fixedParamPerms_5659_, v___x_5690_);
v_isSharedCheck_5740_ = !lean_is_exclusive(v_fixedParamPerms_5659_);
if (v_isSharedCheck_5740_ == 0)
{
lean_object* v_unused_5741_; lean_object* v_unused_5742_; lean_object* v_unused_5743_; 
v_unused_5741_ = lean_ctor_get(v_fixedParamPerms_5659_, 2);
lean_dec(v_unused_5741_);
v_unused_5742_ = lean_ctor_get(v_fixedParamPerms_5659_, 1);
lean_dec(v_unused_5742_);
v_unused_5743_ = lean_ctor_get(v_fixedParamPerms_5659_, 0);
lean_dec(v_unused_5743_);
v___x_5693_ = v_fixedParamPerms_5659_;
v_isShared_5694_ = v_isSharedCheck_5740_;
goto v_resetjp_5692_;
}
else
{
lean_dec(v_fixedParamPerms_5659_);
v___x_5693_ = lean_box(0);
v_isShared_5694_ = v_isSharedCheck_5740_;
goto v_resetjp_5692_;
}
v_resetjp_5692_:
{
lean_object* v_fst_5695_; lean_object* v___x_5697_; uint8_t v_isShared_5698_; uint8_t v_isSharedCheck_5738_; 
v_fst_5695_ = lean_ctor_get(v___x_5691_, 0);
v_isSharedCheck_5738_ = !lean_is_exclusive(v___x_5691_);
if (v_isSharedCheck_5738_ == 0)
{
lean_object* v_unused_5739_; 
v_unused_5739_ = lean_ctor_get(v___x_5691_, 1);
lean_dec(v_unused_5739_);
v___x_5697_ = v___x_5691_;
v_isShared_5698_ = v_isSharedCheck_5738_;
goto v_resetjp_5696_;
}
else
{
lean_inc(v_fst_5695_);
lean_dec(v___x_5691_);
v___x_5697_ = lean_box(0);
v_isShared_5698_ = v_isSharedCheck_5738_;
goto v_resetjp_5696_;
}
v_resetjp_5696_:
{
lean_object* v___x_5699_; lean_object* v___x_5700_; lean_object* v___x_5701_; lean_object* v___x_5702_; lean_object* v___x_5704_; 
v___x_5699_ = lean_array_get_size(v_fst_5695_);
v___x_5700_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___closed__0));
v___x_5701_ = l_Array_toSubarray___redArg(v_fst_5695_, v___x_5662_, v___x_5699_);
v___x_5702_ = l_Array_toSubarray___redArg(v_xs_5660_, v___x_5662_, v___x_5663_);
if (v_isShared_5698_ == 0)
{
lean_ctor_set(v___x_5697_, 1, v___x_5702_);
lean_ctor_set(v___x_5697_, 0, v___x_5701_);
v___x_5704_ = v___x_5697_;
goto v_reusejp_5703_;
}
else
{
lean_object* v_reuseFailAlloc_5737_; 
v_reuseFailAlloc_5737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5737_, 0, v___x_5701_);
lean_ctor_set(v_reuseFailAlloc_5737_, 1, v___x_5702_);
v___x_5704_ = v_reuseFailAlloc_5737_;
goto v_reusejp_5703_;
}
v_reusejp_5703_:
{
lean_object* v___x_5705_; lean_object* v___x_5706_; lean_object* v___x_5707_; lean_object* v___x_5708_; lean_object* v_snd_5709_; lean_object* v_snd_5710_; lean_object* v_fst_5711_; lean_object* v_fst_5712_; lean_object* v___x_5714_; uint8_t v_isShared_5715_; uint8_t v_isSharedCheck_5735_; 
v___x_5705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5705_, 0, v___x_5700_);
lean_ctor_set(v___x_5705_, 1, v___x_5704_);
v___x_5706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5706_, 0, v___x_5700_);
lean_ctor_set(v___x_5706_, 1, v___x_5705_);
v___x_5707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5707_, 0, v___x_5700_);
lean_ctor_set(v___x_5707_, 1, v___x_5706_);
v___x_5708_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg(v___x_5699_, v___x_5662_, v___x_5707_);
v_snd_5709_ = lean_ctor_get(v___x_5708_, 1);
lean_inc(v_snd_5709_);
v_snd_5710_ = lean_ctor_get(v_snd_5709_, 1);
lean_inc(v_snd_5710_);
v_fst_5711_ = lean_ctor_get(v___x_5708_, 0);
lean_inc(v_fst_5711_);
lean_dec_ref(v___x_5708_);
v_fst_5712_ = lean_ctor_get(v_snd_5709_, 0);
v_isSharedCheck_5735_ = !lean_is_exclusive(v_snd_5709_);
if (v_isSharedCheck_5735_ == 0)
{
lean_object* v_unused_5736_; 
v_unused_5736_ = lean_ctor_get(v_snd_5709_, 1);
lean_dec(v_unused_5736_);
v___x_5714_ = v_snd_5709_;
v_isShared_5715_ = v_isSharedCheck_5735_;
goto v_resetjp_5713_;
}
else
{
lean_inc(v_fst_5712_);
lean_dec(v_snd_5709_);
v___x_5714_ = lean_box(0);
v_isShared_5715_ = v_isSharedCheck_5735_;
goto v_resetjp_5713_;
}
v_resetjp_5713_:
{
lean_object* v_fst_5716_; lean_object* v___x_5718_; uint8_t v_isShared_5719_; uint8_t v_isSharedCheck_5733_; 
v_fst_5716_ = lean_ctor_get(v_snd_5710_, 0);
v_isSharedCheck_5733_ = !lean_is_exclusive(v_snd_5710_);
if (v_isSharedCheck_5733_ == 0)
{
lean_object* v_unused_5734_; 
v_unused_5734_ = lean_ctor_get(v_snd_5710_, 1);
lean_dec(v_unused_5734_);
v___x_5718_ = v_snd_5710_;
v_isShared_5719_ = v_isSharedCheck_5733_;
goto v_resetjp_5717_;
}
else
{
lean_inc(v_fst_5716_);
lean_dec(v_snd_5710_);
v___x_5718_ = lean_box(0);
v_isShared_5719_ = v_isSharedCheck_5733_;
goto v_resetjp_5717_;
}
v_resetjp_5717_:
{
lean_object* v___x_5720_; size_t v_sz_5721_; size_t v___x_5722_; lean_object* v___x_5723_; lean_object* v___x_5725_; 
v___x_5720_ = lean_array_get_size(v_fst_5716_);
v_sz_5721_ = lean_array_size(v_perms_5666_);
v___x_5722_ = ((size_t)0ULL);
v___x_5723_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__2(v_fst_5711_, v_sz_5721_, v___x_5722_, v_perms_5666_);
lean_dec(v_fst_5711_);
if (v_isShared_5694_ == 0)
{
lean_ctor_set(v___x_5693_, 1, v___x_5723_);
lean_ctor_set(v___x_5693_, 0, v___x_5720_);
v___x_5725_ = v___x_5693_;
goto v_reusejp_5724_;
}
else
{
lean_object* v_reuseFailAlloc_5732_; 
v_reuseFailAlloc_5732_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5732_, 0, v___x_5720_);
lean_ctor_set(v_reuseFailAlloc_5732_, 1, v___x_5723_);
lean_ctor_set(v_reuseFailAlloc_5732_, 2, v_revDeps_5667_);
v___x_5725_ = v_reuseFailAlloc_5732_;
goto v_reusejp_5724_;
}
v_reusejp_5724_:
{
lean_object* v___x_5727_; 
if (v_isShared_5719_ == 0)
{
lean_ctor_set(v___x_5718_, 1, v_fst_5712_);
v___x_5727_ = v___x_5718_;
goto v_reusejp_5726_;
}
else
{
lean_object* v_reuseFailAlloc_5731_; 
v_reuseFailAlloc_5731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5731_, 0, v_fst_5716_);
lean_ctor_set(v_reuseFailAlloc_5731_, 1, v_fst_5712_);
v___x_5727_ = v_reuseFailAlloc_5731_;
goto v_reusejp_5726_;
}
v_reusejp_5726_:
{
lean_object* v___x_5729_; 
if (v_isShared_5715_ == 0)
{
lean_ctor_set(v___x_5714_, 1, v___x_5727_);
lean_ctor_set(v___x_5714_, 0, v___x_5725_);
v___x_5729_ = v___x_5714_;
goto v_reusejp_5728_;
}
else
{
lean_object* v_reuseFailAlloc_5730_; 
v_reuseFailAlloc_5730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5730_, 0, v___x_5725_);
lean_ctor_set(v_reuseFailAlloc_5730_, 1, v___x_5727_);
v___x_5729_ = v_reuseFailAlloc_5730_;
goto v_reusejp_5728_;
}
v_reusejp_5728_:
{
return v___x_5729_;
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
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6(lean_object* v_upperBound_5753_, lean_object* v___x_5754_, lean_object* v_fixedParamPerms_5755_, lean_object* v_next_5756_, lean_object* v___x_5757_, lean_object* v___x_5758_, lean_object* v_inst_5759_, lean_object* v_R_5760_, lean_object* v_a_5761_, lean_object* v_b_5762_, lean_object* v_c_5763_){
_start:
{
lean_object* v___x_5764_; 
v___x_5764_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg(v_upperBound_5753_, v___x_5754_, v_fixedParamPerms_5755_, v_next_5756_, v___x_5757_, v___x_5758_, v_a_5761_, v_b_5762_);
return v___x_5764_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___boxed(lean_object* v_upperBound_5765_, lean_object* v___x_5766_, lean_object* v_fixedParamPerms_5767_, lean_object* v_next_5768_, lean_object* v___x_5769_, lean_object* v___x_5770_, lean_object* v_inst_5771_, lean_object* v_R_5772_, lean_object* v_a_5773_, lean_object* v_b_5774_, lean_object* v_c_5775_){
_start:
{
lean_object* v_res_5776_; 
v_res_5776_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6(v_upperBound_5765_, v___x_5766_, v_fixedParamPerms_5767_, v_next_5768_, v___x_5769_, v___x_5770_, v_inst_5771_, v_R_5772_, v_a_5773_, v_b_5774_, v_c_5775_);
lean_dec(v___x_5770_);
lean_dec(v___x_5769_);
lean_dec(v_next_5768_);
lean_dec_ref(v_fixedParamPerms_5767_);
lean_dec_ref(v___x_5766_);
lean_dec(v_upperBound_5765_);
return v_res_5776_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7(lean_object* v_upperBound_5777_, lean_object* v___x_5778_, lean_object* v___x_5779_, lean_object* v___x_5780_, lean_object* v_fixedParamPerms_5781_, lean_object* v_inst_5782_, lean_object* v_R_5783_, lean_object* v_a_5784_, lean_object* v_b_5785_, lean_object* v_c_5786_){
_start:
{
lean_object* v___x_5787_; 
v___x_5787_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg(v_upperBound_5777_, v___x_5778_, v___x_5779_, v___x_5780_, v_fixedParamPerms_5781_, v_a_5784_, v_b_5785_);
return v___x_5787_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___boxed(lean_object* v_upperBound_5788_, lean_object* v___x_5789_, lean_object* v___x_5790_, lean_object* v___x_5791_, lean_object* v_fixedParamPerms_5792_, lean_object* v_inst_5793_, lean_object* v_R_5794_, lean_object* v_a_5795_, lean_object* v_b_5796_, lean_object* v_c_5797_){
_start:
{
lean_object* v_res_5798_; 
v_res_5798_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7(v_upperBound_5788_, v___x_5789_, v___x_5790_, v___x_5791_, v_fixedParamPerms_5792_, v_inst_5793_, v_R_5794_, v_a_5795_, v_b_5796_, v_c_5797_);
lean_dec(v_a_5795_);
lean_dec_ref(v_fixedParamPerms_5792_);
lean_dec(v___x_5791_);
lean_dec(v___x_5790_);
lean_dec_ref(v___x_5789_);
lean_dec(v_upperBound_5788_);
return v_res_5798_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8(lean_object* v___x_5799_, lean_object* v___x_5800_, lean_object* v___x_5801_, lean_object* v_fixedParamPerms_5802_, lean_object* v_inst_5803_, lean_object* v_a_5804_){
_start:
{
lean_object* v___x_5805_; 
v___x_5805_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg(v___x_5799_, v___x_5800_, v___x_5801_, v_fixedParamPerms_5802_, v_a_5804_);
return v___x_5805_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___boxed(lean_object* v___x_5806_, lean_object* v___x_5807_, lean_object* v___x_5808_, lean_object* v_fixedParamPerms_5809_, lean_object* v_inst_5810_, lean_object* v_a_5811_){
_start:
{
lean_object* v_res_5812_; 
v_res_5812_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8(v___x_5806_, v___x_5807_, v___x_5808_, v_fixedParamPerms_5809_, v_inst_5810_, v_a_5811_);
lean_dec_ref(v_fixedParamPerms_5809_);
lean_dec(v___x_5808_);
lean_dec_ref(v___x_5807_);
lean_dec(v___x_5806_);
return v_res_5812_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9(lean_object* v_upperBound_5813_, lean_object* v_inst_5814_, lean_object* v_R_5815_, lean_object* v_a_5816_, lean_object* v_b_5817_, lean_object* v_c_5818_){
_start:
{
lean_object* v___x_5819_; 
v___x_5819_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg(v_upperBound_5813_, v_a_5816_, v_b_5817_);
return v___x_5819_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___boxed(lean_object* v_upperBound_5820_, lean_object* v_inst_5821_, lean_object* v_R_5822_, lean_object* v_a_5823_, lean_object* v_b_5824_, lean_object* v_c_5825_){
_start:
{
lean_object* v_res_5826_; 
v_res_5826_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9(v_upperBound_5820_, v_inst_5821_, v_R_5822_, v_a_5823_, v_b_5824_, v_c_5825_);
lean_dec(v_upperBound_5820_);
return v_res_5826_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10(lean_object* v_upperBound_5827_, lean_object* v___x_5828_, lean_object* v___x_5829_, lean_object* v_inst_5830_, lean_object* v_R_5831_, lean_object* v_a_5832_, lean_object* v_b_5833_, lean_object* v_c_5834_){
_start:
{
lean_object* v___x_5835_; 
v___x_5835_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg(v_upperBound_5827_, v___x_5828_, v___x_5829_, v_a_5832_, v_b_5833_);
return v___x_5835_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___boxed(lean_object* v_upperBound_5836_, lean_object* v___x_5837_, lean_object* v___x_5838_, lean_object* v_inst_5839_, lean_object* v_R_5840_, lean_object* v_a_5841_, lean_object* v_b_5842_, lean_object* v_c_5843_){
_start:
{
lean_object* v_res_5844_; 
v_res_5844_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10(v_upperBound_5836_, v___x_5837_, v___x_5838_, v_inst_5839_, v_R_5840_, v_a_5841_, v_b_5842_, v_c_5843_);
lean_dec(v___x_5838_);
lean_dec(v___x_5837_);
lean_dec(v_upperBound_5836_);
return v_res_5844_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7(lean_object* v_upperBound_5845_, lean_object* v___x_5846_, lean_object* v_fixedParamPerms_5847_, lean_object* v___x_5848_, lean_object* v___x_5849_, lean_object* v_inst_5850_, lean_object* v_R_5851_, lean_object* v_a_5852_, lean_object* v_b_5853_, lean_object* v_c_5854_){
_start:
{
lean_object* v___x_5855_; 
v___x_5855_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg(v_upperBound_5845_, v___x_5846_, v_fixedParamPerms_5847_, v___x_5848_, v___x_5849_, v_a_5852_, v_b_5853_);
return v___x_5855_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___boxed(lean_object* v_upperBound_5856_, lean_object* v___x_5857_, lean_object* v_fixedParamPerms_5858_, lean_object* v___x_5859_, lean_object* v___x_5860_, lean_object* v_inst_5861_, lean_object* v_R_5862_, lean_object* v_a_5863_, lean_object* v_b_5864_, lean_object* v_c_5865_){
_start:
{
lean_object* v_res_5866_; 
v_res_5866_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7(v_upperBound_5856_, v___x_5857_, v_fixedParamPerms_5858_, v___x_5859_, v___x_5860_, v_inst_5861_, v_R_5862_, v_a_5863_, v_b_5864_, v_c_5865_);
lean_dec(v___x_5860_);
lean_dec(v___x_5859_);
lean_dec_ref(v_fixedParamPerms_5858_);
lean_dec_ref(v___x_5857_);
lean_dec(v_upperBound_5856_);
return v_res_5866_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5924_; uint8_t v___x_5925_; lean_object* v___x_5926_; 
v___x_5924_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_5925_ = 0;
v___x_5926_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__23_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_5924_, v___x_5925_, v___x_5926_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2____boxed(lean_object* v_a_5929_){
_start:
{
lean_object* v_res_5930_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_();
v_res_5930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5930_, 0, _res.v0);
}
return v_res_5930_;
}
}
lean_object* runtime_initialize_Lean_Elab_PreDefinition_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_PreDefinition_FixedParams(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_PreDefinition_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_PreDefinition_FixedParams(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_PreDefinition_Basic(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_PreDefinition_FixedParams(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_PreDefinition_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_FixedParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_PreDefinition_FixedParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_PreDefinition_FixedParams(builtin);
}
#ifdef __cplusplus
}
#endif
