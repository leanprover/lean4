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
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateLambda(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_instInhabitedPreDefinition_default;
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Std_Format_indentD(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_getParamRevDeps___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_getParamRevDeps___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_getParamRevDeps___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_getParamRevDeps___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getParamRevDeps___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_getParamRevDeps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_getParamRevDeps___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_getParamRevDeps___closed__0 = (const lean_object*)&l_Lean_Elab_getParamRevDeps___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_getParamRevDeps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getParamRevDeps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0 = (const lean_object*)&l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0_value;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__10(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Elab_getFixedParamsInfo_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Elab_getFixedParamsInfo_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Elab.PreDefinition.FixedParams"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Elab.getFixedParamsInfo"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 185, .m_capacity = 185, .m_length = 184, .m_data = "assertion violation: params.size = arities[callerIdx]!\n\n      -- TODO: transform is overkill, a simple visit-all-subexpression that takes applications\n      -- as whole suffices\n      "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__2_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__3;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_getFixedParamsInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "getFixedParams:"};
static const lean_object* l_Lean_Elab_getFixedParamsInfo___closed__0 = (const lean_object*)&l_Lean_Elab_getFixedParamsInfo___closed__0_value;
static lean_once_cell_t l_Lean_Elab_getFixedParamsInfo___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getFixedParamsInfo___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamsInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamsInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___boxed(lean_object**);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "assertion violation: paramInfo[0]! = some paramIdx\n        "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__1;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_getFixedParamPerms___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "assertion violation: xs.size = paramInfos.size\n\n    "};
static const lean_object* l_Lean_Elab_getFixedParamPerms___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_getFixedParamPerms___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_getFixedParamPerms___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getFixedParamPerms___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamPerms___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamPerms___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamPerms(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamPerms___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_FixedParamPerm_numFixed_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_FixedParamPerm_numFixed_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_numFixed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_numFixed___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_FixedParamPerm_isFixed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_isFixed___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_FixedParamPerm_instantiateForall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Lean.Elab.FixedParamPerm.instantiateForall"};
static const lean_object* l_Lean_Elab_FixedParamPerm_instantiateForall___closed__0 = (const lean_object*)&l_Lean_Elab_FixedParamPerm_instantiateForall___closed__0_value;
static const lean_string_object l_Lean_Elab_FixedParamPerm_instantiateForall___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "assertion violation: xs.size = perm.numFixed\n  "};
static const lean_object* l_Lean_Elab_FixedParamPerm_instantiateForall___closed__1 = (const lean_object*)&l_Lean_Elab_FixedParamPerm_instantiateForall___closed__1_value;
static lean_once_cell_t l_Lean_Elab_FixedParamPerm_instantiateForall___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_FixedParamPerm_instantiateForall___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_instantiateForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Lean.Elab.FixedParamPerm.instantiateLambda"};
static const lean_object* l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__0 = (const lean_object*)&l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__0_value;
static lean_once_cell_t l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_instantiateLambda(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg(lean_object* v_e_679_, lean_object* v_fvarId_680_, lean_object* v___y_681_){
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
lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; 
v___x_699_ = lean_st_ref_put(v___y_681_, v___x_698_);
v___x_700_ = lean_box(v_fst_687_);
v___x_701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_701_, 0, v___x_700_);
return v___x_701_;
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
v_res_722_ = l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg(v_e_718_, v_fvarId_719_, v___y_720_);
lean_dec(v___y_720_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0(lean_object* v_e_723_, lean_object* v_fvarId_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
lean_object* v___x_730_; 
v___x_730_ = l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg(v_e_723_, v_fvarId_724_, v___y_726_);
return v___x_730_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___boxed(lean_object* v_e_731_, lean_object* v_fvarId_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_){
_start:
{
lean_object* v_res_738_; 
v_res_738_ = l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0(v_e_731_, v_fvarId_732_, v___y_733_, v___y_734_, v___y_735_, v___y_736_);
lean_dec(v___y_736_);
lean_dec_ref(v___y_735_);
lean_dec(v___y_734_);
lean_dec_ref(v___y_733_);
return v_res_738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0(lean_object* v_k_739_, lean_object* v_b_740_, lean_object* v_c_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_){
_start:
{
lean_object* v___x_747_; 
lean_inc(v___y_745_);
lean_inc_ref(v___y_744_);
lean_inc(v___y_743_);
lean_inc_ref(v___y_742_);
v___x_747_ = lean_apply_7(v_k_739_, v_b_740_, v_c_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, lean_box(0));
return v___x_747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0___boxed(lean_object* v_k_748_, lean_object* v_b_749_, lean_object* v_c_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_){
_start:
{
lean_object* v_res_756_; 
v_res_756_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0(v_k_748_, v_b_749_, v_c_750_, v___y_751_, v___y_752_, v___y_753_, v___y_754_);
lean_dec(v___y_754_);
lean_dec_ref(v___y_753_);
lean_dec(v___y_752_);
lean_dec_ref(v___y_751_);
return v_res_756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(lean_object* v_e_757_, lean_object* v_k_758_, uint8_t v_cleanupAnnotations_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_){
_start:
{
lean_object* v___f_765_; uint8_t v___x_766_; uint8_t v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; 
v___f_765_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_765_, 0, v_k_758_);
v___x_766_ = 1;
v___x_767_ = 0;
v___x_768_ = lean_box(0);
v___x_769_ = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_757_, v___x_766_, v___x_767_, v___x_766_, v___x_767_, v___x_768_, v___f_765_, v_cleanupAnnotations_759_, v___y_760_, v___y_761_, v___y_762_, v___y_763_);
if (lean_ptr_tag(v___x_769_) == 0)
{
lean_object* v_a_770_; lean_object* v___x_772_; uint8_t v_isShared_773_; uint8_t v_isSharedCheck_777_; 
v_a_770_ = lean_ctor_get(v___x_769_, 0);
v_isSharedCheck_777_ = !lean_is_exclusive(v___x_769_);
if (v_isSharedCheck_777_ == 0)
{
v___x_772_ = v___x_769_;
v_isShared_773_ = v_isSharedCheck_777_;
goto v_resetjp_771_;
}
else
{
lean_inc(v_a_770_);
lean_dec(v___x_769_);
v___x_772_ = lean_box(0);
v_isShared_773_ = v_isSharedCheck_777_;
goto v_resetjp_771_;
}
v_resetjp_771_:
{
lean_object* v___x_775_; 
if (v_isShared_773_ == 0)
{
v___x_775_ = v___x_772_;
goto v_reusejp_774_;
}
else
{
lean_object* v_reuseFailAlloc_776_; 
v_reuseFailAlloc_776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_776_, 0, v_a_770_);
v___x_775_ = v_reuseFailAlloc_776_;
goto v_reusejp_774_;
}
v_reusejp_774_:
{
return v___x_775_;
}
}
}
else
{
lean_object* v_a_778_; lean_object* v___x_780_; uint8_t v_isShared_781_; uint8_t v_isSharedCheck_785_; 
v_a_778_ = lean_ctor_get(v___x_769_, 0);
v_isSharedCheck_785_ = !lean_is_exclusive(v___x_769_);
if (v_isSharedCheck_785_ == 0)
{
v___x_780_ = v___x_769_;
v_isShared_781_ = v_isSharedCheck_785_;
goto v_resetjp_779_;
}
else
{
lean_inc(v_a_778_);
lean_dec(v___x_769_);
v___x_780_ = lean_box(0);
v_isShared_781_ = v_isSharedCheck_785_;
goto v_resetjp_779_;
}
v_resetjp_779_:
{
lean_object* v___x_783_; 
if (v_isShared_781_ == 0)
{
v___x_783_ = v___x_780_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v_a_778_);
v___x_783_ = v_reuseFailAlloc_784_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
return v___x_783_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___boxed(lean_object* v_e_786_, lean_object* v_k_787_, lean_object* v_cleanupAnnotations_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_794_; lean_object* v_res_795_; 
v_cleanupAnnotations_boxed_794_ = lean_unbox(v_cleanupAnnotations_788_);
v_res_795_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(v_e_786_, v_k_787_, v_cleanupAnnotations_boxed_794_, v___y_789_, v___y_790_, v___y_791_, v___y_792_);
lean_dec(v___y_792_);
lean_dec_ref(v___y_791_);
lean_dec(v___y_790_);
lean_dec_ref(v___y_789_);
return v_res_795_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3(lean_object* v_00_u03b1_796_, lean_object* v_e_797_, lean_object* v_k_798_, uint8_t v_cleanupAnnotations_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_){
_start:
{
lean_object* v___x_805_; 
v___x_805_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(v_e_797_, v_k_798_, v_cleanupAnnotations_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_);
return v___x_805_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___boxed(lean_object* v_00_u03b1_806_, lean_object* v_e_807_, lean_object* v_k_808_, lean_object* v_cleanupAnnotations_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_815_; lean_object* v_res_816_; 
v_cleanupAnnotations_boxed_815_ = lean_unbox(v_cleanupAnnotations_809_);
v_res_816_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3(v_00_u03b1_806_, v_e_807_, v_k_808_, v_cleanupAnnotations_boxed_815_, v___y_810_, v___y_811_, v___y_812_, v___y_813_);
lean_dec(v___y_813_);
lean_dec_ref(v___y_812_);
lean_dec(v___y_811_);
lean_dec_ref(v___y_810_);
return v_res_816_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg(lean_object* v_upperBound_817_, lean_object* v_xs_818_, lean_object* v_next_819_, lean_object* v_a_820_, lean_object* v_b_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_){
_start:
{
lean_object* v_a_828_; uint8_t v___x_832_; 
v___x_832_ = lean_nat_dec_lt(v_a_820_, v_upperBound_817_);
if (v___x_832_ == 0)
{
lean_object* v___x_833_; 
lean_dec(v_a_820_);
v___x_833_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_833_, 0, v_b_821_);
return v___x_833_;
}
else
{
lean_object* v___x_834_; lean_object* v___x_835_; 
v___x_834_ = lean_array_fget_borrowed(v_xs_818_, v_a_820_);
lean_inc(v___x_834_);
v___x_835_ = lean_infer_type(v___x_834_, v___y_822_, v___y_823_, v___y_824_, v___y_825_);
if (lean_ptr_tag(v___x_835_) == 0)
{
lean_object* v_a_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; 
v_a_836_ = lean_ctor_get(v___x_835_, 0);
lean_inc(v_a_836_);
lean_dec_ref_known(v___x_835_, 1);
v___x_837_ = lean_array_fget_borrowed(v_xs_818_, v_next_819_);
v___x_838_ = l_Lean_Expr_fvarId_x21(v___x_837_);
v___x_839_ = l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg(v_a_836_, v___x_838_, v___y_823_);
if (lean_ptr_tag(v___x_839_) == 0)
{
lean_object* v_a_840_; uint8_t v___x_841_; 
v_a_840_ = lean_ctor_get(v___x_839_, 0);
lean_inc(v_a_840_);
lean_dec_ref_known(v___x_839_, 1);
v___x_841_ = lean_unbox(v_a_840_);
lean_dec(v_a_840_);
if (v___x_841_ == 0)
{
v_a_828_ = v_b_821_;
goto v___jp_827_;
}
else
{
lean_object* v___x_842_; 
lean_inc(v_a_820_);
v___x_842_ = lean_array_push(v_b_821_, v_a_820_);
v_a_828_ = v___x_842_;
goto v___jp_827_;
}
}
else
{
lean_object* v_a_843_; lean_object* v___x_845_; uint8_t v_isShared_846_; uint8_t v_isSharedCheck_850_; 
lean_dec_ref(v_b_821_);
lean_dec(v_a_820_);
v_a_843_ = lean_ctor_get(v___x_839_, 0);
v_isSharedCheck_850_ = !lean_is_exclusive(v___x_839_);
if (v_isSharedCheck_850_ == 0)
{
v___x_845_ = v___x_839_;
v_isShared_846_ = v_isSharedCheck_850_;
goto v_resetjp_844_;
}
else
{
lean_inc(v_a_843_);
lean_dec(v___x_839_);
v___x_845_ = lean_box(0);
v_isShared_846_ = v_isSharedCheck_850_;
goto v_resetjp_844_;
}
v_resetjp_844_:
{
lean_object* v___x_848_; 
if (v_isShared_846_ == 0)
{
v___x_848_ = v___x_845_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v_a_843_);
v___x_848_ = v_reuseFailAlloc_849_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
return v___x_848_;
}
}
}
}
else
{
lean_object* v_a_851_; lean_object* v___x_853_; uint8_t v_isShared_854_; uint8_t v_isSharedCheck_858_; 
lean_dec_ref(v_b_821_);
lean_dec(v_a_820_);
v_a_851_ = lean_ctor_get(v___x_835_, 0);
v_isSharedCheck_858_ = !lean_is_exclusive(v___x_835_);
if (v_isSharedCheck_858_ == 0)
{
v___x_853_ = v___x_835_;
v_isShared_854_ = v_isSharedCheck_858_;
goto v_resetjp_852_;
}
else
{
lean_inc(v_a_851_);
lean_dec(v___x_835_);
v___x_853_ = lean_box(0);
v_isShared_854_ = v_isSharedCheck_858_;
goto v_resetjp_852_;
}
v_resetjp_852_:
{
lean_object* v___x_856_; 
if (v_isShared_854_ == 0)
{
v___x_856_ = v___x_853_;
goto v_reusejp_855_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v_a_851_);
v___x_856_ = v_reuseFailAlloc_857_;
goto v_reusejp_855_;
}
v_reusejp_855_:
{
return v___x_856_;
}
}
}
}
v___jp_827_:
{
lean_object* v___x_829_; lean_object* v___x_830_; 
v___x_829_ = lean_unsigned_to_nat(1u);
v___x_830_ = lean_nat_add(v_a_820_, v___x_829_);
lean_dec(v_a_820_);
v_a_820_ = v___x_830_;
v_b_821_ = v_a_828_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg___boxed(lean_object* v_upperBound_859_, lean_object* v_xs_860_, lean_object* v_next_861_, lean_object* v_a_862_, lean_object* v_b_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_){
_start:
{
lean_object* v_res_869_; 
v_res_869_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg(v_upperBound_859_, v_xs_860_, v_next_861_, v_a_862_, v_b_863_, v___y_864_, v___y_865_, v___y_866_, v___y_867_);
lean_dec(v___y_867_);
lean_dec_ref(v___y_866_);
lean_dec(v___y_865_);
lean_dec_ref(v___y_864_);
lean_dec(v_next_861_);
lean_dec_ref(v_xs_860_);
lean_dec(v_upperBound_859_);
return v_res_869_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg(lean_object* v_upperBound_872_, lean_object* v___x_873_, lean_object* v_xs_874_, lean_object* v_a_875_, lean_object* v_b_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_){
_start:
{
uint8_t v___x_882_; 
v___x_882_ = lean_nat_dec_lt(v_a_875_, v_upperBound_872_);
if (v___x_882_ == 0)
{
lean_object* v___x_883_; 
lean_dec(v_a_875_);
v___x_883_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_883_, 0, v_b_876_);
return v___x_883_;
}
else
{
lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; 
v___x_884_ = lean_unsigned_to_nat(1u);
v___x_885_ = lean_nat_add(v_a_875_, v___x_884_);
v___x_886_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg___closed__0));
lean_inc(v___x_885_);
v___x_887_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg(v___x_873_, v_xs_874_, v_a_875_, v___x_885_, v___x_886_, v___y_877_, v___y_878_, v___y_879_, v___y_880_);
lean_dec(v_a_875_);
if (lean_ptr_tag(v___x_887_) == 0)
{
lean_object* v_a_888_; lean_object* v___x_889_; 
v_a_888_ = lean_ctor_get(v___x_887_, 0);
lean_inc(v_a_888_);
lean_dec_ref_known(v___x_887_, 1);
v___x_889_ = lean_array_push(v_b_876_, v_a_888_);
v_a_875_ = v___x_885_;
v_b_876_ = v___x_889_;
goto _start;
}
else
{
lean_object* v_a_891_; lean_object* v___x_893_; uint8_t v_isShared_894_; uint8_t v_isSharedCheck_898_; 
lean_dec(v___x_885_);
lean_dec_ref(v_b_876_);
v_a_891_ = lean_ctor_get(v___x_887_, 0);
v_isSharedCheck_898_ = !lean_is_exclusive(v___x_887_);
if (v_isSharedCheck_898_ == 0)
{
v___x_893_ = v___x_887_;
v_isShared_894_ = v_isSharedCheck_898_;
goto v_resetjp_892_;
}
else
{
lean_inc(v_a_891_);
lean_dec(v___x_887_);
v___x_893_ = lean_box(0);
v_isShared_894_ = v_isSharedCheck_898_;
goto v_resetjp_892_;
}
v_resetjp_892_:
{
lean_object* v___x_896_; 
if (v_isShared_894_ == 0)
{
v___x_896_ = v___x_893_;
goto v_reusejp_895_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v_a_891_);
v___x_896_ = v_reuseFailAlloc_897_;
goto v_reusejp_895_;
}
v_reusejp_895_:
{
return v___x_896_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg___boxed(lean_object* v_upperBound_899_, lean_object* v___x_900_, lean_object* v_xs_901_, lean_object* v_a_902_, lean_object* v_b_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_){
_start:
{
lean_object* v_res_909_; 
v_res_909_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg(v_upperBound_899_, v___x_900_, v_xs_901_, v_a_902_, v_b_903_, v___y_904_, v___y_905_, v___y_906_, v___y_907_);
lean_dec(v___y_907_);
lean_dec_ref(v___y_906_);
lean_dec(v___y_905_);
lean_dec_ref(v___y_904_);
lean_dec_ref(v_xs_901_);
lean_dec(v___x_900_);
lean_dec(v_upperBound_899_);
return v_res_909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getParamRevDeps___lam__0(lean_object* v_xs_912_, lean_object* v_x_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_){
_start:
{
lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v_revDeps_921_; lean_object* v___x_922_; 
v___x_919_ = lean_array_get_size(v_xs_912_);
v___x_920_ = lean_unsigned_to_nat(0u);
v_revDeps_921_ = ((lean_object*)(l_Lean_Elab_getParamRevDeps___lam__0___closed__0));
v___x_922_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg(v___x_919_, v___x_919_, v_xs_912_, v___x_920_, v_revDeps_921_, v___y_914_, v___y_915_, v___y_916_, v___y_917_);
return v___x_922_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getParamRevDeps___lam__0___boxed(lean_object* v_xs_923_, lean_object* v_x_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_){
_start:
{
lean_object* v_res_930_; 
v_res_930_ = l_Lean_Elab_getParamRevDeps___lam__0(v_xs_923_, v_x_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
lean_dec(v___y_928_);
lean_dec_ref(v___y_927_);
lean_dec(v___y_926_);
lean_dec_ref(v___y_925_);
lean_dec_ref(v_x_924_);
lean_dec_ref(v_xs_923_);
return v_res_930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getParamRevDeps(lean_object* v_value_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_){
_start:
{
lean_object* v___f_938_; uint8_t v___x_939_; lean_object* v___x_940_; 
v___f_938_ = ((lean_object*)(l_Lean_Elab_getParamRevDeps___closed__0));
v___x_939_ = 1;
v___x_940_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(v_value_932_, v___f_938_, v___x_939_, v_a_933_, v_a_934_, v_a_935_, v_a_936_);
return v___x_940_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getParamRevDeps___boxed(lean_object* v_value_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_){
_start:
{
lean_object* v_res_947_; 
v_res_947_ = l_Lean_Elab_getParamRevDeps(v_value_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_);
lean_dec(v_a_945_);
lean_dec_ref(v_a_944_);
lean_dec(v_a_943_);
lean_dec_ref(v_a_942_);
return v_res_947_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1(lean_object* v_upperBound_948_, lean_object* v_xs_949_, lean_object* v_next_950_, lean_object* v_inst_951_, lean_object* v_R_952_, lean_object* v_a_953_, lean_object* v_b_954_, lean_object* v_c_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_){
_start:
{
lean_object* v___x_961_; 
v___x_961_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg(v_upperBound_948_, v_xs_949_, v_next_950_, v_a_953_, v_b_954_, v___y_956_, v___y_957_, v___y_958_, v___y_959_);
return v___x_961_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___boxed(lean_object* v_upperBound_962_, lean_object* v_xs_963_, lean_object* v_next_964_, lean_object* v_inst_965_, lean_object* v_R_966_, lean_object* v_a_967_, lean_object* v_b_968_, lean_object* v_c_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_){
_start:
{
lean_object* v_res_975_; 
v_res_975_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1(v_upperBound_962_, v_xs_963_, v_next_964_, v_inst_965_, v_R_966_, v_a_967_, v_b_968_, v_c_969_, v___y_970_, v___y_971_, v___y_972_, v___y_973_);
lean_dec(v___y_973_);
lean_dec_ref(v___y_972_);
lean_dec(v___y_971_);
lean_dec_ref(v___y_970_);
lean_dec(v_next_964_);
lean_dec_ref(v_xs_963_);
lean_dec(v_upperBound_962_);
return v_res_975_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2(lean_object* v_upperBound_976_, lean_object* v___x_977_, lean_object* v_xs_978_, lean_object* v_inst_979_, lean_object* v_R_980_, lean_object* v_a_981_, lean_object* v_b_982_, lean_object* v_c_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_){
_start:
{
lean_object* v___x_989_; 
v___x_989_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg(v_upperBound_976_, v___x_977_, v_xs_978_, v_a_981_, v_b_982_, v___y_984_, v___y_985_, v___y_986_, v___y_987_);
return v___x_989_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___boxed(lean_object* v_upperBound_990_, lean_object* v___x_991_, lean_object* v_xs_992_, lean_object* v_inst_993_, lean_object* v_R_994_, lean_object* v_a_995_, lean_object* v_b_996_, lean_object* v_c_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_){
_start:
{
lean_object* v_res_1003_; 
v_res_1003_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2(v_upperBound_990_, v___x_991_, v_xs_992_, v_inst_993_, v_R_994_, v_a_995_, v_b_996_, v_c_997_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_);
lean_dec(v___y_1001_);
lean_dec_ref(v___y_1000_);
lean_dec(v___y_999_);
lean_dec_ref(v___y_998_);
lean_dec_ref(v_xs_992_);
lean_dec(v___x_991_);
lean_dec(v_upperBound_990_);
return v_res_1003_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6(lean_object* v_msg_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_){
_start:
{
lean_object* v___f_1011_; lean_object* v___x_24397__overap_1012_; lean_object* v___x_1013_; 
v___f_1011_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_24397__overap_1012_ = lean_panic_fn_borrowed(v___f_1011_, v_msg_1005_);
lean_inc(v___y_1009_);
lean_inc_ref(v___y_1008_);
lean_inc(v___y_1007_);
lean_inc_ref(v___y_1006_);
v___x_1013_ = lean_apply_5(v___x_24397__overap_1012_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_, lean_box(0));
return v___x_1013_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___boxed(lean_object* v_msg_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_){
_start:
{
lean_object* v_res_1020_; 
v_res_1020_ = l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6(v_msg_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
lean_dec(v___y_1018_);
lean_dec_ref(v___y_1017_);
lean_dec(v___y_1016_);
lean_dec_ref(v___y_1015_);
return v_res_1020_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__0(lean_object* v_e_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_){
_start:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; 
v___x_1027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1027_, 0, v_e_1021_);
v___x_1028_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1028_, 0, v___x_1027_);
return v___x_1028_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__0___boxed(lean_object* v_e_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_){
_start:
{
lean_object* v_res_1035_; 
v_res_1035_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__0(v_e_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_);
lean_dec(v___y_1033_);
lean_dec_ref(v___y_1032_);
lean_dec(v___y_1031_);
lean_dec_ref(v___y_1030_);
return v_res_1035_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0(lean_object* v_00_u03b1_1036_, lean_object* v_x_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1043_ = lean_apply_1(v_x_1037_, lean_box(0));
v___x_1044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1044_, 0, v___x_1043_);
return v___x_1044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0___boxed(lean_object* v_00_u03b1_1045_, lean_object* v_x_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_){
_start:
{
lean_object* v_res_1052_; 
v_res_1052_ = l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0(v_00_u03b1_1045_, v_x_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_);
lean_dec(v___y_1050_);
lean_dec_ref(v___y_1049_);
lean_dec(v___y_1048_);
lean_dec_ref(v___y_1047_);
return v_res_1052_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg(lean_object* v_a_1053_, lean_object* v_x_1054_){
_start:
{
if (!lean_is_scalar(v_x_1054_))
{
lean_object* v_key_1056_; lean_object* v_value_1057_; lean_object* v_tail_1058_; uint8_t v___x_1059_; 
v_key_1056_ = lean_ctor_get(v_x_1054_, 0);
v_value_1057_ = lean_ctor_get(v_x_1054_, 1);
v_tail_1058_ = lean_ctor_get(v_x_1054_, 2);
v___x_1059_ = l_Lean_ExprStructEq_beq(v_key_1056_, v_a_1053_);
if (v___x_1059_ == 0)
{
v_x_1054_ = v_tail_1058_;
goto _start;
}
else
{
lean_object* v___x_1061_; 
lean_inc(v_value_1057_);
v___x_1061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1061_, 0, v_value_1057_);
return v___x_1061_;
}
}
else
{
lean_object* v___x_1055_; 
v___x_1055_ = lean_box(0);
return v___x_1055_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg___boxed(lean_object* v_a_1062_, lean_object* v_x_1063_){
_start:
{
lean_object* v_res_1064_; 
v_res_1064_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg(v_a_1062_, v_x_1063_);
lean_dec(v_x_1063_);
lean_dec_ref(v_a_1062_);
return v_res_1064_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg(lean_object* v_m_1065_, lean_object* v_a_1066_){
_start:
{
lean_object* v_buckets_1067_; lean_object* v___x_1068_; uint64_t v___x_1069_; uint64_t v___x_1070_; uint64_t v___x_1071_; uint64_t v_fold_1072_; uint64_t v___x_1073_; uint64_t v___x_1074_; uint64_t v___x_1075_; size_t v___x_1076_; size_t v___x_1077_; size_t v___x_1078_; size_t v___x_1079_; size_t v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; 
v_buckets_1067_ = lean_ctor_get(v_m_1065_, 1);
v___x_1068_ = lean_array_get_size(v_buckets_1067_);
v___x_1069_ = l_Lean_ExprStructEq_hash(v_a_1066_);
v___x_1070_ = 32ULL;
v___x_1071_ = lean_uint64_shift_right(v___x_1069_, v___x_1070_);
v_fold_1072_ = lean_uint64_xor(v___x_1069_, v___x_1071_);
v___x_1073_ = 16ULL;
v___x_1074_ = lean_uint64_shift_right(v_fold_1072_, v___x_1073_);
v___x_1075_ = lean_uint64_xor(v_fold_1072_, v___x_1074_);
v___x_1076_ = lean_uint64_to_usize(v___x_1075_);
v___x_1077_ = lean_usize_of_nat(v___x_1068_);
v___x_1078_ = ((size_t)1ULL);
v___x_1079_ = lean_usize_sub(v___x_1077_, v___x_1078_);
v___x_1080_ = lean_usize_land(v___x_1076_, v___x_1079_);
v___x_1081_ = lean_array_uget_borrowed(v_buckets_1067_, v___x_1080_);
v___x_1082_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg(v_a_1066_, v___x_1081_);
return v___x_1082_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg___boxed(lean_object* v_m_1083_, lean_object* v_a_1084_){
_start:
{
lean_object* v_res_1085_; 
v_res_1085_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg(v_m_1083_, v_a_1084_);
lean_dec_ref(v_a_1084_);
lean_dec_ref(v_m_1083_);
return v_res_1085_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__3(void){
_start:
{
lean_object* v___x_1091_; lean_object* v___x_1092_; 
v___x_1091_ = l_Lean_maxRecDepthErrorMessage;
v___x_1092_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1092_, 0, v___x_1091_);
return v___x_1092_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__4(void){
_start:
{
lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1093_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__3);
v___x_1094_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1093_);
return v___x_1094_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__5(void){
_start:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; 
v___x_1095_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__4);
v___x_1096_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__2));
v___x_1097_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1097_, 0, v___x_1096_);
lean_ctor_set(v___x_1097_, 1, v___x_1095_);
return v___x_1097_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg(lean_object* v_ref_1098_){
_start:
{
lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; 
v___x_1100_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__5);
v___x_1101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1101_, 0, v_ref_1098_);
lean_ctor_set(v___x_1101_, 1, v___x_1100_);
v___x_1102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1102_, 0, v___x_1101_);
return v___x_1102_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___boxed(lean_object* v_ref_1103_, lean_object* v___y_1104_){
_start:
{
lean_object* v_res_1105_; 
v_res_1105_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg(v_ref_1103_);
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg(lean_object* v_x_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_){
_start:
{
lean_object* v___y_1114_; lean_object* v_toCold_1123_; lean_object* v_currRecDepth_1124_; lean_object* v_ref_1125_; uint16_t v_optionFlags_1126_; uint8_t v_suppressElabErrors_1127_; uint8_t v_checkDeprecated_1128_; uint8_t v_isRecordingDeps_1129_; lean_object* v_maxRecDepth_1135_; lean_object* v___x_1136_; uint8_t v___x_1137_; 
v_toCold_1123_ = lean_ctor_get(v___y_1110_, 0);
v_currRecDepth_1124_ = lean_ctor_get(v___y_1110_, 1);
v_ref_1125_ = lean_ctor_get(v___y_1110_, 2);
v_optionFlags_1126_ = lean_ctor_get_uint16(v___y_1110_, sizeof(void*)*3);
v_suppressElabErrors_1127_ = lean_ctor_get_uint8(v___y_1110_, sizeof(void*)*3 + 2);
v_checkDeprecated_1128_ = lean_ctor_get_uint8(v___y_1110_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1129_ = lean_ctor_get_uint8(v___y_1110_, sizeof(void*)*3 + 4);
v_maxRecDepth_1135_ = lean_ctor_get(v_toCold_1123_, 3);
v___x_1136_ = lean_unsigned_to_nat(0u);
v___x_1137_ = lean_nat_dec_eq(v_maxRecDepth_1135_, v___x_1136_);
if (v___x_1137_ == 0)
{
uint8_t v___x_1138_; 
v___x_1138_ = lean_nat_dec_eq(v_currRecDepth_1124_, v_maxRecDepth_1135_);
if (v___x_1138_ == 0)
{
goto v___jp_1130_;
}
else
{
lean_object* v___x_1139_; 
lean_dec_ref(v_x_1106_);
lean_inc(v_ref_1125_);
v___x_1139_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg(v_ref_1125_);
v___y_1114_ = v___x_1139_;
goto v___jp_1113_;
}
}
else
{
goto v___jp_1130_;
}
v___jp_1113_:
{
if (lean_ptr_tag(v___y_1114_) == 0)
{
return v___y_1114_;
}
else
{
lean_object* v_a_1115_; lean_object* v___x_1117_; uint8_t v_isShared_1118_; uint8_t v_isSharedCheck_1122_; 
v_a_1115_ = lean_ctor_get(v___y_1114_, 0);
v_isSharedCheck_1122_ = !lean_is_exclusive(v___y_1114_);
if (v_isSharedCheck_1122_ == 0)
{
v___x_1117_ = v___y_1114_;
v_isShared_1118_ = v_isSharedCheck_1122_;
goto v_resetjp_1116_;
}
else
{
lean_inc(v_a_1115_);
lean_dec(v___y_1114_);
v___x_1117_ = lean_box(0);
v_isShared_1118_ = v_isSharedCheck_1122_;
goto v_resetjp_1116_;
}
v_resetjp_1116_:
{
lean_object* v___x_1120_; 
if (v_isShared_1118_ == 0)
{
v___x_1120_ = v___x_1117_;
goto v_reusejp_1119_;
}
else
{
lean_object* v_reuseFailAlloc_1121_; 
v_reuseFailAlloc_1121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1121_, 0, v_a_1115_);
v___x_1120_ = v_reuseFailAlloc_1121_;
goto v_reusejp_1119_;
}
v_reusejp_1119_:
{
return v___x_1120_;
}
}
}
}
v___jp_1130_:
{
lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; 
v___x_1131_ = lean_unsigned_to_nat(1u);
v___x_1132_ = lean_nat_add(v_currRecDepth_1124_, v___x_1131_);
lean_inc(v_ref_1125_);
lean_inc_ref(v_toCold_1123_);
v___x_1133_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1133_, 0, v_toCold_1123_);
lean_ctor_set(v___x_1133_, 1, v___x_1132_);
lean_ctor_set(v___x_1133_, 2, v_ref_1125_);
lean_ctor_set_uint16(v___x_1133_, sizeof(void*)*3, v_optionFlags_1126_);
lean_ctor_set_uint8(v___x_1133_, sizeof(void*)*3 + 2, v_suppressElabErrors_1127_);
lean_ctor_set_uint8(v___x_1133_, sizeof(void*)*3 + 3, v_checkDeprecated_1128_);
lean_ctor_set_uint8(v___x_1133_, sizeof(void*)*3 + 4, v_isRecordingDeps_1129_);
lean_inc(v___y_1111_);
lean_inc(v___y_1109_);
lean_inc_ref(v___y_1108_);
lean_inc(v___y_1107_);
v___x_1134_ = lean_apply_6(v_x_1106_, v___y_1107_, v___y_1108_, v___y_1109_, v___x_1133_, v___y_1111_, lean_box(0));
v___y_1114_ = v___x_1134_;
goto v___jp_1113_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg___boxed(lean_object* v_x_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_){
_start:
{
lean_object* v_res_1147_; 
v_res_1147_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg(v_x_1140_, v___y_1141_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_);
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec(v___y_1141_);
return v_res_1147_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0(lean_object* v_00_u03b1_1148_, lean_object* v_x_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_){
_start:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1155_ = lean_apply_1(v_x_1149_, lean_box(0));
v___x_1156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1155_);
return v___x_1156_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0___boxed(lean_object* v_00_u03b1_1157_, lean_object* v_x_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_){
_start:
{
lean_object* v_res_1164_; 
v_res_1164_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0(v_00_u03b1_1157_, v_x_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_);
lean_dec(v___y_1162_);
lean_dec_ref(v___y_1161_);
lean_dec(v___y_1160_);
lean_dec_ref(v___y_1159_);
return v_res_1164_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25_spec__26___redArg(lean_object* v_x_1165_, lean_object* v_x_1166_){
_start:
{
if (!lean_is_scalar(v_x_1166_))
{
lean_object* v_key_1167_; lean_object* v_value_1168_; lean_object* v_tail_1169_; lean_object* v___x_1171_; uint8_t v_isShared_1172_; uint8_t v_isSharedCheck_1192_; 
v_key_1167_ = lean_ctor_get(v_x_1166_, 0);
v_value_1168_ = lean_ctor_get(v_x_1166_, 1);
v_tail_1169_ = lean_ctor_get(v_x_1166_, 2);
v_isSharedCheck_1192_ = !lean_is_exclusive(v_x_1166_);
if (v_isSharedCheck_1192_ == 0)
{
v___x_1171_ = v_x_1166_;
v_isShared_1172_ = v_isSharedCheck_1192_;
goto v_resetjp_1170_;
}
else
{
lean_inc(v_tail_1169_);
lean_inc(v_value_1168_);
lean_inc(v_key_1167_);
lean_dec(v_x_1166_);
v___x_1171_ = lean_box(0);
v_isShared_1172_ = v_isSharedCheck_1192_;
goto v_resetjp_1170_;
}
v_resetjp_1170_:
{
lean_object* v___x_1173_; uint64_t v___x_1174_; uint64_t v___x_1175_; uint64_t v___x_1176_; uint64_t v_fold_1177_; uint64_t v___x_1178_; uint64_t v___x_1179_; uint64_t v___x_1180_; size_t v___x_1181_; size_t v___x_1182_; size_t v___x_1183_; size_t v___x_1184_; size_t v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1188_; 
v___x_1173_ = lean_array_get_size(v_x_1165_);
v___x_1174_ = l_Lean_ExprStructEq_hash(v_key_1167_);
v___x_1175_ = 32ULL;
v___x_1176_ = lean_uint64_shift_right(v___x_1174_, v___x_1175_);
v_fold_1177_ = lean_uint64_xor(v___x_1174_, v___x_1176_);
v___x_1178_ = 16ULL;
v___x_1179_ = lean_uint64_shift_right(v_fold_1177_, v___x_1178_);
v___x_1180_ = lean_uint64_xor(v_fold_1177_, v___x_1179_);
v___x_1181_ = lean_uint64_to_usize(v___x_1180_);
v___x_1182_ = lean_usize_of_nat(v___x_1173_);
v___x_1183_ = ((size_t)1ULL);
v___x_1184_ = lean_usize_sub(v___x_1182_, v___x_1183_);
v___x_1185_ = lean_usize_land(v___x_1181_, v___x_1184_);
v___x_1186_ = lean_array_uget_borrowed(v_x_1165_, v___x_1185_);
lean_inc(v___x_1186_);
if (v_isShared_1172_ == 0)
{
lean_ctor_set(v___x_1171_, 2, v___x_1186_);
v___x_1188_ = v___x_1171_;
goto v_reusejp_1187_;
}
else
{
lean_object* v_reuseFailAlloc_1191_; 
v_reuseFailAlloc_1191_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1191_, 0, v_key_1167_);
lean_ctor_set(v_reuseFailAlloc_1191_, 1, v_value_1168_);
lean_ctor_set(v_reuseFailAlloc_1191_, 2, v___x_1186_);
v___x_1188_ = v_reuseFailAlloc_1191_;
goto v_reusejp_1187_;
}
v_reusejp_1187_:
{
lean_object* v___x_1189_; 
v___x_1189_ = lean_array_uset(v_x_1165_, v___x_1185_, v___x_1188_);
v_x_1165_ = v___x_1189_;
v_x_1166_ = v_tail_1169_;
goto _start;
}
}
}
else
{
return v_x_1165_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25___redArg(lean_object* v_i_1193_, lean_object* v_source_1194_, lean_object* v_target_1195_){
_start:
{
lean_object* v___x_1196_; uint8_t v___x_1197_; 
v___x_1196_ = lean_array_get_size(v_source_1194_);
v___x_1197_ = lean_nat_dec_lt(v_i_1193_, v___x_1196_);
if (v___x_1197_ == 0)
{
lean_dec_ref(v_source_1194_);
lean_dec(v_i_1193_);
return v_target_1195_;
}
else
{
lean_object* v_xs_1198_; lean_object* v_es_1199_; lean_object* v___x_1200_; lean_object* v_source_1201_; lean_object* v_target_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; 
v_xs_1198_ = lean_ensure_exclusive_array(v_source_1194_);
v_es_1199_ = lean_array_fget_borrowed(v_xs_1198_, v_i_1193_);
v___x_1200_ = lean_box(0);
v_source_1201_ = lean_array_fset_exclusive_no_dec(v_xs_1198_, v_i_1193_, v___x_1200_);
v_target_1202_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25_spec__26___redArg(v_target_1195_, v_es_1199_);
v___x_1203_ = lean_unsigned_to_nat(1u);
v___x_1204_ = lean_nat_add(v_i_1193_, v___x_1203_);
lean_dec(v_i_1193_);
v_i_1193_ = v___x_1204_;
v_source_1194_ = v_source_1201_;
v_target_1195_ = v_target_1202_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24___redArg(lean_object* v_data_1206_){
_start:
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v_nbuckets_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; 
v___x_1207_ = lean_array_get_size(v_data_1206_);
v___x_1208_ = lean_unsigned_to_nat(2u);
v_nbuckets_1209_ = lean_nat_mul(v___x_1207_, v___x_1208_);
v___x_1210_ = lean_unsigned_to_nat(0u);
v___x_1211_ = lean_box(0);
v___x_1212_ = lean_mk_array(v_nbuckets_1209_, v___x_1211_);
v___x_1213_ = lean_array_propagate_mark(v_data_1206_, v___x_1212_);
v___x_1214_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25___redArg(v___x_1210_, v_data_1206_, v___x_1213_);
return v___x_1214_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg(lean_object* v_a_1215_, lean_object* v_x_1216_){
_start:
{
if (!lean_is_scalar(v_x_1216_))
{
lean_object* v_key_1218_; lean_object* v_tail_1219_; uint8_t v___x_1220_; 
v_key_1218_ = lean_ctor_get(v_x_1216_, 0);
v_tail_1219_ = lean_ctor_get(v_x_1216_, 2);
v___x_1220_ = l_Lean_ExprStructEq_beq(v_key_1218_, v_a_1215_);
if (v___x_1220_ == 0)
{
v_x_1216_ = v_tail_1219_;
goto _start;
}
else
{
return v___x_1220_;
}
}
else
{
uint8_t v___x_1217_; 
v___x_1217_ = 0;
return v___x_1217_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg___boxed(lean_object* v_a_1222_, lean_object* v_x_1223_){
_start:
{
uint8_t v_res_1224_; lean_object* v_r_1225_; 
v_res_1224_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg(v_a_1222_, v_x_1223_);
lean_dec(v_x_1223_);
lean_dec_ref(v_a_1222_);
v_r_1225_ = lean_box(v_res_1224_);
return v_r_1225_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25___redArg(lean_object* v_a_1226_, lean_object* v_b_1227_, lean_object* v_x_1228_){
_start:
{
if (!lean_is_scalar(v_x_1228_))
{
lean_object* v_key_1229_; lean_object* v_value_1230_; lean_object* v_tail_1231_; lean_object* v___x_1233_; uint8_t v_isShared_1234_; uint8_t v_isSharedCheck_1243_; 
v_key_1229_ = lean_ctor_get(v_x_1228_, 0);
v_value_1230_ = lean_ctor_get(v_x_1228_, 1);
v_tail_1231_ = lean_ctor_get(v_x_1228_, 2);
v_isSharedCheck_1243_ = !lean_is_exclusive(v_x_1228_);
if (v_isSharedCheck_1243_ == 0)
{
v___x_1233_ = v_x_1228_;
v_isShared_1234_ = v_isSharedCheck_1243_;
goto v_resetjp_1232_;
}
else
{
lean_inc(v_tail_1231_);
lean_inc(v_value_1230_);
lean_inc(v_key_1229_);
lean_dec(v_x_1228_);
v___x_1233_ = lean_box(0);
v_isShared_1234_ = v_isSharedCheck_1243_;
goto v_resetjp_1232_;
}
v_resetjp_1232_:
{
uint8_t v___x_1235_; 
v___x_1235_ = l_Lean_ExprStructEq_beq(v_key_1229_, v_a_1226_);
if (v___x_1235_ == 0)
{
lean_object* v___x_1236_; lean_object* v___x_1238_; 
v___x_1236_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25___redArg(v_a_1226_, v_b_1227_, v_tail_1231_);
if (v_isShared_1234_ == 0)
{
lean_ctor_set(v___x_1233_, 2, v___x_1236_);
v___x_1238_ = v___x_1233_;
goto v_reusejp_1237_;
}
else
{
lean_object* v_reuseFailAlloc_1239_; 
v_reuseFailAlloc_1239_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1239_, 0, v_key_1229_);
lean_ctor_set(v_reuseFailAlloc_1239_, 1, v_value_1230_);
lean_ctor_set(v_reuseFailAlloc_1239_, 2, v___x_1236_);
v___x_1238_ = v_reuseFailAlloc_1239_;
goto v_reusejp_1237_;
}
v_reusejp_1237_:
{
return v___x_1238_;
}
}
else
{
lean_object* v___x_1241_; 
lean_dec(v_value_1230_);
lean_dec(v_key_1229_);
if (v_isShared_1234_ == 0)
{
lean_ctor_set(v___x_1233_, 1, v_b_1227_);
lean_ctor_set(v___x_1233_, 0, v_a_1226_);
v___x_1241_ = v___x_1233_;
goto v_reusejp_1240_;
}
else
{
lean_object* v_reuseFailAlloc_1242_; 
v_reuseFailAlloc_1242_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1242_, 0, v_a_1226_);
lean_ctor_set(v_reuseFailAlloc_1242_, 1, v_b_1227_);
lean_ctor_set(v_reuseFailAlloc_1242_, 2, v_tail_1231_);
v___x_1241_ = v_reuseFailAlloc_1242_;
goto v_reusejp_1240_;
}
v_reusejp_1240_:
{
return v___x_1241_;
}
}
}
}
else
{
lean_dec(v_b_1227_);
lean_dec_ref(v_a_1226_);
return v_x_1228_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17___redArg(lean_object* v_m_1244_, lean_object* v_a_1245_, lean_object* v_b_1246_){
_start:
{
lean_object* v_size_1247_; lean_object* v_buckets_1248_; lean_object* v___x_1250_; uint8_t v_isShared_1251_; uint8_t v_isSharedCheck_1291_; 
v_size_1247_ = lean_ctor_get(v_m_1244_, 0);
v_buckets_1248_ = lean_ctor_get(v_m_1244_, 1);
v_isSharedCheck_1291_ = !lean_is_exclusive(v_m_1244_);
if (v_isSharedCheck_1291_ == 0)
{
v___x_1250_ = v_m_1244_;
v_isShared_1251_ = v_isSharedCheck_1291_;
goto v_resetjp_1249_;
}
else
{
lean_inc(v_buckets_1248_);
lean_inc(v_size_1247_);
lean_dec(v_m_1244_);
v___x_1250_ = lean_box(0);
v_isShared_1251_ = v_isSharedCheck_1291_;
goto v_resetjp_1249_;
}
v_resetjp_1249_:
{
lean_object* v___x_1252_; uint64_t v___x_1253_; uint64_t v___x_1254_; uint64_t v___x_1255_; uint64_t v_fold_1256_; uint64_t v___x_1257_; uint64_t v___x_1258_; uint64_t v___x_1259_; size_t v___x_1260_; size_t v___x_1261_; size_t v___x_1262_; size_t v___x_1263_; size_t v___x_1264_; lean_object* v_bkt_1265_; uint8_t v___x_1266_; 
v___x_1252_ = lean_array_get_size(v_buckets_1248_);
v___x_1253_ = l_Lean_ExprStructEq_hash(v_a_1245_);
v___x_1254_ = 32ULL;
v___x_1255_ = lean_uint64_shift_right(v___x_1253_, v___x_1254_);
v_fold_1256_ = lean_uint64_xor(v___x_1253_, v___x_1255_);
v___x_1257_ = 16ULL;
v___x_1258_ = lean_uint64_shift_right(v_fold_1256_, v___x_1257_);
v___x_1259_ = lean_uint64_xor(v_fold_1256_, v___x_1258_);
v___x_1260_ = lean_uint64_to_usize(v___x_1259_);
v___x_1261_ = lean_usize_of_nat(v___x_1252_);
v___x_1262_ = ((size_t)1ULL);
v___x_1263_ = lean_usize_sub(v___x_1261_, v___x_1262_);
v___x_1264_ = lean_usize_land(v___x_1260_, v___x_1263_);
v_bkt_1265_ = lean_array_uget_borrowed(v_buckets_1248_, v___x_1264_);
v___x_1266_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg(v_a_1245_, v_bkt_1265_);
if (v___x_1266_ == 0)
{
lean_object* v___x_1267_; lean_object* v_size_x27_1268_; lean_object* v___x_1269_; lean_object* v_buckets_x27_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; uint8_t v___x_1276_; 
v___x_1267_ = lean_unsigned_to_nat(1u);
v_size_x27_1268_ = lean_nat_add(v_size_1247_, v___x_1267_);
lean_dec(v_size_1247_);
lean_inc(v_bkt_1265_);
v___x_1269_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1269_, 0, v_a_1245_);
lean_ctor_set(v___x_1269_, 1, v_b_1246_);
lean_ctor_set(v___x_1269_, 2, v_bkt_1265_);
v_buckets_x27_1270_ = lean_array_uset(v_buckets_1248_, v___x_1264_, v___x_1269_);
v___x_1271_ = lean_unsigned_to_nat(4u);
v___x_1272_ = lean_nat_mul(v_size_x27_1268_, v___x_1271_);
v___x_1273_ = lean_unsigned_to_nat(3u);
v___x_1274_ = lean_nat_div(v___x_1272_, v___x_1273_);
lean_dec(v___x_1272_);
v___x_1275_ = lean_array_get_size(v_buckets_x27_1270_);
v___x_1276_ = lean_nat_dec_le(v___x_1274_, v___x_1275_);
lean_dec(v___x_1274_);
if (v___x_1276_ == 0)
{
lean_object* v_val_1277_; lean_object* v___x_1279_; 
v_val_1277_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24___redArg(v_buckets_x27_1270_);
if (v_isShared_1251_ == 0)
{
lean_ctor_set(v___x_1250_, 1, v_val_1277_);
lean_ctor_set(v___x_1250_, 0, v_size_x27_1268_);
v___x_1279_ = v___x_1250_;
goto v_reusejp_1278_;
}
else
{
lean_object* v_reuseFailAlloc_1280_; 
v_reuseFailAlloc_1280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1280_, 0, v_size_x27_1268_);
lean_ctor_set(v_reuseFailAlloc_1280_, 1, v_val_1277_);
v___x_1279_ = v_reuseFailAlloc_1280_;
goto v_reusejp_1278_;
}
v_reusejp_1278_:
{
return v___x_1279_;
}
}
else
{
lean_object* v___x_1282_; 
if (v_isShared_1251_ == 0)
{
lean_ctor_set(v___x_1250_, 1, v_buckets_x27_1270_);
lean_ctor_set(v___x_1250_, 0, v_size_x27_1268_);
v___x_1282_ = v___x_1250_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1283_; 
v_reuseFailAlloc_1283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1283_, 0, v_size_x27_1268_);
lean_ctor_set(v_reuseFailAlloc_1283_, 1, v_buckets_x27_1270_);
v___x_1282_ = v_reuseFailAlloc_1283_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
return v___x_1282_;
}
}
}
else
{
lean_object* v___x_1284_; lean_object* v_buckets_x27_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1289_; 
lean_inc(v_bkt_1265_);
v___x_1284_ = lean_box(0);
v_buckets_x27_1285_ = lean_array_uset(v_buckets_1248_, v___x_1264_, v___x_1284_);
v___x_1286_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25___redArg(v_a_1245_, v_b_1246_, v_bkt_1265_);
v___x_1287_ = lean_array_uset(v_buckets_x27_1285_, v___x_1264_, v___x_1286_);
if (v_isShared_1251_ == 0)
{
lean_ctor_set(v___x_1250_, 1, v___x_1287_);
v___x_1289_ = v___x_1250_;
goto v_reusejp_1288_;
}
else
{
lean_object* v_reuseFailAlloc_1290_; 
v_reuseFailAlloc_1290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1290_, 0, v_size_1247_);
lean_ctor_set(v_reuseFailAlloc_1290_, 1, v___x_1287_);
v___x_1289_ = v_reuseFailAlloc_1290_;
goto v_reusejp_1288_;
}
v_reusejp_1288_:
{
return v___x_1289_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__2(lean_object* v_a_1292_, lean_object* v_e_1293_, lean_object* v_a_1294_){
_start:
{
lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; 
v___x_1296_ = lean_st_ref_take(v_a_1292_);
v___x_1297_ = lean_box(0);
v___x_1298_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17___redArg(v___x_1296_, v_e_1293_, v_a_1294_);
v___x_1299_ = lean_st_ref_put(v_a_1292_, v___x_1298_);
return v___x_1297_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__2___boxed(lean_object* v_a_1300_, lean_object* v_e_1301_, lean_object* v_a_1302_, lean_object* v___y_1303_){
_start:
{
lean_object* v_res_1304_; 
v_res_1304_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__2(v_a_1300_, v_e_1301_, v_a_1302_);
lean_dec(v_a_1300_);
return v_res_1304_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__2(lean_object* v___x_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_){
_start:
{
lean_object* v___x_1311_; 
v___x_1311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1311_, 0, v___x_1305_);
return v___x_1311_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__2___boxed(lean_object* v___x_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_){
_start:
{
lean_object* v_res_1318_; 
v_res_1318_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__2(v___x_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_);
lean_dec(v___y_1316_);
lean_dec_ref(v___y_1315_);
lean_dec(v___y_1314_);
lean_dec_ref(v___y_1313_);
return v_res_1318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0(lean_object* v_k_1319_, lean_object* v___y_1320_, lean_object* v_b_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_){
_start:
{
lean_object* v___x_1327_; 
lean_inc(v___y_1325_);
lean_inc_ref(v___y_1324_);
lean_inc(v___y_1323_);
lean_inc_ref(v___y_1322_);
lean_inc(v___y_1320_);
v___x_1327_ = lean_apply_7(v_k_1319_, v_b_1321_, v___y_1320_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_, lean_box(0));
return v___x_1327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0___boxed(lean_object* v_k_1328_, lean_object* v___y_1329_, lean_object* v_b_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_){
_start:
{
lean_object* v_res_1336_; 
v_res_1336_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0(v_k_1328_, v___y_1329_, v_b_1330_, v___y_1331_, v___y_1332_, v___y_1333_, v___y_1334_);
lean_dec(v___y_1334_);
lean_dec_ref(v___y_1333_);
lean_dec(v___y_1332_);
lean_dec_ref(v___y_1331_);
lean_dec(v___y_1329_);
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(lean_object* v_name_1337_, uint8_t v_bi_1338_, lean_object* v_type_1339_, lean_object* v_k_1340_, uint8_t v_kind_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_){
_start:
{
lean_object* v___f_1348_; lean_object* v___x_1349_; 
lean_inc(v___y_1342_);
v___f_1348_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1348_, 0, v_k_1340_);
lean_closure_set(v___f_1348_, 1, v___y_1342_);
v___x_1349_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1337_, v_bi_1338_, v_type_1339_, v___f_1348_, v_kind_1341_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_);
if (lean_ptr_tag(v___x_1349_) == 0)
{
return v___x_1349_;
}
else
{
lean_object* v_a_1350_; lean_object* v___x_1352_; uint8_t v_isShared_1353_; uint8_t v_isSharedCheck_1357_; 
v_a_1350_ = lean_ctor_get(v___x_1349_, 0);
v_isSharedCheck_1357_ = !lean_is_exclusive(v___x_1349_);
if (v_isSharedCheck_1357_ == 0)
{
v___x_1352_ = v___x_1349_;
v_isShared_1353_ = v_isSharedCheck_1357_;
goto v_resetjp_1351_;
}
else
{
lean_inc(v_a_1350_);
lean_dec(v___x_1349_);
v___x_1352_ = lean_box(0);
v_isShared_1353_ = v_isSharedCheck_1357_;
goto v_resetjp_1351_;
}
v_resetjp_1351_:
{
lean_object* v___x_1355_; 
if (v_isShared_1353_ == 0)
{
v___x_1355_ = v___x_1352_;
goto v_reusejp_1354_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v_a_1350_);
v___x_1355_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1354_;
}
v_reusejp_1354_:
{
return v___x_1355_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___boxed(lean_object* v_name_1358_, lean_object* v_bi_1359_, lean_object* v_type_1360_, lean_object* v_k_1361_, lean_object* v_kind_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
uint8_t v_bi_boxed_1369_; uint8_t v_kind_boxed_1370_; lean_object* v_res_1371_; 
v_bi_boxed_1369_ = lean_unbox(v_bi_1359_);
v_kind_boxed_1370_ = lean_unbox(v_kind_1362_);
v_res_1371_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(v_name_1358_, v_bi_boxed_1369_, v_type_1360_, v_k_1361_, v_kind_boxed_1370_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_);
lean_dec(v___y_1367_);
lean_dec_ref(v___y_1366_);
lean_dec(v___y_1365_);
lean_dec_ref(v___y_1364_);
lean_dec(v___y_1363_);
return v_res_1371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg(lean_object* v_name_1372_, lean_object* v_type_1373_, lean_object* v_val_1374_, lean_object* v_k_1375_, uint8_t v_nondep_1376_, uint8_t v_kind_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_){
_start:
{
lean_object* v___f_1384_; lean_object* v___x_1385_; 
lean_inc(v___y_1378_);
v___f_1384_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1384_, 0, v_k_1375_);
lean_closure_set(v___f_1384_, 1, v___y_1378_);
v___x_1385_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_1372_, v_type_1373_, v_val_1374_, v___f_1384_, v_nondep_1376_, v_kind_1377_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_);
if (lean_ptr_tag(v___x_1385_) == 0)
{
return v___x_1385_;
}
else
{
lean_object* v_a_1386_; lean_object* v___x_1388_; uint8_t v_isShared_1389_; uint8_t v_isSharedCheck_1393_; 
v_a_1386_ = lean_ctor_get(v___x_1385_, 0);
v_isSharedCheck_1393_ = !lean_is_exclusive(v___x_1385_);
if (v_isSharedCheck_1393_ == 0)
{
v___x_1388_ = v___x_1385_;
v_isShared_1389_ = v_isSharedCheck_1393_;
goto v_resetjp_1387_;
}
else
{
lean_inc(v_a_1386_);
lean_dec(v___x_1385_);
v___x_1388_ = lean_box(0);
v_isShared_1389_ = v_isSharedCheck_1393_;
goto v_resetjp_1387_;
}
v_resetjp_1387_:
{
lean_object* v___x_1391_; 
if (v_isShared_1389_ == 0)
{
v___x_1391_ = v___x_1388_;
goto v_reusejp_1390_;
}
else
{
lean_object* v_reuseFailAlloc_1392_; 
v_reuseFailAlloc_1392_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1392_, 0, v_a_1386_);
v___x_1391_ = v_reuseFailAlloc_1392_;
goto v_reusejp_1390_;
}
v_reusejp_1390_:
{
return v___x_1391_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg___boxed(lean_object* v_name_1394_, lean_object* v_type_1395_, lean_object* v_val_1396_, lean_object* v_k_1397_, lean_object* v_nondep_1398_, lean_object* v_kind_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_){
_start:
{
uint8_t v_nondep_boxed_1406_; uint8_t v_kind_boxed_1407_; lean_object* v_res_1408_; 
v_nondep_boxed_1406_ = lean_unbox(v_nondep_1398_);
v_kind_boxed_1407_ = lean_unbox(v_kind_1399_);
v_res_1408_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg(v_name_1394_, v_type_1395_, v_val_1396_, v_k_1397_, v_nondep_boxed_1406_, v_kind_boxed_1407_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_);
lean_dec(v___y_1404_);
lean_dec_ref(v___y_1403_);
lean_dec(v___y_1402_);
lean_dec_ref(v___y_1401_);
lean_dec(v___y_1400_);
return v_res_1408_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___lam__0___boxed(lean_object* v_fvars_1409_, lean_object* v_pre_1410_, lean_object* v_post_1411_, lean_object* v_usedLetOnly_1412_, lean_object* v_skipConstInApp_1413_, lean_object* v_skipInstances_1414_, lean_object* v_body_1415_, lean_object* v_x_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_){
_start:
{
uint8_t v_usedLetOnly_boxed_1423_; uint8_t v_skipConstInApp_boxed_1424_; uint8_t v_skipInstances_boxed_1425_; lean_object* v_res_1426_; 
v_usedLetOnly_boxed_1423_ = lean_unbox(v_usedLetOnly_1412_);
v_skipConstInApp_boxed_1424_ = lean_unbox(v_skipConstInApp_1413_);
v_skipInstances_boxed_1425_ = lean_unbox(v_skipInstances_1414_);
v_res_1426_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___lam__0(v_fvars_1409_, v_pre_1410_, v_post_1411_, v_usedLetOnly_boxed_1423_, v_skipConstInApp_boxed_1424_, v_skipInstances_boxed_1425_, v_body_1415_, v_x_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_);
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
lean_dec(v___y_1419_);
lean_dec_ref(v___y_1418_);
lean_dec(v___y_1417_);
return v_res_1426_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__10(lean_object* v_pre_1428_, lean_object* v_post_1429_, uint8_t v_usedLetOnly_1430_, uint8_t v_skipConstInApp_1431_, uint8_t v_skipInstances_1432_, size_t v_sz_1433_, size_t v_i_1434_, lean_object* v_bs_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_){
_start:
{
uint8_t v___x_1442_; 
v___x_1442_ = lean_usize_dec_lt(v_i_1434_, v_sz_1433_);
if (v___x_1442_ == 0)
{
lean_object* v___x_1443_; 
lean_dec_ref(v_post_1429_);
lean_dec_ref(v_pre_1428_);
v___x_1443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1443_, 0, v_bs_1435_);
return v___x_1443_;
}
else
{
lean_object* v_v_1444_; lean_object* v___x_1445_; lean_object* v_bs_x27_1446_; lean_object* v___x_1447_; 
v_v_1444_ = lean_array_uget(v_bs_1435_, v_i_1434_);
v___x_1445_ = lean_unsigned_to_nat(0u);
v_bs_x27_1446_ = lean_array_uset(v_bs_1435_, v_i_1434_, v___x_1445_);
lean_inc_ref(v_post_1429_);
lean_inc_ref(v_pre_1428_);
v___x_1447_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1428_, v_post_1429_, v_usedLetOnly_1430_, v_skipConstInApp_1431_, v_skipInstances_1432_, v_v_1444_, v___y_1436_, v___y_1437_, v___y_1438_, v___y_1439_, v___y_1440_);
if (lean_ptr_tag(v___x_1447_) == 0)
{
lean_object* v_a_1448_; size_t v___x_1449_; size_t v___x_1450_; lean_object* v___x_1451_; 
v_a_1448_ = lean_ctor_get(v___x_1447_, 0);
lean_inc(v_a_1448_);
lean_dec_ref_known(v___x_1447_, 1);
v___x_1449_ = ((size_t)1ULL);
v___x_1450_ = lean_usize_add(v_i_1434_, v___x_1449_);
v___x_1451_ = lean_array_uset(v_bs_x27_1446_, v_i_1434_, v_a_1448_);
v_i_1434_ = v___x_1450_;
v_bs_1435_ = v___x_1451_;
goto _start;
}
else
{
lean_object* v_a_1453_; lean_object* v___x_1455_; uint8_t v_isShared_1456_; uint8_t v_isSharedCheck_1460_; 
lean_dec_ref(v_bs_x27_1446_);
lean_dec_ref(v_post_1429_);
lean_dec_ref(v_pre_1428_);
v_a_1453_ = lean_ctor_get(v___x_1447_, 0);
v_isSharedCheck_1460_ = !lean_is_exclusive(v___x_1447_);
if (v_isSharedCheck_1460_ == 0)
{
v___x_1455_ = v___x_1447_;
v_isShared_1456_ = v_isSharedCheck_1460_;
goto v_resetjp_1454_;
}
else
{
lean_inc(v_a_1453_);
lean_dec(v___x_1447_);
v___x_1455_ = lean_box(0);
v_isShared_1456_ = v_isSharedCheck_1460_;
goto v_resetjp_1454_;
}
v_resetjp_1454_:
{
lean_object* v___x_1458_; 
if (v_isShared_1456_ == 0)
{
v___x_1458_ = v___x_1455_;
goto v_reusejp_1457_;
}
else
{
lean_object* v_reuseFailAlloc_1459_; 
v_reuseFailAlloc_1459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1459_, 0, v_a_1453_);
v___x_1458_ = v_reuseFailAlloc_1459_;
goto v_reusejp_1457_;
}
v_reusejp_1457_:
{
return v___x_1458_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(lean_object* v_pre_1461_, lean_object* v_post_1462_, uint8_t v_usedLetOnly_1463_, uint8_t v_skipConstInApp_1464_, uint8_t v_skipInstances_1465_, lean_object* v_e_1466_, lean_object* v_a_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_){
_start:
{
lean_object* v___x_1473_; 
lean_inc_ref(v_post_1462_);
lean_inc(v___y_1471_);
lean_inc_ref(v___y_1470_);
lean_inc(v___y_1469_);
lean_inc_ref(v___y_1468_);
lean_inc_ref(v_e_1466_);
v___x_1473_ = lean_apply_6(v_post_1462_, v_e_1466_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_, lean_box(0));
if (lean_ptr_tag(v___x_1473_) == 0)
{
lean_object* v_a_1474_; lean_object* v___x_1476_; uint8_t v_isShared_1477_; uint8_t v_isSharedCheck_1492_; 
v_a_1474_ = lean_ctor_get(v___x_1473_, 0);
v_isSharedCheck_1492_ = !lean_is_exclusive(v___x_1473_);
if (v_isSharedCheck_1492_ == 0)
{
v___x_1476_ = v___x_1473_;
v_isShared_1477_ = v_isSharedCheck_1492_;
goto v_resetjp_1475_;
}
else
{
lean_inc(v_a_1474_);
lean_dec(v___x_1473_);
v___x_1476_ = lean_box(0);
v_isShared_1477_ = v_isSharedCheck_1492_;
goto v_resetjp_1475_;
}
v_resetjp_1475_:
{
switch(lean_obj_tag(v_a_1474_))
{
case 0:
{
lean_object* v_e_1478_; lean_object* v___x_1480_; 
lean_dec_ref(v_e_1466_);
lean_dec_ref(v_post_1462_);
lean_dec_ref(v_pre_1461_);
v_e_1478_ = lean_ctor_get(v_a_1474_, 0);
lean_inc_ref(v_e_1478_);
lean_dec_ref_known(v_a_1474_, 1);
if (v_isShared_1477_ == 0)
{
lean_ctor_set(v___x_1476_, 0, v_e_1478_);
v___x_1480_ = v___x_1476_;
goto v_reusejp_1479_;
}
else
{
lean_object* v_reuseFailAlloc_1481_; 
v_reuseFailAlloc_1481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1481_, 0, v_e_1478_);
v___x_1480_ = v_reuseFailAlloc_1481_;
goto v_reusejp_1479_;
}
v_reusejp_1479_:
{
return v___x_1480_;
}
}
case 1:
{
lean_object* v_e_1482_; lean_object* v___x_1483_; 
lean_del_object(v___x_1476_);
lean_dec_ref(v_e_1466_);
v_e_1482_ = lean_ctor_get(v_a_1474_, 0);
lean_inc_ref(v_e_1482_);
lean_dec_ref_known(v_a_1474_, 1);
v___x_1483_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1461_, v_post_1462_, v_usedLetOnly_1463_, v_skipConstInApp_1464_, v_skipInstances_1465_, v_e_1482_, v_a_1467_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_);
return v___x_1483_;
}
case 2:
{
lean_object* v_e_x3f_1484_; 
lean_dec_ref(v_post_1462_);
lean_dec_ref(v_pre_1461_);
v_e_x3f_1484_ = lean_ctor_get(v_a_1474_, 0);
lean_inc(v_e_x3f_1484_);
lean_dec_ref_known(v_a_1474_, 1);
if (!lean_is_scalar(v_e_x3f_1484_))
{
lean_object* v_val_1488_; lean_object* v___x_1490_; 
lean_dec_ref(v_e_1466_);
v_val_1488_ = lean_ctor_get(v_e_x3f_1484_, 0);
lean_inc(v_val_1488_);
lean_dec_ref_known(v_e_x3f_1484_, 1);
if (v_isShared_1477_ == 0)
{
lean_ctor_set(v___x_1476_, 0, v_val_1488_);
v___x_1490_ = v___x_1476_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1491_; 
v_reuseFailAlloc_1491_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1491_, 0, v_val_1488_);
v___x_1490_ = v_reuseFailAlloc_1491_;
goto v_reusejp_1489_;
}
v_reusejp_1489_:
{
return v___x_1490_;
}
}
else
{
lean_object* v___x_1486_; 
if (v_isShared_1477_ == 0)
{
lean_ctor_set(v___x_1476_, 0, v_e_1466_);
v___x_1486_ = v___x_1476_;
goto v_reusejp_1485_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v_e_1466_);
v___x_1486_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1485_;
}
v_reusejp_1485_:
{
return v___x_1486_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v_a_1493_; lean_object* v___x_1495_; uint8_t v_isShared_1496_; uint8_t v_isSharedCheck_1500_; 
lean_dec_ref(v_e_1466_);
lean_dec_ref(v_post_1462_);
lean_dec_ref(v_pre_1461_);
v_a_1493_ = lean_ctor_get(v___x_1473_, 0);
v_isSharedCheck_1500_ = !lean_is_exclusive(v___x_1473_);
if (v_isSharedCheck_1500_ == 0)
{
v___x_1495_ = v___x_1473_;
v_isShared_1496_ = v_isSharedCheck_1500_;
goto v_resetjp_1494_;
}
else
{
lean_inc(v_a_1493_);
lean_dec(v___x_1473_);
v___x_1495_ = lean_box(0);
v_isShared_1496_ = v_isSharedCheck_1500_;
goto v_resetjp_1494_;
}
v_resetjp_1494_:
{
lean_object* v___x_1498_; 
if (v_isShared_1496_ == 0)
{
v___x_1498_ = v___x_1495_;
goto v_reusejp_1497_;
}
else
{
lean_object* v_reuseFailAlloc_1499_; 
v_reuseFailAlloc_1499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1499_, 0, v_a_1493_);
v___x_1498_ = v_reuseFailAlloc_1499_;
goto v_reusejp_1497_;
}
v_reusejp_1497_:
{
return v___x_1498_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0(lean_object* v_pre_1501_, lean_object* v_post_1502_, uint8_t v_usedLetOnly_1503_, uint8_t v_skipConstInApp_1504_, uint8_t v_skipInstances_1505_, lean_object* v___x_1506_, lean_object* v___y_1507_, lean_object* v_b_1508_, lean_object* v_a_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
lean_object* v___x_1515_; 
v___x_1515_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1501_, v_post_1502_, v_usedLetOnly_1503_, v_skipConstInApp_1504_, v_skipInstances_1505_, v___x_1506_, v___y_1507_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_);
if (lean_ptr_tag(v___x_1515_) == 0)
{
lean_object* v_a_1516_; lean_object* v___x_1518_; uint8_t v_isShared_1519_; uint8_t v_isSharedCheck_1525_; 
v_a_1516_ = lean_ctor_get(v___x_1515_, 0);
v_isSharedCheck_1525_ = !lean_is_exclusive(v___x_1515_);
if (v_isSharedCheck_1525_ == 0)
{
v___x_1518_ = v___x_1515_;
v_isShared_1519_ = v_isSharedCheck_1525_;
goto v_resetjp_1517_;
}
else
{
lean_inc(v_a_1516_);
lean_dec(v___x_1515_);
v___x_1518_ = lean_box(0);
v_isShared_1519_ = v_isSharedCheck_1525_;
goto v_resetjp_1517_;
}
v_resetjp_1517_:
{
lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1523_; 
v___x_1520_ = lean_array_fset(v_b_1508_, v_a_1509_, v_a_1516_);
v___x_1521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1521_, 0, v___x_1520_);
if (v_isShared_1519_ == 0)
{
lean_ctor_set(v___x_1518_, 0, v___x_1521_);
v___x_1523_ = v___x_1518_;
goto v_reusejp_1522_;
}
else
{
lean_object* v_reuseFailAlloc_1524_; 
v_reuseFailAlloc_1524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1524_, 0, v___x_1521_);
v___x_1523_ = v_reuseFailAlloc_1524_;
goto v_reusejp_1522_;
}
v_reusejp_1522_:
{
return v___x_1523_;
}
}
}
else
{
lean_object* v_a_1526_; lean_object* v___x_1528_; uint8_t v_isShared_1529_; uint8_t v_isSharedCheck_1533_; 
lean_dec_ref(v_b_1508_);
v_a_1526_ = lean_ctor_get(v___x_1515_, 0);
v_isSharedCheck_1533_ = !lean_is_exclusive(v___x_1515_);
if (v_isSharedCheck_1533_ == 0)
{
v___x_1528_ = v___x_1515_;
v_isShared_1529_ = v_isSharedCheck_1533_;
goto v_resetjp_1527_;
}
else
{
lean_inc(v_a_1526_);
lean_dec(v___x_1515_);
v___x_1528_ = lean_box(0);
v_isShared_1529_ = v_isSharedCheck_1533_;
goto v_resetjp_1527_;
}
v_resetjp_1527_:
{
lean_object* v___x_1531_; 
if (v_isShared_1529_ == 0)
{
v___x_1531_ = v___x_1528_;
goto v_reusejp_1530_;
}
else
{
lean_object* v_reuseFailAlloc_1532_; 
v_reuseFailAlloc_1532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1532_, 0, v_a_1526_);
v___x_1531_ = v_reuseFailAlloc_1532_;
goto v_reusejp_1530_;
}
v_reusejp_1530_:
{
return v___x_1531_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0___boxed(lean_object* v_pre_1534_, lean_object* v_post_1535_, lean_object* v_usedLetOnly_1536_, lean_object* v_skipConstInApp_1537_, lean_object* v_skipInstances_1538_, lean_object* v___x_1539_, lean_object* v___y_1540_, lean_object* v_b_1541_, lean_object* v_a_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_){
_start:
{
uint8_t v_usedLetOnly_boxed_1548_; uint8_t v_skipConstInApp_boxed_1549_; uint8_t v_skipInstances_boxed_1550_; lean_object* v_res_1551_; 
v_usedLetOnly_boxed_1548_ = lean_unbox(v_usedLetOnly_1536_);
v_skipConstInApp_boxed_1549_ = lean_unbox(v_skipConstInApp_1537_);
v_skipInstances_boxed_1550_ = lean_unbox(v_skipInstances_1538_);
v_res_1551_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0(v_pre_1534_, v_post_1535_, v_usedLetOnly_boxed_1548_, v_skipConstInApp_boxed_1549_, v_skipInstances_boxed_1550_, v___x_1539_, v___y_1540_, v_b_1541_, v_a_1542_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_);
lean_dec(v___y_1546_);
lean_dec_ref(v___y_1545_);
lean_dec(v___y_1544_);
lean_dec_ref(v___y_1543_);
lean_dec(v_a_1542_);
lean_dec(v___y_1540_);
return v_res_1551_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg(lean_object* v_upperBound_1552_, lean_object* v___x_1553_, lean_object* v_pre_1554_, lean_object* v_post_1555_, uint8_t v_usedLetOnly_1556_, uint8_t v_skipConstInApp_1557_, uint8_t v_skipInstances_1558_, lean_object* v_a_1559_, lean_object* v_b_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
lean_object* v___y_1568_; uint8_t v___x_1591_; 
v___x_1591_ = lean_nat_dec_lt(v_a_1559_, v_upperBound_1552_);
if (v___x_1591_ == 0)
{
lean_object* v___x_1592_; 
lean_dec(v_a_1559_);
lean_dec_ref(v_post_1555_);
lean_dec_ref(v_pre_1554_);
v___x_1592_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1592_, 0, v_b_1560_);
return v___x_1592_;
}
else
{
lean_object* v___x_1593_; lean_object* v___x_1594_; uint8_t v___x_1595_; 
v___x_1593_ = lean_array_fget_borrowed(v_b_1560_, v_a_1559_);
v___x_1594_ = lean_array_get_size(v___x_1553_);
v___x_1595_ = lean_nat_dec_lt(v_a_1559_, v___x_1594_);
if (v___x_1595_ == 0)
{
lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___f_1599_; 
lean_inc(v___x_1593_);
v___x_1596_ = lean_box(v_usedLetOnly_1556_);
v___x_1597_ = lean_box(v_skipConstInApp_1557_);
v___x_1598_ = lean_box(v_skipInstances_1558_);
lean_inc(v_a_1559_);
lean_inc(v___y_1561_);
lean_inc_ref(v_post_1555_);
lean_inc_ref(v_pre_1554_);
v___f_1599_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_1599_, 0, v_pre_1554_);
lean_closure_set(v___f_1599_, 1, v_post_1555_);
lean_closure_set(v___f_1599_, 2, v___x_1596_);
lean_closure_set(v___f_1599_, 3, v___x_1597_);
lean_closure_set(v___f_1599_, 4, v___x_1598_);
lean_closure_set(v___f_1599_, 5, v___x_1593_);
lean_closure_set(v___f_1599_, 6, v___y_1561_);
lean_closure_set(v___f_1599_, 7, v_b_1560_);
lean_closure_set(v___f_1599_, 8, v_a_1559_);
v___y_1568_ = v___f_1599_;
goto v___jp_1567_;
}
else
{
lean_object* v___x_1600_; uint8_t v_isInstance_1601_; 
v___x_1600_ = lean_array_fget_borrowed(v___x_1553_, v_a_1559_);
v_isInstance_1601_ = lean_ctor_get_uint8(v___x_1600_, sizeof(void*)*1 + 4);
if (v_isInstance_1601_ == 0)
{
lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___f_1605_; 
lean_inc(v___x_1593_);
v___x_1602_ = lean_box(v_usedLetOnly_1556_);
v___x_1603_ = lean_box(v_skipConstInApp_1557_);
v___x_1604_ = lean_box(v_skipInstances_1558_);
lean_inc(v_a_1559_);
lean_inc(v___y_1561_);
lean_inc_ref(v_post_1555_);
lean_inc_ref(v_pre_1554_);
v___f_1605_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_1605_, 0, v_pre_1554_);
lean_closure_set(v___f_1605_, 1, v_post_1555_);
lean_closure_set(v___f_1605_, 2, v___x_1602_);
lean_closure_set(v___f_1605_, 3, v___x_1603_);
lean_closure_set(v___f_1605_, 4, v___x_1604_);
lean_closure_set(v___f_1605_, 5, v___x_1593_);
lean_closure_set(v___f_1605_, 6, v___y_1561_);
lean_closure_set(v___f_1605_, 7, v_b_1560_);
lean_closure_set(v___f_1605_, 8, v_a_1559_);
v___y_1568_ = v___f_1605_;
goto v___jp_1567_;
}
else
{
lean_object* v___x_1606_; lean_object* v___f_1607_; 
v___x_1606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1606_, 0, v_b_1560_);
v___f_1607_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__2___boxed), 6, 1);
lean_closure_set(v___f_1607_, 0, v___x_1606_);
v___y_1568_ = v___f_1607_;
goto v___jp_1567_;
}
}
}
v___jp_1567_:
{
lean_object* v___x_1569_; 
lean_inc(v___y_1565_);
lean_inc_ref(v___y_1564_);
lean_inc(v___y_1563_);
lean_inc_ref(v___y_1562_);
v___x_1569_ = lean_apply_5(v___y_1568_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_, lean_box(0));
if (lean_ptr_tag(v___x_1569_) == 0)
{
lean_object* v_a_1570_; lean_object* v___x_1572_; uint8_t v_isShared_1573_; uint8_t v_isSharedCheck_1582_; 
v_a_1570_ = lean_ctor_get(v___x_1569_, 0);
v_isSharedCheck_1582_ = !lean_is_exclusive(v___x_1569_);
if (v_isSharedCheck_1582_ == 0)
{
v___x_1572_ = v___x_1569_;
v_isShared_1573_ = v_isSharedCheck_1582_;
goto v_resetjp_1571_;
}
else
{
lean_inc(v_a_1570_);
lean_dec(v___x_1569_);
v___x_1572_ = lean_box(0);
v_isShared_1573_ = v_isSharedCheck_1582_;
goto v_resetjp_1571_;
}
v_resetjp_1571_:
{
if (lean_obj_tag(v_a_1570_) == 0)
{
lean_object* v_a_1574_; lean_object* v___x_1576_; 
lean_dec(v_a_1559_);
lean_dec_ref(v_post_1555_);
lean_dec_ref(v_pre_1554_);
v_a_1574_ = lean_ctor_get(v_a_1570_, 0);
lean_inc(v_a_1574_);
lean_dec_ref_known(v_a_1570_, 1);
if (v_isShared_1573_ == 0)
{
lean_ctor_set(v___x_1572_, 0, v_a_1574_);
v___x_1576_ = v___x_1572_;
goto v_reusejp_1575_;
}
else
{
lean_object* v_reuseFailAlloc_1577_; 
v_reuseFailAlloc_1577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1577_, 0, v_a_1574_);
v___x_1576_ = v_reuseFailAlloc_1577_;
goto v_reusejp_1575_;
}
v_reusejp_1575_:
{
return v___x_1576_;
}
}
else
{
lean_object* v_a_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; 
lean_del_object(v___x_1572_);
v_a_1578_ = lean_ctor_get(v_a_1570_, 0);
lean_inc(v_a_1578_);
lean_dec_ref_known(v_a_1570_, 1);
v___x_1579_ = lean_unsigned_to_nat(1u);
v___x_1580_ = lean_nat_add(v_a_1559_, v___x_1579_);
lean_dec(v_a_1559_);
v_a_1559_ = v___x_1580_;
v_b_1560_ = v_a_1578_;
goto _start;
}
}
}
else
{
lean_object* v_a_1583_; lean_object* v___x_1585_; uint8_t v_isShared_1586_; uint8_t v_isSharedCheck_1590_; 
lean_dec(v_a_1559_);
lean_dec_ref(v_post_1555_);
lean_dec_ref(v_pre_1554_);
v_a_1583_ = lean_ctor_get(v___x_1569_, 0);
v_isSharedCheck_1590_ = !lean_is_exclusive(v___x_1569_);
if (v_isSharedCheck_1590_ == 0)
{
v___x_1585_ = v___x_1569_;
v_isShared_1586_ = v_isSharedCheck_1590_;
goto v_resetjp_1584_;
}
else
{
lean_inc(v_a_1583_);
lean_dec(v___x_1569_);
v___x_1585_ = lean_box(0);
v_isShared_1586_ = v_isSharedCheck_1590_;
goto v_resetjp_1584_;
}
v_resetjp_1584_:
{
lean_object* v___x_1588_; 
if (v_isShared_1586_ == 0)
{
v___x_1588_ = v___x_1585_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1589_; 
v_reuseFailAlloc_1589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1589_, 0, v_a_1583_);
v___x_1588_ = v_reuseFailAlloc_1589_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
return v___x_1588_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___lam__0(lean_object* v_fvars_1610_, lean_object* v_pre_1611_, lean_object* v_post_1612_, uint8_t v_usedLetOnly_1613_, uint8_t v_skipConstInApp_1614_, uint8_t v_skipInstances_1615_, lean_object* v_body_1616_, lean_object* v_x_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_){
_start:
{
lean_object* v___x_1624_; lean_object* v___x_1625_; 
v___x_1624_ = lean_array_push(v_fvars_1610_, v_x_1617_);
v___x_1625_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14(v_pre_1611_, v_post_1612_, v_usedLetOnly_1613_, v_skipConstInApp_1614_, v_skipInstances_1615_, v___x_1624_, v_body_1616_, v___y_1618_, v___y_1619_, v___y_1620_, v___y_1621_, v___y_1622_);
return v___x_1625_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___lam__0___boxed(lean_object* v_fvars_1626_, lean_object* v_pre_1627_, lean_object* v_post_1628_, lean_object* v_usedLetOnly_1629_, lean_object* v_skipConstInApp_1630_, lean_object* v_skipInstances_1631_, lean_object* v_body_1632_, lean_object* v_x_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_){
_start:
{
uint8_t v_usedLetOnly_boxed_1640_; uint8_t v_skipConstInApp_boxed_1641_; uint8_t v_skipInstances_boxed_1642_; lean_object* v_res_1643_; 
v_usedLetOnly_boxed_1640_ = lean_unbox(v_usedLetOnly_1629_);
v_skipConstInApp_boxed_1641_ = lean_unbox(v_skipConstInApp_1630_);
v_skipInstances_boxed_1642_ = lean_unbox(v_skipInstances_1631_);
v_res_1643_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___lam__0(v_fvars_1626_, v_pre_1627_, v_post_1628_, v_usedLetOnly_boxed_1640_, v_skipConstInApp_boxed_1641_, v_skipInstances_boxed_1642_, v_body_1632_, v_x_1633_, v___y_1634_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_);
lean_dec(v___y_1638_);
lean_dec_ref(v___y_1637_);
lean_dec(v___y_1636_);
lean_dec_ref(v___y_1635_);
lean_dec(v___y_1634_);
return v_res_1643_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14(lean_object* v_pre_1644_, lean_object* v_post_1645_, uint8_t v_usedLetOnly_1646_, uint8_t v_skipConstInApp_1647_, uint8_t v_skipInstances_1648_, lean_object* v_fvars_1649_, lean_object* v_e_1650_, lean_object* v_a_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_){
_start:
{
if (lean_ptr_tag(v_e_1650_) == 6)
{
lean_object* v_binderName_1657_; lean_object* v_binderType_1658_; lean_object* v_body_1659_; uint8_t v_binderInfo_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___f_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; 
v_binderName_1657_ = lean_ctor_get(v_e_1650_, 0);
lean_inc(v_binderName_1657_);
v_binderType_1658_ = lean_ctor_get(v_e_1650_, 1);
lean_inc_ref(v_binderType_1658_);
v_body_1659_ = lean_ctor_get(v_e_1650_, 2);
lean_inc_ref(v_body_1659_);
v_binderInfo_1660_ = lean_ctor_get_uint8(v_e_1650_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1650_, 3);
v___x_1661_ = lean_box(v_usedLetOnly_1646_);
v___x_1662_ = lean_box(v_skipConstInApp_1647_);
v___x_1663_ = lean_box(v_skipInstances_1648_);
lean_inc_ref(v_post_1645_);
lean_inc_ref(v_pre_1644_);
lean_inc_ref(v_fvars_1649_);
v___f_1664_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___lam__0___boxed), 14, 7);
lean_closure_set(v___f_1664_, 0, v_fvars_1649_);
lean_closure_set(v___f_1664_, 1, v_pre_1644_);
lean_closure_set(v___f_1664_, 2, v_post_1645_);
lean_closure_set(v___f_1664_, 3, v___x_1661_);
lean_closure_set(v___f_1664_, 4, v___x_1662_);
lean_closure_set(v___f_1664_, 5, v___x_1663_);
lean_closure_set(v___f_1664_, 6, v_body_1659_);
v___x_1665_ = lean_expr_instantiate_rev(v_binderType_1658_, v_fvars_1649_);
lean_dec_ref(v_fvars_1649_);
lean_dec_ref(v_binderType_1658_);
v___x_1666_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1644_, v_post_1645_, v_usedLetOnly_1646_, v_skipConstInApp_1647_, v_skipInstances_1648_, v___x_1665_, v_a_1651_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_);
if (lean_ptr_tag(v___x_1666_) == 0)
{
lean_object* v_a_1667_; uint8_t v___x_1668_; lean_object* v___x_1669_; 
v_a_1667_ = lean_ctor_get(v___x_1666_, 0);
lean_inc(v_a_1667_);
lean_dec_ref_known(v___x_1666_, 1);
v___x_1668_ = 0;
v___x_1669_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(v_binderName_1657_, v_binderInfo_1660_, v_a_1667_, v___f_1664_, v___x_1668_, v_a_1651_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_);
return v___x_1669_;
}
else
{
lean_dec_ref(v___f_1664_);
lean_dec(v_binderName_1657_);
return v___x_1666_;
}
}
else
{
lean_object* v___x_1670_; lean_object* v___x_1671_; 
v___x_1670_ = lean_expr_instantiate_rev(v_e_1650_, v_fvars_1649_);
lean_dec_ref(v_e_1650_);
lean_inc_ref(v_post_1645_);
lean_inc_ref(v_pre_1644_);
v___x_1671_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1644_, v_post_1645_, v_usedLetOnly_1646_, v_skipConstInApp_1647_, v_skipInstances_1648_, v___x_1670_, v_a_1651_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_);
if (lean_ptr_tag(v___x_1671_) == 0)
{
lean_object* v_a_1672_; uint8_t v___x_1673_; uint8_t v___x_1674_; uint8_t v___x_1675_; lean_object* v___x_1676_; 
v_a_1672_ = lean_ctor_get(v___x_1671_, 0);
lean_inc(v_a_1672_);
lean_dec_ref_known(v___x_1671_, 1);
v___x_1673_ = 0;
v___x_1674_ = 1;
v___x_1675_ = 1;
v___x_1676_ = l_Lean_Meta_mkLambdaFVars(v_fvars_1649_, v_a_1672_, v___x_1673_, v_usedLetOnly_1646_, v___x_1673_, v___x_1674_, v___x_1675_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_);
lean_dec_ref(v_fvars_1649_);
if (lean_ptr_tag(v___x_1676_) == 0)
{
lean_object* v_a_1677_; lean_object* v___x_1678_; 
v_a_1677_ = lean_ctor_get(v___x_1676_, 0);
lean_inc(v_a_1677_);
lean_dec_ref_known(v___x_1676_, 1);
v___x_1678_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1644_, v_post_1645_, v_usedLetOnly_1646_, v_skipConstInApp_1647_, v_skipInstances_1648_, v_a_1677_, v_a_1651_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_);
return v___x_1678_;
}
else
{
lean_dec_ref(v_post_1645_);
lean_dec_ref(v_pre_1644_);
return v___x_1676_;
}
}
else
{
lean_dec_ref(v_fvars_1649_);
lean_dec_ref(v_post_1645_);
lean_dec_ref(v_pre_1644_);
return v___x_1671_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___lam__0(lean_object* v_fvars_1679_, lean_object* v_pre_1680_, lean_object* v_post_1681_, uint8_t v_usedLetOnly_1682_, uint8_t v_skipConstInApp_1683_, uint8_t v_skipInstances_1684_, lean_object* v_body_1685_, lean_object* v_x_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_){
_start:
{
lean_object* v___x_1693_; lean_object* v___x_1694_; 
v___x_1693_ = lean_array_push(v_fvars_1679_, v_x_1686_);
v___x_1694_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15(v_pre_1680_, v_post_1681_, v_usedLetOnly_1682_, v_skipConstInApp_1683_, v_skipInstances_1684_, v___x_1693_, v_body_1685_, v___y_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_);
return v___x_1694_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___lam__0___boxed(lean_object* v_fvars_1695_, lean_object* v_pre_1696_, lean_object* v_post_1697_, lean_object* v_usedLetOnly_1698_, lean_object* v_skipConstInApp_1699_, lean_object* v_skipInstances_1700_, lean_object* v_body_1701_, lean_object* v_x_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_){
_start:
{
uint8_t v_usedLetOnly_boxed_1709_; uint8_t v_skipConstInApp_boxed_1710_; uint8_t v_skipInstances_boxed_1711_; lean_object* v_res_1712_; 
v_usedLetOnly_boxed_1709_ = lean_unbox(v_usedLetOnly_1698_);
v_skipConstInApp_boxed_1710_ = lean_unbox(v_skipConstInApp_1699_);
v_skipInstances_boxed_1711_ = lean_unbox(v_skipInstances_1700_);
v_res_1712_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___lam__0(v_fvars_1695_, v_pre_1696_, v_post_1697_, v_usedLetOnly_boxed_1709_, v_skipConstInApp_boxed_1710_, v_skipInstances_boxed_1711_, v_body_1701_, v_x_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_, v___y_1707_);
lean_dec(v___y_1707_);
lean_dec_ref(v___y_1706_);
lean_dec(v___y_1705_);
lean_dec_ref(v___y_1704_);
lean_dec(v___y_1703_);
return v_res_1712_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15(lean_object* v_pre_1713_, lean_object* v_post_1714_, uint8_t v_usedLetOnly_1715_, uint8_t v_skipConstInApp_1716_, uint8_t v_skipInstances_1717_, lean_object* v_fvars_1718_, lean_object* v_e_1719_, lean_object* v_a_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_){
_start:
{
if (lean_ptr_tag(v_e_1719_) == 8)
{
lean_object* v_declName_1726_; lean_object* v_type_1727_; lean_object* v_value_1728_; lean_object* v_body_1729_; uint8_t v_nondep_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___f_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; 
v_declName_1726_ = lean_ctor_get(v_e_1719_, 0);
lean_inc(v_declName_1726_);
v_type_1727_ = lean_ctor_get(v_e_1719_, 1);
lean_inc_ref(v_type_1727_);
v_value_1728_ = lean_ctor_get(v_e_1719_, 2);
lean_inc_ref(v_value_1728_);
v_body_1729_ = lean_ctor_get(v_e_1719_, 3);
lean_inc_ref(v_body_1729_);
v_nondep_1730_ = lean_ctor_get_uint8(v_e_1719_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_1719_, 4);
v___x_1731_ = lean_box(v_usedLetOnly_1715_);
v___x_1732_ = lean_box(v_skipConstInApp_1716_);
v___x_1733_ = lean_box(v_skipInstances_1717_);
lean_inc_ref_n(v_post_1714_, 2);
lean_inc_ref_n(v_pre_1713_, 2);
lean_inc_ref(v_fvars_1718_);
v___f_1734_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___lam__0___boxed), 14, 7);
lean_closure_set(v___f_1734_, 0, v_fvars_1718_);
lean_closure_set(v___f_1734_, 1, v_pre_1713_);
lean_closure_set(v___f_1734_, 2, v_post_1714_);
lean_closure_set(v___f_1734_, 3, v___x_1731_);
lean_closure_set(v___f_1734_, 4, v___x_1732_);
lean_closure_set(v___f_1734_, 5, v___x_1733_);
lean_closure_set(v___f_1734_, 6, v_body_1729_);
v___x_1735_ = lean_expr_instantiate_rev(v_type_1727_, v_fvars_1718_);
lean_dec_ref(v_type_1727_);
v___x_1736_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1713_, v_post_1714_, v_usedLetOnly_1715_, v_skipConstInApp_1716_, v_skipInstances_1717_, v___x_1735_, v_a_1720_, v___y_1721_, v___y_1722_, v___y_1723_, v___y_1724_);
if (lean_ptr_tag(v___x_1736_) == 0)
{
lean_object* v_a_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; 
v_a_1737_ = lean_ctor_get(v___x_1736_, 0);
lean_inc(v_a_1737_);
lean_dec_ref_known(v___x_1736_, 1);
v___x_1738_ = lean_expr_instantiate_rev(v_value_1728_, v_fvars_1718_);
lean_dec_ref(v_fvars_1718_);
lean_dec_ref(v_value_1728_);
v___x_1739_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1713_, v_post_1714_, v_usedLetOnly_1715_, v_skipConstInApp_1716_, v_skipInstances_1717_, v___x_1738_, v_a_1720_, v___y_1721_, v___y_1722_, v___y_1723_, v___y_1724_);
if (lean_ptr_tag(v___x_1739_) == 0)
{
lean_object* v_a_1740_; uint8_t v___x_1741_; lean_object* v___x_1742_; 
v_a_1740_ = lean_ctor_get(v___x_1739_, 0);
lean_inc(v_a_1740_);
lean_dec_ref_known(v___x_1739_, 1);
v___x_1741_ = 0;
v___x_1742_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg(v_declName_1726_, v_a_1737_, v_a_1740_, v___f_1734_, v_nondep_1730_, v___x_1741_, v_a_1720_, v___y_1721_, v___y_1722_, v___y_1723_, v___y_1724_);
return v___x_1742_;
}
else
{
lean_dec(v_a_1737_);
lean_dec_ref(v___f_1734_);
lean_dec(v_declName_1726_);
return v___x_1739_;
}
}
else
{
lean_dec_ref(v___f_1734_);
lean_dec_ref(v_value_1728_);
lean_dec(v_declName_1726_);
lean_dec_ref(v_fvars_1718_);
lean_dec_ref(v_post_1714_);
lean_dec_ref(v_pre_1713_);
return v___x_1736_;
}
}
else
{
lean_object* v___x_1743_; lean_object* v___x_1744_; 
v___x_1743_ = lean_expr_instantiate_rev(v_e_1719_, v_fvars_1718_);
lean_dec_ref(v_e_1719_);
lean_inc_ref(v_post_1714_);
lean_inc_ref(v_pre_1713_);
v___x_1744_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1713_, v_post_1714_, v_usedLetOnly_1715_, v_skipConstInApp_1716_, v_skipInstances_1717_, v___x_1743_, v_a_1720_, v___y_1721_, v___y_1722_, v___y_1723_, v___y_1724_);
if (lean_ptr_tag(v___x_1744_) == 0)
{
lean_object* v_a_1745_; uint8_t v___x_1746_; uint8_t v___x_1747_; lean_object* v___x_1748_; 
v_a_1745_ = lean_ctor_get(v___x_1744_, 0);
lean_inc(v_a_1745_);
lean_dec_ref_known(v___x_1744_, 1);
v___x_1746_ = 0;
v___x_1747_ = 1;
v___x_1748_ = l_Lean_Meta_mkLetFVars(v_fvars_1718_, v_a_1745_, v_usedLetOnly_1715_, v___x_1746_, v___x_1747_, v___y_1721_, v___y_1722_, v___y_1723_, v___y_1724_);
lean_dec_ref(v_fvars_1718_);
if (lean_ptr_tag(v___x_1748_) == 0)
{
lean_object* v_a_1749_; lean_object* v___x_1750_; 
v_a_1749_ = lean_ctor_get(v___x_1748_, 0);
lean_inc(v_a_1749_);
lean_dec_ref_known(v___x_1748_, 1);
v___x_1750_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1713_, v_post_1714_, v_usedLetOnly_1715_, v_skipConstInApp_1716_, v_skipInstances_1717_, v_a_1749_, v_a_1720_, v___y_1721_, v___y_1722_, v___y_1723_, v___y_1724_);
return v___x_1750_;
}
else
{
lean_dec_ref(v_post_1714_);
lean_dec_ref(v_pre_1713_);
return v___x_1748_;
}
}
else
{
lean_dec_ref(v_fvars_1718_);
lean_dec_ref(v_post_1714_);
lean_dec_ref(v_pre_1713_);
return v___x_1744_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1(uint8_t v_skipInstances_1751_, lean_object* v_pre_1752_, lean_object* v_post_1753_, uint8_t v_usedLetOnly_1754_, uint8_t v_skipConstInApp_1755_, lean_object* v___x_1756_, lean_object* v_e_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_){
_start:
{
lean_object* v___y_1765_; lean_object* v_f_1766_; lean_object* v___y_1767_; lean_object* v___x_1807_; 
v___x_1807_ = l_Lean_Core_checkSystem(v___x_1756_, v___y_1761_, v___y_1762_);
if (lean_ptr_tag(v___x_1807_) == 0)
{
lean_object* v___x_1808_; 
lean_dec_ref_known(v___x_1807_, 1);
lean_inc_ref(v_pre_1752_);
lean_inc(v___y_1762_);
lean_inc_ref(v___y_1761_);
lean_inc(v___y_1760_);
lean_inc_ref(v___y_1759_);
lean_inc_ref(v_e_1757_);
v___x_1808_ = lean_apply_6(v_pre_1752_, v_e_1757_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, lean_box(0));
if (lean_ptr_tag(v___x_1808_) == 0)
{
lean_object* v_a_1809_; lean_object* v___x_1811_; uint8_t v_isShared_1812_; uint8_t v_isSharedCheck_1867_; 
v_a_1809_ = lean_ctor_get(v___x_1808_, 0);
v_isSharedCheck_1867_ = !lean_is_exclusive(v___x_1808_);
if (v_isSharedCheck_1867_ == 0)
{
v___x_1811_ = v___x_1808_;
v_isShared_1812_ = v_isSharedCheck_1867_;
goto v_resetjp_1810_;
}
else
{
lean_inc(v_a_1809_);
lean_dec(v___x_1808_);
v___x_1811_ = lean_box(0);
v_isShared_1812_ = v_isSharedCheck_1867_;
goto v_resetjp_1810_;
}
v_resetjp_1810_:
{
lean_object* v___y_1814_; lean_object* v___y_1815_; lean_object* v___y_1816_; lean_object* v_f_1820_; lean_object* v_args_1821_; lean_object* v___y_1822_; lean_object* v___y_1825_; 
switch(lean_obj_tag(v_a_1809_))
{
case 0:
{
lean_object* v_e_1859_; lean_object* v___x_1861_; 
lean_dec_ref(v_e_1757_);
lean_dec_ref(v_post_1753_);
lean_dec_ref(v_pre_1752_);
v_e_1859_ = lean_ctor_get(v_a_1809_, 0);
lean_inc_ref(v_e_1859_);
lean_dec_ref_known(v_a_1809_, 1);
if (v_isShared_1812_ == 0)
{
lean_ctor_set(v___x_1811_, 0, v_e_1859_);
v___x_1861_ = v___x_1811_;
goto v_reusejp_1860_;
}
else
{
lean_object* v_reuseFailAlloc_1862_; 
v_reuseFailAlloc_1862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1862_, 0, v_e_1859_);
v___x_1861_ = v_reuseFailAlloc_1862_;
goto v_reusejp_1860_;
}
v_reusejp_1860_:
{
return v___x_1861_;
}
}
case 1:
{
lean_object* v_e_1863_; lean_object* v___x_1864_; 
lean_del_object(v___x_1811_);
lean_dec_ref(v_e_1757_);
v_e_1863_ = lean_ctor_get(v_a_1809_, 0);
lean_inc_ref(v_e_1863_);
lean_dec_ref_known(v_a_1809_, 1);
v___x_1864_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1752_, v_post_1753_, v_usedLetOnly_1754_, v_skipConstInApp_1755_, v_skipInstances_1751_, v_e_1863_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
return v___x_1864_;
}
case 2:
{
lean_object* v_e_x3f_1865_; 
lean_del_object(v___x_1811_);
v_e_x3f_1865_ = lean_ctor_get(v_a_1809_, 0);
lean_inc(v_e_x3f_1865_);
lean_dec_ref_known(v_a_1809_, 1);
if (!lean_is_scalar(v_e_x3f_1865_))
{
lean_object* v_val_1866_; 
lean_dec_ref(v_e_1757_);
v_val_1866_ = lean_ctor_get(v_e_x3f_1865_, 0);
lean_inc(v_val_1866_);
lean_dec_ref_known(v_e_x3f_1865_, 1);
v___y_1825_ = v_val_1866_;
goto v___jp_1824_;
}
else
{
v___y_1825_ = v_e_1757_;
goto v___jp_1824_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1813_:
{
lean_object* v___x_1817_; 
lean_inc_ref(v_post_1753_);
lean_inc_ref(v_pre_1752_);
v___x_1817_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1752_, v_post_1753_, v_usedLetOnly_1754_, v_skipConstInApp_1755_, v_skipInstances_1751_, v___y_1815_, v___y_1816_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
if (lean_ptr_tag(v___x_1817_) == 0)
{
lean_object* v_a_1818_; 
v_a_1818_ = lean_ctor_get(v___x_1817_, 0);
lean_inc(v_a_1818_);
lean_dec_ref_known(v___x_1817_, 1);
v___y_1765_ = v___y_1814_;
v_f_1766_ = v_a_1818_;
v___y_1767_ = v___y_1816_;
goto v___jp_1764_;
}
else
{
lean_dec_ref(v___y_1814_);
lean_dec_ref(v_post_1753_);
lean_dec_ref(v_pre_1752_);
return v___x_1817_;
}
}
v___jp_1819_:
{
if (v_skipConstInApp_1755_ == 0)
{
v___y_1814_ = v_args_1821_;
v___y_1815_ = v_f_1820_;
v___y_1816_ = v___y_1822_;
goto v___jp_1813_;
}
else
{
uint8_t v___x_1823_; 
v___x_1823_ = l_Lean_Expr_isConst(v_f_1820_);
if (v___x_1823_ == 0)
{
v___y_1814_ = v_args_1821_;
v___y_1815_ = v_f_1820_;
v___y_1816_ = v___y_1822_;
goto v___jp_1813_;
}
else
{
v___y_1765_ = v_args_1821_;
v_f_1766_ = v_f_1820_;
v___y_1767_ = v___y_1822_;
goto v___jp_1764_;
}
}
}
v___jp_1824_:
{
switch(lean_ptr_tag(v___y_1825_))
{
case 7:
{
lean_object* v___x_1826_; lean_object* v___x_1827_; 
v___x_1826_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0));
v___x_1827_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13(v_pre_1752_, v_post_1753_, v_usedLetOnly_1754_, v_skipConstInApp_1755_, v_skipInstances_1751_, v___x_1826_, v___y_1825_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
return v___x_1827_;
}
case 6:
{
lean_object* v___x_1828_; lean_object* v___x_1829_; 
v___x_1828_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0));
v___x_1829_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14(v_pre_1752_, v_post_1753_, v_usedLetOnly_1754_, v_skipConstInApp_1755_, v_skipInstances_1751_, v___x_1828_, v___y_1825_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
return v___x_1829_;
}
case 8:
{
lean_object* v___x_1830_; lean_object* v___x_1831_; 
v___x_1830_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0));
v___x_1831_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15(v_pre_1752_, v_post_1753_, v_usedLetOnly_1754_, v_skipConstInApp_1755_, v_skipInstances_1751_, v___x_1830_, v___y_1825_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
return v___x_1831_;
}
case 5:
{
lean_object* v___x_1832_; uint8_t v___x_1833_; 
v___x_1832_ = l_Lean_Expr_getAppFn(v___y_1825_);
v___x_1833_ = l_Lean_Expr_isApp(v___y_1825_);
if (v___x_1833_ == 0)
{
lean_object* v___x_1834_; 
lean_dec_ref_known(v___y_1825_, 2);
v___x_1834_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0));
v_f_1820_ = v___x_1832_;
v_args_1821_ = v___x_1834_;
v___y_1822_ = v___y_1758_;
goto v___jp_1819_;
}
else
{
lean_object* v___x_1835_; lean_object* v___x_1836_; 
v___x_1835_ = l_Lean_Expr_getAppNumArgs(v___y_1825_);
v___x_1836_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1835_, v___y_1825_);
lean_dec_ref_known(v___y_1825_, 2);
lean_dec(v___x_1835_);
v_f_1820_ = v___x_1832_;
v_args_1821_ = v___x_1836_;
v___y_1822_ = v___y_1758_;
goto v___jp_1819_;
}
}
case 10:
{
lean_object* v_data_1837_; lean_object* v_expr_1838_; lean_object* v___x_1839_; 
v_data_1837_ = lean_ctor_get(v___y_1825_, 0);
v_expr_1838_ = lean_ctor_get(v___y_1825_, 1);
lean_inc_ref(v_expr_1838_);
lean_inc_ref(v_post_1753_);
lean_inc_ref(v_pre_1752_);
v___x_1839_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1752_, v_post_1753_, v_usedLetOnly_1754_, v_skipConstInApp_1755_, v_skipInstances_1751_, v_expr_1838_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
if (lean_ptr_tag(v___x_1839_) == 0)
{
lean_object* v_a_1840_; size_t v___x_1841_; size_t v___x_1842_; uint8_t v___x_1843_; 
v_a_1840_ = lean_ctor_get(v___x_1839_, 0);
lean_inc(v_a_1840_);
lean_dec_ref_known(v___x_1839_, 1);
v___x_1841_ = lean_ptr_addr(v_expr_1838_);
v___x_1842_ = lean_ptr_addr(v_a_1840_);
v___x_1843_ = lean_usize_dec_eq(v___x_1841_, v___x_1842_);
if (v___x_1843_ == 0)
{
lean_object* v___x_1844_; lean_object* v___x_1845_; 
lean_inc(v_data_1837_);
lean_dec_ref_known(v___y_1825_, 2);
v___x_1844_ = l_Lean_Expr_mdata___override(v_data_1837_, v_a_1840_);
v___x_1845_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1752_, v_post_1753_, v_usedLetOnly_1754_, v_skipConstInApp_1755_, v_skipInstances_1751_, v___x_1844_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
return v___x_1845_;
}
else
{
lean_object* v___x_1846_; 
lean_dec(v_a_1840_);
v___x_1846_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1752_, v_post_1753_, v_usedLetOnly_1754_, v_skipConstInApp_1755_, v_skipInstances_1751_, v___y_1825_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
return v___x_1846_;
}
}
else
{
lean_dec_ref_known(v___y_1825_, 2);
lean_dec_ref(v_post_1753_);
lean_dec_ref(v_pre_1752_);
return v___x_1839_;
}
}
case 11:
{
lean_object* v_typeName_1847_; lean_object* v_idx_1848_; lean_object* v_struct_1849_; lean_object* v___x_1850_; 
v_typeName_1847_ = lean_ctor_get(v___y_1825_, 0);
v_idx_1848_ = lean_ctor_get(v___y_1825_, 1);
v_struct_1849_ = lean_ctor_get(v___y_1825_, 2);
lean_inc_ref(v_struct_1849_);
lean_inc_ref(v_post_1753_);
lean_inc_ref(v_pre_1752_);
v___x_1850_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1752_, v_post_1753_, v_usedLetOnly_1754_, v_skipConstInApp_1755_, v_skipInstances_1751_, v_struct_1849_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
if (lean_ptr_tag(v___x_1850_) == 0)
{
lean_object* v_a_1851_; size_t v___x_1852_; size_t v___x_1853_; uint8_t v___x_1854_; 
v_a_1851_ = lean_ctor_get(v___x_1850_, 0);
lean_inc(v_a_1851_);
lean_dec_ref_known(v___x_1850_, 1);
v___x_1852_ = lean_ptr_addr(v_struct_1849_);
v___x_1853_ = lean_ptr_addr(v_a_1851_);
v___x_1854_ = lean_usize_dec_eq(v___x_1852_, v___x_1853_);
if (v___x_1854_ == 0)
{
lean_object* v___x_1855_; lean_object* v___x_1856_; 
lean_inc(v_idx_1848_);
lean_inc(v_typeName_1847_);
lean_dec_ref_known(v___y_1825_, 3);
v___x_1855_ = l_Lean_Expr_proj___override(v_typeName_1847_, v_idx_1848_, v_a_1851_);
v___x_1856_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1752_, v_post_1753_, v_usedLetOnly_1754_, v_skipConstInApp_1755_, v_skipInstances_1751_, v___x_1855_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
return v___x_1856_;
}
else
{
lean_object* v___x_1857_; 
lean_dec(v_a_1851_);
v___x_1857_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1752_, v_post_1753_, v_usedLetOnly_1754_, v_skipConstInApp_1755_, v_skipInstances_1751_, v___y_1825_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
return v___x_1857_;
}
}
else
{
lean_dec_ref_known(v___y_1825_, 3);
lean_dec_ref(v_post_1753_);
lean_dec_ref(v_pre_1752_);
return v___x_1850_;
}
}
default: 
{
lean_object* v___x_1858_; 
v___x_1858_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1752_, v_post_1753_, v_usedLetOnly_1754_, v_skipConstInApp_1755_, v_skipInstances_1751_, v___y_1825_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
return v___x_1858_;
}
}
}
}
}
else
{
lean_object* v_a_1868_; lean_object* v___x_1870_; uint8_t v_isShared_1871_; uint8_t v_isSharedCheck_1875_; 
lean_dec_ref(v_e_1757_);
lean_dec_ref(v_post_1753_);
lean_dec_ref(v_pre_1752_);
v_a_1868_ = lean_ctor_get(v___x_1808_, 0);
v_isSharedCheck_1875_ = !lean_is_exclusive(v___x_1808_);
if (v_isSharedCheck_1875_ == 0)
{
v___x_1870_ = v___x_1808_;
v_isShared_1871_ = v_isSharedCheck_1875_;
goto v_resetjp_1869_;
}
else
{
lean_inc(v_a_1868_);
lean_dec(v___x_1808_);
v___x_1870_ = lean_box(0);
v_isShared_1871_ = v_isSharedCheck_1875_;
goto v_resetjp_1869_;
}
v_resetjp_1869_:
{
lean_object* v___x_1873_; 
if (v_isShared_1871_ == 0)
{
v___x_1873_ = v___x_1870_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1874_; 
v_reuseFailAlloc_1874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1874_, 0, v_a_1868_);
v___x_1873_ = v_reuseFailAlloc_1874_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
return v___x_1873_;
}
}
}
}
else
{
lean_object* v_a_1876_; lean_object* v___x_1878_; uint8_t v_isShared_1879_; uint8_t v_isSharedCheck_1883_; 
lean_dec_ref(v_e_1757_);
lean_dec_ref(v_post_1753_);
lean_dec_ref(v_pre_1752_);
v_a_1876_ = lean_ctor_get(v___x_1807_, 0);
v_isSharedCheck_1883_ = !lean_is_exclusive(v___x_1807_);
if (v_isSharedCheck_1883_ == 0)
{
v___x_1878_ = v___x_1807_;
v_isShared_1879_ = v_isSharedCheck_1883_;
goto v_resetjp_1877_;
}
else
{
lean_inc(v_a_1876_);
lean_dec(v___x_1807_);
v___x_1878_ = lean_box(0);
v_isShared_1879_ = v_isSharedCheck_1883_;
goto v_resetjp_1877_;
}
v_resetjp_1877_:
{
lean_object* v___x_1881_; 
if (v_isShared_1879_ == 0)
{
v___x_1881_ = v___x_1878_;
goto v_reusejp_1880_;
}
else
{
lean_object* v_reuseFailAlloc_1882_; 
v_reuseFailAlloc_1882_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1882_, 0, v_a_1876_);
v___x_1881_ = v_reuseFailAlloc_1882_;
goto v_reusejp_1880_;
}
v_reusejp_1880_:
{
return v___x_1881_;
}
}
}
v___jp_1764_:
{
if (v_skipInstances_1751_ == 0)
{
size_t v_sz_1768_; size_t v___x_1769_; lean_object* v___x_1770_; 
v_sz_1768_ = lean_array_size(v___y_1765_);
v___x_1769_ = ((size_t)0ULL);
lean_inc_ref(v_post_1753_);
lean_inc_ref(v_pre_1752_);
v___x_1770_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__10(v_pre_1752_, v_post_1753_, v_usedLetOnly_1754_, v_skipConstInApp_1755_, v_skipInstances_1751_, v_sz_1768_, v___x_1769_, v___y_1765_, v___y_1767_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
if (lean_ptr_tag(v___x_1770_) == 0)
{
lean_object* v_a_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; 
v_a_1771_ = lean_ctor_get(v___x_1770_, 0);
lean_inc(v_a_1771_);
lean_dec_ref_known(v___x_1770_, 1);
v___x_1772_ = l_Lean_mkAppN(v_f_1766_, v_a_1771_);
lean_dec(v_a_1771_);
v___x_1773_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1752_, v_post_1753_, v_usedLetOnly_1754_, v_skipConstInApp_1755_, v_skipInstances_1751_, v___x_1772_, v___y_1767_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
return v___x_1773_;
}
else
{
lean_object* v_a_1774_; lean_object* v___x_1776_; uint8_t v_isShared_1777_; uint8_t v_isSharedCheck_1781_; 
lean_dec_ref(v_f_1766_);
lean_dec_ref(v_post_1753_);
lean_dec_ref(v_pre_1752_);
v_a_1774_ = lean_ctor_get(v___x_1770_, 0);
v_isSharedCheck_1781_ = !lean_is_exclusive(v___x_1770_);
if (v_isSharedCheck_1781_ == 0)
{
v___x_1776_ = v___x_1770_;
v_isShared_1777_ = v_isSharedCheck_1781_;
goto v_resetjp_1775_;
}
else
{
lean_inc(v_a_1774_);
lean_dec(v___x_1770_);
v___x_1776_ = lean_box(0);
v_isShared_1777_ = v_isSharedCheck_1781_;
goto v_resetjp_1775_;
}
v_resetjp_1775_:
{
lean_object* v___x_1779_; 
if (v_isShared_1777_ == 0)
{
v___x_1779_ = v___x_1776_;
goto v_reusejp_1778_;
}
else
{
lean_object* v_reuseFailAlloc_1780_; 
v_reuseFailAlloc_1780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1780_, 0, v_a_1774_);
v___x_1779_ = v_reuseFailAlloc_1780_;
goto v_reusejp_1778_;
}
v_reusejp_1778_:
{
return v___x_1779_;
}
}
}
}
else
{
lean_object* v___x_1782_; lean_object* v___x_1783_; 
v___x_1782_ = lean_array_get_size(v___y_1765_);
lean_inc_ref(v_f_1766_);
v___x_1783_ = l_Lean_Meta_getFunInfoNArgs(v_f_1766_, v___x_1782_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
if (lean_ptr_tag(v___x_1783_) == 0)
{
lean_object* v_a_1784_; lean_object* v_paramInfo_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; 
v_a_1784_ = lean_ctor_get(v___x_1783_, 0);
lean_inc(v_a_1784_);
lean_dec_ref_known(v___x_1783_, 1);
v_paramInfo_1785_ = lean_ctor_get(v_a_1784_, 0);
lean_inc_ref(v_paramInfo_1785_);
lean_dec(v_a_1784_);
v___x_1786_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_post_1753_);
lean_inc_ref(v_pre_1752_);
v___x_1787_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg(v___x_1782_, v_paramInfo_1785_, v_pre_1752_, v_post_1753_, v_usedLetOnly_1754_, v_skipConstInApp_1755_, v_skipInstances_1751_, v___x_1786_, v___y_1765_, v___y_1767_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
lean_dec_ref(v_paramInfo_1785_);
if (lean_ptr_tag(v___x_1787_) == 0)
{
lean_object* v_a_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; 
v_a_1788_ = lean_ctor_get(v___x_1787_, 0);
lean_inc(v_a_1788_);
lean_dec_ref_known(v___x_1787_, 1);
v___x_1789_ = l_Lean_mkAppN(v_f_1766_, v_a_1788_);
lean_dec(v_a_1788_);
v___x_1790_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1752_, v_post_1753_, v_usedLetOnly_1754_, v_skipConstInApp_1755_, v_skipInstances_1751_, v___x_1789_, v___y_1767_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
return v___x_1790_;
}
else
{
lean_object* v_a_1791_; lean_object* v___x_1793_; uint8_t v_isShared_1794_; uint8_t v_isSharedCheck_1798_; 
lean_dec_ref(v_f_1766_);
lean_dec_ref(v_post_1753_);
lean_dec_ref(v_pre_1752_);
v_a_1791_ = lean_ctor_get(v___x_1787_, 0);
v_isSharedCheck_1798_ = !lean_is_exclusive(v___x_1787_);
if (v_isSharedCheck_1798_ == 0)
{
v___x_1793_ = v___x_1787_;
v_isShared_1794_ = v_isSharedCheck_1798_;
goto v_resetjp_1792_;
}
else
{
lean_inc(v_a_1791_);
lean_dec(v___x_1787_);
v___x_1793_ = lean_box(0);
v_isShared_1794_ = v_isSharedCheck_1798_;
goto v_resetjp_1792_;
}
v_resetjp_1792_:
{
lean_object* v___x_1796_; 
if (v_isShared_1794_ == 0)
{
v___x_1796_ = v___x_1793_;
goto v_reusejp_1795_;
}
else
{
lean_object* v_reuseFailAlloc_1797_; 
v_reuseFailAlloc_1797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1797_, 0, v_a_1791_);
v___x_1796_ = v_reuseFailAlloc_1797_;
goto v_reusejp_1795_;
}
v_reusejp_1795_:
{
return v___x_1796_;
}
}
}
}
else
{
lean_object* v_a_1799_; lean_object* v___x_1801_; uint8_t v_isShared_1802_; uint8_t v_isSharedCheck_1806_; 
lean_dec_ref(v_f_1766_);
lean_dec_ref(v___y_1765_);
lean_dec_ref(v_post_1753_);
lean_dec_ref(v_pre_1752_);
v_a_1799_ = lean_ctor_get(v___x_1783_, 0);
v_isSharedCheck_1806_ = !lean_is_exclusive(v___x_1783_);
if (v_isSharedCheck_1806_ == 0)
{
v___x_1801_ = v___x_1783_;
v_isShared_1802_ = v_isSharedCheck_1806_;
goto v_resetjp_1800_;
}
else
{
lean_inc(v_a_1799_);
lean_dec(v___x_1783_);
v___x_1801_ = lean_box(0);
v_isShared_1802_ = v_isSharedCheck_1806_;
goto v_resetjp_1800_;
}
v_resetjp_1800_:
{
lean_object* v___x_1804_; 
if (v_isShared_1802_ == 0)
{
v___x_1804_ = v___x_1801_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1805_; 
v_reuseFailAlloc_1805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1805_, 0, v_a_1799_);
v___x_1804_ = v_reuseFailAlloc_1805_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
return v___x_1804_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___boxed(lean_object* v_skipInstances_1884_, lean_object* v_pre_1885_, lean_object* v_post_1886_, lean_object* v_usedLetOnly_1887_, lean_object* v_skipConstInApp_1888_, lean_object* v___x_1889_, lean_object* v_e_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_){
_start:
{
uint8_t v_skipInstances_boxed_1897_; uint8_t v_usedLetOnly_boxed_1898_; uint8_t v_skipConstInApp_boxed_1899_; lean_object* v_res_1900_; 
v_skipInstances_boxed_1897_ = lean_unbox(v_skipInstances_1884_);
v_usedLetOnly_boxed_1898_ = lean_unbox(v_usedLetOnly_1887_);
v_skipConstInApp_boxed_1899_ = lean_unbox(v_skipConstInApp_1888_);
v_res_1900_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1(v_skipInstances_boxed_1897_, v_pre_1885_, v_post_1886_, v_usedLetOnly_boxed_1898_, v_skipConstInApp_boxed_1899_, v___x_1889_, v_e_1890_, v___y_1891_, v___y_1892_, v___y_1893_, v___y_1894_, v___y_1895_);
lean_dec(v___y_1895_);
lean_dec_ref(v___y_1894_);
lean_dec(v___y_1893_);
lean_dec_ref(v___y_1892_);
lean_dec(v___y_1891_);
return v_res_1900_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(lean_object* v_pre_1901_, lean_object* v_post_1902_, uint8_t v_usedLetOnly_1903_, uint8_t v_skipConstInApp_1904_, uint8_t v_skipInstances_1905_, lean_object* v_e_1906_, lean_object* v_a_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_){
_start:
{
lean_object* v___x_1913_; lean_object* v___x_1914_; 
lean_inc(v_a_1907_);
v___x_1913_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1913_, 0, lean_box(0));
lean_closure_set(v___x_1913_, 1, lean_box(0));
lean_closure_set(v___x_1913_, 2, v_a_1907_);
v___x_1914_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0(lean_box(0), v___x_1913_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_);
if (lean_ptr_tag(v___x_1914_) == 0)
{
lean_object* v_a_1915_; lean_object* v___x_1917_; uint8_t v_isShared_1918_; uint8_t v_isSharedCheck_1949_; 
v_a_1915_ = lean_ctor_get(v___x_1914_, 0);
v_isSharedCheck_1949_ = !lean_is_exclusive(v___x_1914_);
if (v_isSharedCheck_1949_ == 0)
{
v___x_1917_ = v___x_1914_;
v_isShared_1918_ = v_isSharedCheck_1949_;
goto v_resetjp_1916_;
}
else
{
lean_inc(v_a_1915_);
lean_dec(v___x_1914_);
v___x_1917_ = lean_box(0);
v_isShared_1918_ = v_isSharedCheck_1949_;
goto v_resetjp_1916_;
}
v_resetjp_1916_:
{
lean_object* v___x_1919_; 
v___x_1919_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg(v_a_1915_, v_e_1906_);
lean_dec(v_a_1915_);
if (!lean_is_scalar(v___x_1919_))
{
lean_object* v_val_1945_; lean_object* v___x_1947_; 
lean_dec_ref(v_e_1906_);
lean_dec_ref(v_post_1902_);
lean_dec_ref(v_pre_1901_);
v_val_1945_ = lean_ctor_get(v___x_1919_, 0);
lean_inc(v_val_1945_);
lean_dec_ref_known(v___x_1919_, 1);
if (v_isShared_1918_ == 0)
{
lean_ctor_set(v___x_1917_, 0, v_val_1945_);
v___x_1947_ = v___x_1917_;
goto v_reusejp_1946_;
}
else
{
lean_object* v_reuseFailAlloc_1948_; 
v_reuseFailAlloc_1948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1948_, 0, v_val_1945_);
v___x_1947_ = v_reuseFailAlloc_1948_;
goto v_reusejp_1946_;
}
v_reusejp_1946_:
{
return v___x_1947_;
}
}
else
{
lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___f_1924_; lean_object* v___x_1925_; 
lean_del_object(v___x_1917_);
v___x_1920_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___closed__0));
v___x_1921_ = lean_box(v_skipInstances_1905_);
v___x_1922_ = lean_box(v_usedLetOnly_1903_);
v___x_1923_ = lean_box(v_skipConstInApp_1904_);
lean_inc_ref(v_e_1906_);
v___f_1924_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___boxed), 13, 7);
lean_closure_set(v___f_1924_, 0, v___x_1921_);
lean_closure_set(v___f_1924_, 1, v_pre_1901_);
lean_closure_set(v___f_1924_, 2, v_post_1902_);
lean_closure_set(v___f_1924_, 3, v___x_1922_);
lean_closure_set(v___f_1924_, 4, v___x_1923_);
lean_closure_set(v___f_1924_, 5, v___x_1920_);
lean_closure_set(v___f_1924_, 6, v_e_1906_);
v___x_1925_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg(v___f_1924_, v_a_1907_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_);
if (lean_ptr_tag(v___x_1925_) == 0)
{
lean_object* v_a_1926_; lean_object* v___f_1927_; lean_object* v___x_1928_; 
v_a_1926_ = lean_ctor_get(v___x_1925_, 0);
lean_inc_n(v_a_1926_, 2);
lean_dec_ref_known(v___x_1925_, 1);
lean_inc(v_a_1907_);
v___f_1927_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__2___boxed), 4, 3);
lean_closure_set(v___f_1927_, 0, v_a_1907_);
lean_closure_set(v___f_1927_, 1, v_e_1906_);
lean_closure_set(v___f_1927_, 2, v_a_1926_);
v___x_1928_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0(lean_box(0), v___f_1927_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_);
if (lean_ptr_tag(v___x_1928_) == 0)
{
lean_object* v___x_1930_; uint8_t v_isShared_1931_; uint8_t v_isSharedCheck_1935_; 
v_isSharedCheck_1935_ = !lean_is_exclusive(v___x_1928_);
if (v_isSharedCheck_1935_ == 0)
{
lean_object* v_unused_1936_; 
v_unused_1936_ = lean_ctor_get(v___x_1928_, 0);
lean_dec(v_unused_1936_);
v___x_1930_ = v___x_1928_;
v_isShared_1931_ = v_isSharedCheck_1935_;
goto v_resetjp_1929_;
}
else
{
lean_dec(v___x_1928_);
v___x_1930_ = lean_box(0);
v_isShared_1931_ = v_isSharedCheck_1935_;
goto v_resetjp_1929_;
}
v_resetjp_1929_:
{
lean_object* v___x_1933_; 
if (v_isShared_1931_ == 0)
{
lean_ctor_set(v___x_1930_, 0, v_a_1926_);
v___x_1933_ = v___x_1930_;
goto v_reusejp_1932_;
}
else
{
lean_object* v_reuseFailAlloc_1934_; 
v_reuseFailAlloc_1934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1934_, 0, v_a_1926_);
v___x_1933_ = v_reuseFailAlloc_1934_;
goto v_reusejp_1932_;
}
v_reusejp_1932_:
{
return v___x_1933_;
}
}
}
else
{
lean_object* v_a_1937_; lean_object* v___x_1939_; uint8_t v_isShared_1940_; uint8_t v_isSharedCheck_1944_; 
lean_dec(v_a_1926_);
v_a_1937_ = lean_ctor_get(v___x_1928_, 0);
v_isSharedCheck_1944_ = !lean_is_exclusive(v___x_1928_);
if (v_isSharedCheck_1944_ == 0)
{
v___x_1939_ = v___x_1928_;
v_isShared_1940_ = v_isSharedCheck_1944_;
goto v_resetjp_1938_;
}
else
{
lean_inc(v_a_1937_);
lean_dec(v___x_1928_);
v___x_1939_ = lean_box(0);
v_isShared_1940_ = v_isSharedCheck_1944_;
goto v_resetjp_1938_;
}
v_resetjp_1938_:
{
lean_object* v___x_1942_; 
if (v_isShared_1940_ == 0)
{
v___x_1942_ = v___x_1939_;
goto v_reusejp_1941_;
}
else
{
lean_object* v_reuseFailAlloc_1943_; 
v_reuseFailAlloc_1943_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1943_, 0, v_a_1937_);
v___x_1942_ = v_reuseFailAlloc_1943_;
goto v_reusejp_1941_;
}
v_reusejp_1941_:
{
return v___x_1942_;
}
}
}
}
else
{
lean_dec_ref(v_e_1906_);
return v___x_1925_;
}
}
}
}
else
{
lean_object* v_a_1950_; lean_object* v___x_1952_; uint8_t v_isShared_1953_; uint8_t v_isSharedCheck_1957_; 
lean_dec_ref(v_e_1906_);
lean_dec_ref(v_post_1902_);
lean_dec_ref(v_pre_1901_);
v_a_1950_ = lean_ctor_get(v___x_1914_, 0);
v_isSharedCheck_1957_ = !lean_is_exclusive(v___x_1914_);
if (v_isSharedCheck_1957_ == 0)
{
v___x_1952_ = v___x_1914_;
v_isShared_1953_ = v_isSharedCheck_1957_;
goto v_resetjp_1951_;
}
else
{
lean_inc(v_a_1950_);
lean_dec(v___x_1914_);
v___x_1952_ = lean_box(0);
v_isShared_1953_ = v_isSharedCheck_1957_;
goto v_resetjp_1951_;
}
v_resetjp_1951_:
{
lean_object* v___x_1955_; 
if (v_isShared_1953_ == 0)
{
v___x_1955_ = v___x_1952_;
goto v_reusejp_1954_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v_a_1950_);
v___x_1955_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1954_;
}
v_reusejp_1954_:
{
return v___x_1955_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13(lean_object* v_pre_1958_, lean_object* v_post_1959_, uint8_t v_usedLetOnly_1960_, uint8_t v_skipConstInApp_1961_, uint8_t v_skipInstances_1962_, lean_object* v_fvars_1963_, lean_object* v_e_1964_, lean_object* v_a_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_, lean_object* v___y_1969_){
_start:
{
if (lean_ptr_tag(v_e_1964_) == 7)
{
lean_object* v_binderName_1971_; lean_object* v_binderType_1972_; lean_object* v_body_1973_; uint8_t v_binderInfo_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___f_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; 
v_binderName_1971_ = lean_ctor_get(v_e_1964_, 0);
lean_inc(v_binderName_1971_);
v_binderType_1972_ = lean_ctor_get(v_e_1964_, 1);
lean_inc_ref(v_binderType_1972_);
v_body_1973_ = lean_ctor_get(v_e_1964_, 2);
lean_inc_ref(v_body_1973_);
v_binderInfo_1974_ = lean_ctor_get_uint8(v_e_1964_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1964_, 3);
v___x_1975_ = lean_box(v_usedLetOnly_1960_);
v___x_1976_ = lean_box(v_skipConstInApp_1961_);
v___x_1977_ = lean_box(v_skipInstances_1962_);
lean_inc_ref(v_post_1959_);
lean_inc_ref(v_pre_1958_);
lean_inc_ref(v_fvars_1963_);
v___f_1978_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___lam__0___boxed), 14, 7);
lean_closure_set(v___f_1978_, 0, v_fvars_1963_);
lean_closure_set(v___f_1978_, 1, v_pre_1958_);
lean_closure_set(v___f_1978_, 2, v_post_1959_);
lean_closure_set(v___f_1978_, 3, v___x_1975_);
lean_closure_set(v___f_1978_, 4, v___x_1976_);
lean_closure_set(v___f_1978_, 5, v___x_1977_);
lean_closure_set(v___f_1978_, 6, v_body_1973_);
v___x_1979_ = lean_expr_instantiate_rev(v_binderType_1972_, v_fvars_1963_);
lean_dec_ref(v_fvars_1963_);
lean_dec_ref(v_binderType_1972_);
v___x_1980_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1958_, v_post_1959_, v_usedLetOnly_1960_, v_skipConstInApp_1961_, v_skipInstances_1962_, v___x_1979_, v_a_1965_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_);
if (lean_ptr_tag(v___x_1980_) == 0)
{
lean_object* v_a_1981_; uint8_t v___x_1982_; lean_object* v___x_1983_; 
v_a_1981_ = lean_ctor_get(v___x_1980_, 0);
lean_inc(v_a_1981_);
lean_dec_ref_known(v___x_1980_, 1);
v___x_1982_ = 0;
v___x_1983_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(v_binderName_1971_, v_binderInfo_1974_, v_a_1981_, v___f_1978_, v___x_1982_, v_a_1965_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_);
return v___x_1983_;
}
else
{
lean_dec_ref(v___f_1978_);
lean_dec(v_binderName_1971_);
return v___x_1980_;
}
}
else
{
lean_object* v___x_1984_; lean_object* v___x_1985_; 
v___x_1984_ = lean_expr_instantiate_rev(v_e_1964_, v_fvars_1963_);
lean_dec_ref(v_e_1964_);
lean_inc_ref(v_post_1959_);
lean_inc_ref(v_pre_1958_);
v___x_1985_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1958_, v_post_1959_, v_usedLetOnly_1960_, v_skipConstInApp_1961_, v_skipInstances_1962_, v___x_1984_, v_a_1965_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_);
if (lean_ptr_tag(v___x_1985_) == 0)
{
lean_object* v_a_1986_; uint8_t v___x_1987_; uint8_t v___x_1988_; uint8_t v___x_1989_; lean_object* v___x_1990_; 
v_a_1986_ = lean_ctor_get(v___x_1985_, 0);
lean_inc(v_a_1986_);
lean_dec_ref_known(v___x_1985_, 1);
v___x_1987_ = 0;
v___x_1988_ = 1;
v___x_1989_ = 1;
v___x_1990_ = l_Lean_Meta_mkForallFVars(v_fvars_1963_, v_a_1986_, v___x_1987_, v_usedLetOnly_1960_, v___x_1988_, v___x_1989_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_);
lean_dec_ref(v_fvars_1963_);
if (lean_ptr_tag(v___x_1990_) == 0)
{
lean_object* v_a_1991_; lean_object* v___x_1992_; 
v_a_1991_ = lean_ctor_get(v___x_1990_, 0);
lean_inc(v_a_1991_);
lean_dec_ref_known(v___x_1990_, 1);
v___x_1992_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1958_, v_post_1959_, v_usedLetOnly_1960_, v_skipConstInApp_1961_, v_skipInstances_1962_, v_a_1991_, v_a_1965_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_);
return v___x_1992_;
}
else
{
lean_dec_ref(v_post_1959_);
lean_dec_ref(v_pre_1958_);
return v___x_1990_;
}
}
else
{
lean_dec_ref(v_fvars_1963_);
lean_dec_ref(v_post_1959_);
lean_dec_ref(v_pre_1958_);
return v___x_1985_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___lam__0(lean_object* v_fvars_1993_, lean_object* v_pre_1994_, lean_object* v_post_1995_, uint8_t v_usedLetOnly_1996_, uint8_t v_skipConstInApp_1997_, uint8_t v_skipInstances_1998_, lean_object* v_body_1999_, lean_object* v_x_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_){
_start:
{
lean_object* v___x_2007_; lean_object* v___x_2008_; 
v___x_2007_ = lean_array_push(v_fvars_1993_, v_x_2000_);
v___x_2008_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13(v_pre_1994_, v_post_1995_, v_usedLetOnly_1996_, v_skipConstInApp_1997_, v_skipInstances_1998_, v___x_2007_, v_body_1999_, v___y_2001_, v___y_2002_, v___y_2003_, v___y_2004_, v___y_2005_);
return v___x_2008_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11___boxed(lean_object* v_pre_2009_, lean_object* v_post_2010_, lean_object* v_usedLetOnly_2011_, lean_object* v_skipConstInApp_2012_, lean_object* v_skipInstances_2013_, lean_object* v_e_2014_, lean_object* v_a_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_){
_start:
{
uint8_t v_usedLetOnly_boxed_2021_; uint8_t v_skipConstInApp_boxed_2022_; uint8_t v_skipInstances_boxed_2023_; lean_object* v_res_2024_; 
v_usedLetOnly_boxed_2021_ = lean_unbox(v_usedLetOnly_2011_);
v_skipConstInApp_boxed_2022_ = lean_unbox(v_skipConstInApp_2012_);
v_skipInstances_boxed_2023_ = lean_unbox(v_skipInstances_2013_);
v_res_2024_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_2009_, v_post_2010_, v_usedLetOnly_boxed_2021_, v_skipConstInApp_boxed_2022_, v_skipInstances_boxed_2023_, v_e_2014_, v_a_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_);
lean_dec(v___y_2019_);
lean_dec_ref(v___y_2018_);
lean_dec(v___y_2017_);
lean_dec_ref(v___y_2016_);
lean_dec(v_a_2015_);
return v_res_2024_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__10___boxed(lean_object* v_pre_2025_, lean_object* v_post_2026_, lean_object* v_usedLetOnly_2027_, lean_object* v_skipConstInApp_2028_, lean_object* v_skipInstances_2029_, lean_object* v_sz_2030_, lean_object* v_i_2031_, lean_object* v_bs_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_){
_start:
{
uint8_t v_usedLetOnly_boxed_2039_; uint8_t v_skipConstInApp_boxed_2040_; uint8_t v_skipInstances_boxed_2041_; size_t v_sz_boxed_2042_; size_t v_i_boxed_2043_; lean_object* v_res_2044_; 
v_usedLetOnly_boxed_2039_ = lean_unbox(v_usedLetOnly_2027_);
v_skipConstInApp_boxed_2040_ = lean_unbox(v_skipConstInApp_2028_);
v_skipInstances_boxed_2041_ = lean_unbox(v_skipInstances_2029_);
v_sz_boxed_2042_ = lean_unbox_usize(v_sz_2030_);
lean_dec(v_sz_2030_);
v_i_boxed_2043_ = lean_unbox_usize(v_i_2031_);
lean_dec(v_i_2031_);
v_res_2044_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__10(v_pre_2025_, v_post_2026_, v_usedLetOnly_boxed_2039_, v_skipConstInApp_boxed_2040_, v_skipInstances_boxed_2041_, v_sz_boxed_2042_, v_i_boxed_2043_, v_bs_2032_, v___y_2033_, v___y_2034_, v___y_2035_, v___y_2036_, v___y_2037_);
lean_dec(v___y_2037_);
lean_dec_ref(v___y_2036_);
lean_dec(v___y_2035_);
lean_dec_ref(v___y_2034_);
lean_dec(v___y_2033_);
return v_res_2044_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___boxed(lean_object* v_pre_2045_, lean_object* v_post_2046_, lean_object* v_usedLetOnly_2047_, lean_object* v_skipConstInApp_2048_, lean_object* v_skipInstances_2049_, lean_object* v_e_2050_, lean_object* v_a_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_){
_start:
{
uint8_t v_usedLetOnly_boxed_2057_; uint8_t v_skipConstInApp_boxed_2058_; uint8_t v_skipInstances_boxed_2059_; lean_object* v_res_2060_; 
v_usedLetOnly_boxed_2057_ = lean_unbox(v_usedLetOnly_2047_);
v_skipConstInApp_boxed_2058_ = lean_unbox(v_skipConstInApp_2048_);
v_skipInstances_boxed_2059_ = lean_unbox(v_skipInstances_2049_);
v_res_2060_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_2045_, v_post_2046_, v_usedLetOnly_boxed_2057_, v_skipConstInApp_boxed_2058_, v_skipInstances_boxed_2059_, v_e_2050_, v_a_2051_, v___y_2052_, v___y_2053_, v___y_2054_, v___y_2055_);
lean_dec(v___y_2055_);
lean_dec_ref(v___y_2054_);
lean_dec(v___y_2053_);
lean_dec_ref(v___y_2052_);
lean_dec(v_a_2051_);
return v_res_2060_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___boxed(lean_object* v_pre_2061_, lean_object* v_post_2062_, lean_object* v_usedLetOnly_2063_, lean_object* v_skipConstInApp_2064_, lean_object* v_skipInstances_2065_, lean_object* v_fvars_2066_, lean_object* v_e_2067_, lean_object* v_a_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_){
_start:
{
uint8_t v_usedLetOnly_boxed_2074_; uint8_t v_skipConstInApp_boxed_2075_; uint8_t v_skipInstances_boxed_2076_; lean_object* v_res_2077_; 
v_usedLetOnly_boxed_2074_ = lean_unbox(v_usedLetOnly_2063_);
v_skipConstInApp_boxed_2075_ = lean_unbox(v_skipConstInApp_2064_);
v_skipInstances_boxed_2076_ = lean_unbox(v_skipInstances_2065_);
v_res_2077_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13(v_pre_2061_, v_post_2062_, v_usedLetOnly_boxed_2074_, v_skipConstInApp_boxed_2075_, v_skipInstances_boxed_2076_, v_fvars_2066_, v_e_2067_, v_a_2068_, v___y_2069_, v___y_2070_, v___y_2071_, v___y_2072_);
lean_dec(v___y_2072_);
lean_dec_ref(v___y_2071_);
lean_dec(v___y_2070_);
lean_dec_ref(v___y_2069_);
lean_dec(v_a_2068_);
return v_res_2077_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___boxed(lean_object* v_pre_2078_, lean_object* v_post_2079_, lean_object* v_usedLetOnly_2080_, lean_object* v_skipConstInApp_2081_, lean_object* v_skipInstances_2082_, lean_object* v_fvars_2083_, lean_object* v_e_2084_, lean_object* v_a_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_){
_start:
{
uint8_t v_usedLetOnly_boxed_2091_; uint8_t v_skipConstInApp_boxed_2092_; uint8_t v_skipInstances_boxed_2093_; lean_object* v_res_2094_; 
v_usedLetOnly_boxed_2091_ = lean_unbox(v_usedLetOnly_2080_);
v_skipConstInApp_boxed_2092_ = lean_unbox(v_skipConstInApp_2081_);
v_skipInstances_boxed_2093_ = lean_unbox(v_skipInstances_2082_);
v_res_2094_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14(v_pre_2078_, v_post_2079_, v_usedLetOnly_boxed_2091_, v_skipConstInApp_boxed_2092_, v_skipInstances_boxed_2093_, v_fvars_2083_, v_e_2084_, v_a_2085_, v___y_2086_, v___y_2087_, v___y_2088_, v___y_2089_);
lean_dec(v___y_2089_);
lean_dec_ref(v___y_2088_);
lean_dec(v___y_2087_);
lean_dec_ref(v___y_2086_);
lean_dec(v_a_2085_);
return v_res_2094_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___boxed(lean_object* v_pre_2095_, lean_object* v_post_2096_, lean_object* v_usedLetOnly_2097_, lean_object* v_skipConstInApp_2098_, lean_object* v_skipInstances_2099_, lean_object* v_fvars_2100_, lean_object* v_e_2101_, lean_object* v_a_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_){
_start:
{
uint8_t v_usedLetOnly_boxed_2108_; uint8_t v_skipConstInApp_boxed_2109_; uint8_t v_skipInstances_boxed_2110_; lean_object* v_res_2111_; 
v_usedLetOnly_boxed_2108_ = lean_unbox(v_usedLetOnly_2097_);
v_skipConstInApp_boxed_2109_ = lean_unbox(v_skipConstInApp_2098_);
v_skipInstances_boxed_2110_ = lean_unbox(v_skipInstances_2099_);
v_res_2111_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15(v_pre_2095_, v_post_2096_, v_usedLetOnly_boxed_2108_, v_skipConstInApp_boxed_2109_, v_skipInstances_boxed_2110_, v_fvars_2100_, v_e_2101_, v_a_2102_, v___y_2103_, v___y_2104_, v___y_2105_, v___y_2106_);
lean_dec(v___y_2106_);
lean_dec_ref(v___y_2105_);
lean_dec(v___y_2104_);
lean_dec_ref(v___y_2103_);
lean_dec(v_a_2102_);
return v_res_2111_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___boxed(lean_object* v_upperBound_2112_, lean_object* v___x_2113_, lean_object* v_pre_2114_, lean_object* v_post_2115_, lean_object* v_usedLetOnly_2116_, lean_object* v_skipConstInApp_2117_, lean_object* v_skipInstances_2118_, lean_object* v_a_2119_, lean_object* v_b_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_){
_start:
{
uint8_t v_usedLetOnly_boxed_2127_; uint8_t v_skipConstInApp_boxed_2128_; uint8_t v_skipInstances_boxed_2129_; lean_object* v_res_2130_; 
v_usedLetOnly_boxed_2127_ = lean_unbox(v_usedLetOnly_2116_);
v_skipConstInApp_boxed_2128_ = lean_unbox(v_skipConstInApp_2117_);
v_skipInstances_boxed_2129_ = lean_unbox(v_skipInstances_2118_);
v_res_2130_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg(v_upperBound_2112_, v___x_2113_, v_pre_2114_, v_post_2115_, v_usedLetOnly_boxed_2127_, v_skipConstInApp_boxed_2128_, v_skipInstances_boxed_2129_, v_a_2119_, v_b_2120_, v___y_2121_, v___y_2122_, v___y_2123_, v___y_2124_, v___y_2125_);
lean_dec(v___y_2125_);
lean_dec_ref(v___y_2124_);
lean_dec(v___y_2123_);
lean_dec_ref(v___y_2122_);
lean_dec(v___y_2121_);
lean_dec_ref(v___x_2113_);
lean_dec(v_upperBound_2112_);
return v_res_2130_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___closed__0(void){
_start:
{
lean_object* v___x_2131_; lean_object* v___x_2132_; 
v___x_2131_ = lean_obj_once(&l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2, &l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2_once, _init_l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2);
v___x_2132_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_2132_, 0, lean_box(0));
lean_closure_set(v___x_2132_, 1, lean_box(0));
lean_closure_set(v___x_2132_, 2, v___x_2131_);
return v___x_2132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7(lean_object* v_input_2133_, lean_object* v_pre_2134_, lean_object* v_post_2135_, uint8_t v_usedLetOnly_2136_, uint8_t v_skipConstInApp_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_){
_start:
{
uint8_t v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v_a_2146_; lean_object* v___x_2147_; 
v___x_2143_ = 0;
v___x_2144_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___closed__0, &l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___closed__0_once, _init_l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___closed__0);
v___x_2145_ = l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0(lean_box(0), v___x_2144_, v___y_2138_, v___y_2139_, v___y_2140_, v___y_2141_);
v_a_2146_ = lean_ctor_get(v___x_2145_, 0);
lean_inc(v_a_2146_);
lean_dec_ref(v___x_2145_);
v___x_2147_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_2134_, v_post_2135_, v_usedLetOnly_2136_, v_skipConstInApp_2137_, v___x_2143_, v_input_2133_, v_a_2146_, v___y_2138_, v___y_2139_, v___y_2140_, v___y_2141_);
if (lean_ptr_tag(v___x_2147_) == 0)
{
lean_object* v_a_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2152_; uint8_t v_isShared_2153_; uint8_t v_isSharedCheck_2157_; 
v_a_2148_ = lean_ctor_get(v___x_2147_, 0);
lean_inc(v_a_2148_);
lean_dec_ref_known(v___x_2147_, 1);
v___x_2149_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2149_, 0, lean_box(0));
lean_closure_set(v___x_2149_, 1, lean_box(0));
lean_closure_set(v___x_2149_, 2, v_a_2146_);
v___x_2150_ = l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0(lean_box(0), v___x_2149_, v___y_2138_, v___y_2139_, v___y_2140_, v___y_2141_);
v_isSharedCheck_2157_ = !lean_is_exclusive(v___x_2150_);
if (v_isSharedCheck_2157_ == 0)
{
lean_object* v_unused_2158_; 
v_unused_2158_ = lean_ctor_get(v___x_2150_, 0);
lean_dec(v_unused_2158_);
v___x_2152_ = v___x_2150_;
v_isShared_2153_ = v_isSharedCheck_2157_;
goto v_resetjp_2151_;
}
else
{
lean_dec(v___x_2150_);
v___x_2152_ = lean_box(0);
v_isShared_2153_ = v_isSharedCheck_2157_;
goto v_resetjp_2151_;
}
v_resetjp_2151_:
{
lean_object* v___x_2155_; 
if (v_isShared_2153_ == 0)
{
lean_ctor_set(v___x_2152_, 0, v_a_2148_);
v___x_2155_ = v___x_2152_;
goto v_reusejp_2154_;
}
else
{
lean_object* v_reuseFailAlloc_2156_; 
v_reuseFailAlloc_2156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2156_, 0, v_a_2148_);
v___x_2155_ = v_reuseFailAlloc_2156_;
goto v_reusejp_2154_;
}
v_reusejp_2154_:
{
return v___x_2155_;
}
}
}
else
{
lean_dec(v_a_2146_);
return v___x_2147_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___boxed(lean_object* v_input_2159_, lean_object* v_pre_2160_, lean_object* v_post_2161_, lean_object* v_usedLetOnly_2162_, lean_object* v_skipConstInApp_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_){
_start:
{
uint8_t v_usedLetOnly_boxed_2169_; uint8_t v_skipConstInApp_boxed_2170_; lean_object* v_res_2171_; 
v_usedLetOnly_boxed_2169_ = lean_unbox(v_usedLetOnly_2162_);
v_skipConstInApp_boxed_2170_ = lean_unbox(v_skipConstInApp_2163_);
v_res_2171_ = l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7(v_input_2159_, v_pre_2160_, v_post_2161_, v_usedLetOnly_boxed_2169_, v_skipConstInApp_boxed_2170_, v___y_2164_, v___y_2165_, v___y_2166_, v___y_2167_);
lean_dec(v___y_2167_);
lean_dec_ref(v___y_2166_);
lean_dec(v___y_2165_);
lean_dec_ref(v___y_2164_);
return v_res_2171_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Elab_getFixedParamsInfo_spec__3(lean_object* v___x_2172_, lean_object* v_as_2173_, lean_object* v_j_2174_){
_start:
{
lean_object* v___x_2175_; uint8_t v___x_2176_; 
v___x_2175_ = lean_array_get_size(v_as_2173_);
v___x_2176_ = lean_nat_dec_lt(v_j_2174_, v___x_2175_);
if (v___x_2176_ == 0)
{
lean_object* v___x_2177_; 
lean_dec(v_j_2174_);
v___x_2177_ = lean_box(0);
return v___x_2177_;
}
else
{
lean_object* v___x_2178_; lean_object* v_declName_2179_; uint8_t v___x_2180_; 
v___x_2178_ = lean_array_fget_borrowed(v_as_2173_, v_j_2174_);
v_declName_2179_ = lean_ctor_get(v___x_2178_, 3);
v___x_2180_ = lean_name_eq(v_declName_2179_, v___x_2172_);
if (v___x_2180_ == 0)
{
lean_object* v___x_2181_; lean_object* v___x_2182_; 
v___x_2181_ = lean_unsigned_to_nat(1u);
v___x_2182_ = lean_nat_add(v_j_2174_, v___x_2181_);
lean_dec(v_j_2174_);
v_j_2174_ = v___x_2182_;
goto _start;
}
else
{
lean_object* v___x_2184_; 
v___x_2184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2184_, 0, v_j_2174_);
return v___x_2184_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Elab_getFixedParamsInfo_spec__3___boxed(lean_object* v___x_2185_, lean_object* v_as_2186_, lean_object* v_j_2187_){
_start:
{
lean_object* v_res_2188_; 
v_res_2188_ = l_Array_findIdx_x3f_loop___at___00Lean_Elab_getFixedParamsInfo_spec__3(v___x_2185_, v_as_2186_, v_j_2187_);
lean_dec_ref(v_as_2186_);
lean_dec(v___x_2185_);
return v_res_2188_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2_spec__2(lean_object* v_msgData_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_){
_start:
{
lean_object* v___x_2195_; lean_object* v_env_2196_; uint8_t v___x_2197_; lean_object* v_env_2198_; lean_object* v___x_2199_; lean_object* v_toCold_2200_; lean_object* v_mctx_2201_; lean_object* v_lctx_2202_; lean_object* v_options_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; 
v___x_2195_ = lean_st_ref_get(v___y_2193_);
v_env_2196_ = lean_ctor_get(v___x_2195_, 0);
lean_inc_ref(v_env_2196_);
lean_dec(v___x_2195_);
v___x_2197_ = 0;
v_env_2198_ = l_Lean_Environment_setRecordingDeps(v_env_2196_, v___x_2197_);
v___x_2199_ = lean_st_ref_get(v___y_2191_);
v_toCold_2200_ = lean_ctor_get(v___y_2192_, 0);
v_mctx_2201_ = lean_ctor_get(v___x_2199_, 0);
lean_inc_ref(v_mctx_2201_);
lean_dec(v___x_2199_);
v_lctx_2202_ = lean_ctor_get(v___y_2190_, 2);
v_options_2203_ = lean_ctor_get(v_toCold_2200_, 2);
lean_inc_ref(v_options_2203_);
lean_inc_ref(v_lctx_2202_);
v___x_2204_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2204_, 0, v_env_2198_);
lean_ctor_set(v___x_2204_, 1, v_mctx_2201_);
lean_ctor_set(v___x_2204_, 2, v_lctx_2202_);
lean_ctor_set(v___x_2204_, 3, v_options_2203_);
v___x_2205_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2205_, 0, v___x_2204_);
lean_ctor_set(v___x_2205_, 1, v_msgData_2189_);
v___x_2206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2206_, 0, v___x_2205_);
return v___x_2206_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2_spec__2___boxed(lean_object* v_msgData_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_){
_start:
{
lean_object* v_res_2213_; 
v_res_2213_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2_spec__2(v_msgData_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
lean_dec(v___y_2211_);
lean_dec_ref(v___y_2210_);
lean_dec(v___y_2209_);
lean_dec_ref(v___y_2208_);
return v_res_2213_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(lean_object* v_cls_2217_, lean_object* v_msg_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_){
_start:
{
lean_object* v_ref_2224_; lean_object* v___x_2225_; lean_object* v_a_2226_; lean_object* v___x_2228_; uint8_t v_isShared_2229_; uint8_t v_isSharedCheck_2271_; 
v_ref_2224_ = lean_ctor_get(v___y_2221_, 2);
v___x_2225_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2_spec__2(v_msg_2218_, v___y_2219_, v___y_2220_, v___y_2221_, v___y_2222_);
v_a_2226_ = lean_ctor_get(v___x_2225_, 0);
v_isSharedCheck_2271_ = !lean_is_exclusive(v___x_2225_);
if (v_isSharedCheck_2271_ == 0)
{
v___x_2228_ = v___x_2225_;
v_isShared_2229_ = v_isSharedCheck_2271_;
goto v_resetjp_2227_;
}
else
{
lean_inc(v_a_2226_);
lean_dec(v___x_2225_);
v___x_2228_ = lean_box(0);
v_isShared_2229_ = v_isSharedCheck_2271_;
goto v_resetjp_2227_;
}
v_resetjp_2227_:
{
lean_object* v___x_2230_; lean_object* v_traceState_2231_; lean_object* v_env_2232_; lean_object* v_nextMacroScope_2233_; lean_object* v_ngen_2234_; lean_object* v_auxDeclNGen_2235_; lean_object* v_cache_2236_; lean_object* v_recordedDeps_2237_; lean_object* v_messages_2238_; lean_object* v_infoState_2239_; lean_object* v_snapshotTasks_2240_; lean_object* v___x_2242_; uint8_t v_isShared_2243_; uint8_t v_isSharedCheck_2270_; 
v___x_2230_ = lean_st_ref_take(v___y_2222_);
v_traceState_2231_ = lean_ctor_get(v___x_2230_, 4);
v_env_2232_ = lean_ctor_get(v___x_2230_, 0);
v_nextMacroScope_2233_ = lean_ctor_get(v___x_2230_, 1);
v_ngen_2234_ = lean_ctor_get(v___x_2230_, 2);
v_auxDeclNGen_2235_ = lean_ctor_get(v___x_2230_, 3);
v_cache_2236_ = lean_ctor_get(v___x_2230_, 5);
v_recordedDeps_2237_ = lean_ctor_get(v___x_2230_, 6);
v_messages_2238_ = lean_ctor_get(v___x_2230_, 7);
v_infoState_2239_ = lean_ctor_get(v___x_2230_, 8);
v_snapshotTasks_2240_ = lean_ctor_get(v___x_2230_, 9);
v_isSharedCheck_2270_ = !lean_is_exclusive(v___x_2230_);
if (v_isSharedCheck_2270_ == 0)
{
v___x_2242_ = v___x_2230_;
v_isShared_2243_ = v_isSharedCheck_2270_;
goto v_resetjp_2241_;
}
else
{
lean_inc(v_snapshotTasks_2240_);
lean_inc(v_infoState_2239_);
lean_inc(v_messages_2238_);
lean_inc(v_recordedDeps_2237_);
lean_inc(v_cache_2236_);
lean_inc(v_traceState_2231_);
lean_inc(v_auxDeclNGen_2235_);
lean_inc(v_ngen_2234_);
lean_inc(v_nextMacroScope_2233_);
lean_inc(v_env_2232_);
lean_dec(v___x_2230_);
v___x_2242_ = lean_box(0);
v_isShared_2243_ = v_isSharedCheck_2270_;
goto v_resetjp_2241_;
}
v_resetjp_2241_:
{
uint64_t v_tid_2244_; lean_object* v_traces_2245_; lean_object* v___x_2247_; uint8_t v_isShared_2248_; uint8_t v_isSharedCheck_2269_; 
v_tid_2244_ = lean_ctor_get_uint64(v_traceState_2231_, sizeof(void*)*1);
v_traces_2245_ = lean_ctor_get(v_traceState_2231_, 0);
v_isSharedCheck_2269_ = !lean_is_exclusive(v_traceState_2231_);
if (v_isSharedCheck_2269_ == 0)
{
v___x_2247_ = v_traceState_2231_;
v_isShared_2248_ = v_isSharedCheck_2269_;
goto v_resetjp_2246_;
}
else
{
lean_inc(v_traces_2245_);
lean_dec(v_traceState_2231_);
v___x_2247_ = lean_box(0);
v_isShared_2248_ = v_isSharedCheck_2269_;
goto v_resetjp_2246_;
}
v_resetjp_2246_:
{
lean_object* v___x_2249_; lean_object* v___x_2250_; double v___x_2251_; uint8_t v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2260_; 
v___x_2249_ = lean_box(0);
v___x_2250_ = lean_box(0);
v___x_2251_ = lean_float_of_bits(0ULL);
v___x_2252_ = 0;
v___x_2253_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__0));
v___x_2254_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2254_, 0, v_cls_2217_);
lean_ctor_set(v___x_2254_, 1, v___x_2250_);
lean_ctor_set(v___x_2254_, 2, v___x_2253_);
lean_ctor_set_float(v___x_2254_, sizeof(void*)*3, v___x_2251_);
lean_ctor_set_float(v___x_2254_, sizeof(void*)*3 + 8, v___x_2251_);
lean_ctor_set_uint8(v___x_2254_, sizeof(void*)*3 + 16, v___x_2252_);
v___x_2255_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__1));
v___x_2256_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2256_, 0, v___x_2254_);
lean_ctor_set(v___x_2256_, 1, v_a_2226_);
lean_ctor_set(v___x_2256_, 2, v___x_2255_);
lean_inc(v_ref_2224_);
v___x_2257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2257_, 0, v_ref_2224_);
lean_ctor_set(v___x_2257_, 1, v___x_2256_);
v___x_2258_ = l_Lean_PersistentArray_push___redArg(v_traces_2245_, v___x_2257_);
if (v_isShared_2248_ == 0)
{
lean_ctor_set(v___x_2247_, 0, v___x_2258_);
v___x_2260_ = v___x_2247_;
goto v_reusejp_2259_;
}
else
{
lean_object* v_reuseFailAlloc_2268_; 
v_reuseFailAlloc_2268_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2268_, 0, v___x_2258_);
lean_ctor_set_uint64(v_reuseFailAlloc_2268_, sizeof(void*)*1, v_tid_2244_);
v___x_2260_ = v_reuseFailAlloc_2268_;
goto v_reusejp_2259_;
}
v_reusejp_2259_:
{
lean_object* v___x_2262_; 
if (v_isShared_2243_ == 0)
{
lean_ctor_set(v___x_2242_, 4, v___x_2260_);
v___x_2262_ = v___x_2242_;
goto v_reusejp_2261_;
}
else
{
lean_object* v_reuseFailAlloc_2267_; 
v_reuseFailAlloc_2267_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2267_, 0, v_env_2232_);
lean_ctor_set(v_reuseFailAlloc_2267_, 1, v_nextMacroScope_2233_);
lean_ctor_set(v_reuseFailAlloc_2267_, 2, v_ngen_2234_);
lean_ctor_set(v_reuseFailAlloc_2267_, 3, v_auxDeclNGen_2235_);
lean_ctor_set(v_reuseFailAlloc_2267_, 4, v___x_2260_);
lean_ctor_set(v_reuseFailAlloc_2267_, 5, v_cache_2236_);
lean_ctor_set(v_reuseFailAlloc_2267_, 6, v_recordedDeps_2237_);
lean_ctor_set(v_reuseFailAlloc_2267_, 7, v_messages_2238_);
lean_ctor_set(v_reuseFailAlloc_2267_, 8, v_infoState_2239_);
lean_ctor_set(v_reuseFailAlloc_2267_, 9, v_snapshotTasks_2240_);
v___x_2262_ = v_reuseFailAlloc_2267_;
goto v_reusejp_2261_;
}
v_reusejp_2261_:
{
lean_object* v___x_2263_; lean_object* v___x_2265_; 
v___x_2263_ = lean_st_ref_put(v___y_2222_, v___x_2262_);
if (v_isShared_2229_ == 0)
{
lean_ctor_set(v___x_2228_, 0, v___x_2249_);
v___x_2265_ = v___x_2228_;
goto v_reusejp_2264_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v___x_2249_);
v___x_2265_ = v_reuseFailAlloc_2266_;
goto v_reusejp_2264_;
}
v_reusejp_2264_:
{
return v___x_2265_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___boxed(lean_object* v_cls_2272_, lean_object* v_msg_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_){
_start:
{
lean_object* v_res_2279_; 
v_res_2279_ = l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(v_cls_2272_, v_msg_2273_, v___y_2274_, v___y_2275_, v___y_2276_, v___y_2277_);
lean_dec(v___y_2277_);
lean_dec_ref(v___y_2276_);
lean_dec(v___y_2275_);
lean_dec_ref(v___y_2274_);
return v_res_2279_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0(lean_object* v_val_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_){
_start:
{
lean_object* v___x_2286_; lean_object* v___x_2287_; 
v___x_2286_ = lean_st_ref_get(v_val_2280_);
v___x_2287_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2287_, 0, v___x_2286_);
return v___x_2287_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0___boxed(lean_object* v_val_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_){
_start:
{
lean_object* v_res_2294_; 
v_res_2294_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0(v_val_2288_, v___y_2289_, v___y_2290_, v___y_2291_, v___y_2292_);
lean_dec(v___y_2292_);
lean_dec_ref(v___y_2291_);
lean_dec(v___y_2290_);
lean_dec_ref(v___y_2289_);
lean_dec(v_val_2288_);
return v_res_2294_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(lean_object* v_val_2295_, lean_object* v_val_2296_, lean_object* v_a_2297_, lean_object* v___x_2298_, lean_object* v_____r_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_){
_start:
{
lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; 
v___x_2305_ = lean_st_ref_take(v_val_2295_);
v___x_2306_ = l_Lean_Elab_FixedParams_Info_setVarying(v_val_2296_, v_a_2297_, v___x_2305_);
v___x_2307_ = lean_st_ref_put(v_val_2295_, v___x_2306_);
v___x_2308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2308_, 0, v___x_2298_);
v___x_2309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2309_, 0, v___x_2308_);
return v___x_2309_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1___boxed(lean_object* v_val_2310_, lean_object* v_val_2311_, lean_object* v_a_2312_, lean_object* v___x_2313_, lean_object* v_____r_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_){
_start:
{
lean_object* v_res_2320_; 
v_res_2320_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2310_, v_val_2311_, v_a_2312_, v___x_2313_, v_____r_2314_, v___y_2315_, v___y_2316_, v___y_2317_, v___y_2318_);
lean_dec(v___y_2318_);
lean_dec_ref(v___y_2317_);
lean_dec(v___y_2316_);
lean_dec_ref(v___y_2315_);
lean_dec(v_val_2311_);
lean_dec(v_val_2310_);
return v_res_2320_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg(lean_object* v_val_2321_, lean_object* v_val_2322_, lean_object* v_next_2323_, lean_object* v_next_2324_, lean_object* v___x_2325_, lean_object* v___x_2326_, lean_object* v_upperBound_2327_, lean_object* v_params_2328_, lean_object* v___x_2329_, lean_object* v_a_2330_, uint8_t v_b_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_){
_start:
{
uint8_t v_a_2338_; uint8_t v___x_2342_; 
v___x_2342_ = lean_nat_dec_lt(v_a_2330_, v_upperBound_2327_);
if (v___x_2342_ == 0)
{
lean_object* v___x_2343_; lean_object* v___x_2344_; 
lean_dec(v_a_2330_);
lean_dec_ref(v___x_2329_);
lean_dec(v_next_2323_);
v___x_2343_ = lean_box(v_b_2331_);
v___x_2344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2344_, 0, v___x_2343_);
return v___x_2344_;
}
else
{
uint8_t v___x_2345_; lean_object* v___y_2347_; lean_object* v___x_2361_; uint8_t v___x_2362_; 
v___x_2345_ = lean_nat_dec_eq(v___x_2325_, v___x_2326_);
v___x_2361_ = lean_st_ref_get(v_val_2321_);
v___x_2362_ = l_Lean_Elab_FixedParams_Info_mayBeFixed(v_next_2324_, v_a_2330_, v___x_2361_);
lean_dec(v___x_2361_);
if (v___x_2362_ == 0)
{
v_a_2338_ = v_b_2331_;
goto v___jp_2337_;
}
else
{
lean_object* v___x_2363_; uint8_t v_foApprox_2364_; uint8_t v_ctxApprox_2365_; uint8_t v_quasiPatternApprox_2366_; uint8_t v_constApprox_2367_; uint8_t v_isDefEqStuckEx_2368_; uint8_t v_unificationHints_2369_; uint8_t v_assignSyntheticOpaque_2370_; uint8_t v_offsetCnstrs_2371_; uint8_t v_transparency_2372_; uint8_t v_etaStruct_2373_; uint8_t v_univApprox_2374_; uint8_t v_iota_2375_; uint8_t v_beta_2376_; uint8_t v_proj_2377_; uint8_t v_zeta_2378_; uint8_t v_zetaDelta_2379_; uint8_t v_zetaUnused_2380_; uint8_t v_zetaHave_2381_; uint8_t v_canUnfoldPredicateConfig_2382_; uint8_t v_stringLitToCtor_2383_; lean_object* v___x_2385_; uint8_t v_isShared_2386_; uint8_t v_isSharedCheck_2413_; 
v___x_2363_ = l_Lean_Meta_Context_config(v___y_2332_);
v_foApprox_2364_ = lean_ctor_get_uint8(v___x_2363_, 0);
v_ctxApprox_2365_ = lean_ctor_get_uint8(v___x_2363_, 1);
v_quasiPatternApprox_2366_ = lean_ctor_get_uint8(v___x_2363_, 2);
v_constApprox_2367_ = lean_ctor_get_uint8(v___x_2363_, 3);
v_isDefEqStuckEx_2368_ = lean_ctor_get_uint8(v___x_2363_, 4);
v_unificationHints_2369_ = lean_ctor_get_uint8(v___x_2363_, 5);
v_assignSyntheticOpaque_2370_ = lean_ctor_get_uint8(v___x_2363_, 7);
v_offsetCnstrs_2371_ = lean_ctor_get_uint8(v___x_2363_, 8);
v_transparency_2372_ = lean_ctor_get_uint8(v___x_2363_, 9);
v_etaStruct_2373_ = lean_ctor_get_uint8(v___x_2363_, 10);
v_univApprox_2374_ = lean_ctor_get_uint8(v___x_2363_, 11);
v_iota_2375_ = lean_ctor_get_uint8(v___x_2363_, 12);
v_beta_2376_ = lean_ctor_get_uint8(v___x_2363_, 13);
v_proj_2377_ = lean_ctor_get_uint8(v___x_2363_, 14);
v_zeta_2378_ = lean_ctor_get_uint8(v___x_2363_, 15);
v_zetaDelta_2379_ = lean_ctor_get_uint8(v___x_2363_, 16);
v_zetaUnused_2380_ = lean_ctor_get_uint8(v___x_2363_, 17);
v_zetaHave_2381_ = lean_ctor_get_uint8(v___x_2363_, 18);
v_canUnfoldPredicateConfig_2382_ = lean_ctor_get_uint8(v___x_2363_, 19);
v_stringLitToCtor_2383_ = lean_ctor_get_uint8(v___x_2363_, 20);
v_isSharedCheck_2413_ = !lean_is_exclusive(v___x_2363_);
if (v_isSharedCheck_2413_ == 0)
{
v___x_2385_ = v___x_2363_;
v_isShared_2386_ = v_isSharedCheck_2413_;
goto v_resetjp_2384_;
}
else
{
lean_dec(v___x_2363_);
v___x_2385_ = lean_box(0);
v_isShared_2386_ = v_isSharedCheck_2413_;
goto v_resetjp_2384_;
}
v_resetjp_2384_:
{
uint8_t v_trackZetaDelta_2387_; lean_object* v_zetaDeltaSet_2388_; lean_object* v_lctx_2389_; lean_object* v_localInstances_2390_; lean_object* v_defEqCtx_x3f_2391_; lean_object* v_synthPendingDepth_2392_; lean_object* v_customCanUnfoldPredicate_x3f_2393_; uint8_t v_univApprox_2394_; uint8_t v_inTypeClassResolution_2395_; uint8_t v_cacheInferType_2396_; uint8_t v___x_2397_; lean_object* v___x_2399_; 
v_trackZetaDelta_2387_ = lean_ctor_get_uint8(v___y_2332_, sizeof(void*)*7);
v_zetaDeltaSet_2388_ = lean_ctor_get(v___y_2332_, 1);
v_lctx_2389_ = lean_ctor_get(v___y_2332_, 2);
v_localInstances_2390_ = lean_ctor_get(v___y_2332_, 3);
v_defEqCtx_x3f_2391_ = lean_ctor_get(v___y_2332_, 4);
v_synthPendingDepth_2392_ = lean_ctor_get(v___y_2332_, 5);
v_customCanUnfoldPredicate_x3f_2393_ = lean_ctor_get(v___y_2332_, 6);
v_univApprox_2394_ = lean_ctor_get_uint8(v___y_2332_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2395_ = lean_ctor_get_uint8(v___y_2332_, sizeof(void*)*7 + 2);
v_cacheInferType_2396_ = lean_ctor_get_uint8(v___y_2332_, sizeof(void*)*7 + 3);
v___x_2397_ = 0;
if (v_isShared_2386_ == 0)
{
v___x_2399_ = v___x_2385_;
goto v_reusejp_2398_;
}
else
{
lean_object* v_reuseFailAlloc_2412_; 
v_reuseFailAlloc_2412_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 0, v_foApprox_2364_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 1, v_ctxApprox_2365_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 2, v_quasiPatternApprox_2366_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 3, v_constApprox_2367_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 4, v_isDefEqStuckEx_2368_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 5, v_unificationHints_2369_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 7, v_assignSyntheticOpaque_2370_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 8, v_offsetCnstrs_2371_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 9, v_transparency_2372_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 10, v_etaStruct_2373_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 11, v_univApprox_2374_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 12, v_iota_2375_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 13, v_beta_2376_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 14, v_proj_2377_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 15, v_zeta_2378_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 16, v_zetaDelta_2379_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 17, v_zetaUnused_2380_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 18, v_zetaHave_2381_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 19, v_canUnfoldPredicateConfig_2382_);
lean_ctor_set_uint8(v_reuseFailAlloc_2412_, 20, v_stringLitToCtor_2383_);
v___x_2399_ = v_reuseFailAlloc_2412_;
goto v_reusejp_2398_;
}
v_reusejp_2398_:
{
uint64_t v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; uint8_t v_transparency_2404_; lean_object* v___x_2405_; uint8_t v___x_2406_; uint8_t v___x_2407_; 
lean_ctor_set_uint8(v___x_2399_, 6, v___x_2397_);
v___x_2400_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2399_);
v___x_2401_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2401_, 0, v___x_2399_);
lean_ctor_set_uint64(v___x_2401_, sizeof(void*)*1, v___x_2400_);
lean_inc(v_customCanUnfoldPredicate_x3f_2393_);
lean_inc(v_synthPendingDepth_2392_);
lean_inc(v_defEqCtx_x3f_2391_);
lean_inc_ref(v_localInstances_2390_);
lean_inc_ref(v_lctx_2389_);
lean_inc(v_zetaDeltaSet_2388_);
lean_inc_ref(v___x_2401_);
v___x_2402_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2402_, 0, v___x_2401_);
lean_ctor_set(v___x_2402_, 1, v_zetaDeltaSet_2388_);
lean_ctor_set(v___x_2402_, 2, v_lctx_2389_);
lean_ctor_set(v___x_2402_, 3, v_localInstances_2390_);
lean_ctor_set(v___x_2402_, 4, v_defEqCtx_x3f_2391_);
lean_ctor_set(v___x_2402_, 5, v_synthPendingDepth_2392_);
lean_ctor_set(v___x_2402_, 6, v_customCanUnfoldPredicate_x3f_2393_);
lean_ctor_set_uint8(v___x_2402_, sizeof(void*)*7, v_trackZetaDelta_2387_);
lean_ctor_set_uint8(v___x_2402_, sizeof(void*)*7 + 1, v_univApprox_2394_);
lean_ctor_set_uint8(v___x_2402_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2395_);
lean_ctor_set_uint8(v___x_2402_, sizeof(void*)*7 + 3, v_cacheInferType_2396_);
v___x_2403_ = l_Lean_Meta_Context_config(v___x_2402_);
v_transparency_2404_ = lean_ctor_get_uint8(v___x_2403_, 9);
lean_dec_ref(v___x_2403_);
v___x_2405_ = lean_array_fget_borrowed(v_params_2328_, v_a_2330_);
v___x_2406_ = 2;
v___x_2407_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2404_, v___x_2406_);
if (v___x_2407_ == 0)
{
lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; 
lean_dec_ref_known(v___x_2402_, 7);
v___x_2408_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2406_, v___x_2401_);
lean_inc(v_customCanUnfoldPredicate_x3f_2393_);
lean_inc(v_synthPendingDepth_2392_);
lean_inc(v_defEqCtx_x3f_2391_);
lean_inc_ref(v_localInstances_2390_);
lean_inc_ref(v_lctx_2389_);
lean_inc(v_zetaDeltaSet_2388_);
v___x_2409_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2409_, 0, v___x_2408_);
lean_ctor_set(v___x_2409_, 1, v_zetaDeltaSet_2388_);
lean_ctor_set(v___x_2409_, 2, v_lctx_2389_);
lean_ctor_set(v___x_2409_, 3, v_localInstances_2390_);
lean_ctor_set(v___x_2409_, 4, v_defEqCtx_x3f_2391_);
lean_ctor_set(v___x_2409_, 5, v_synthPendingDepth_2392_);
lean_ctor_set(v___x_2409_, 6, v_customCanUnfoldPredicate_x3f_2393_);
lean_ctor_set_uint8(v___x_2409_, sizeof(void*)*7, v_trackZetaDelta_2387_);
lean_ctor_set_uint8(v___x_2409_, sizeof(void*)*7 + 1, v_univApprox_2394_);
lean_ctor_set_uint8(v___x_2409_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2395_);
lean_ctor_set_uint8(v___x_2409_, sizeof(void*)*7 + 3, v_cacheInferType_2396_);
lean_inc_ref(v___x_2329_);
lean_inc(v___x_2405_);
v___x_2410_ = l_Lean_Meta_isExprDefEq(v___x_2405_, v___x_2329_, v___x_2409_, v___y_2333_, v___y_2334_, v___y_2335_);
lean_dec_ref_known(v___x_2409_, 7);
v___y_2347_ = v___x_2410_;
goto v___jp_2346_;
}
else
{
lean_object* v___x_2411_; 
lean_dec_ref_known(v___x_2401_, 1);
lean_inc_ref(v___x_2329_);
lean_inc(v___x_2405_);
v___x_2411_ = l_Lean_Meta_isExprDefEq(v___x_2405_, v___x_2329_, v___x_2402_, v___y_2333_, v___y_2334_, v___y_2335_);
lean_dec_ref_known(v___x_2402_, 7);
v___y_2347_ = v___x_2411_;
goto v___jp_2346_;
}
}
}
}
v___jp_2346_:
{
if (lean_ptr_tag(v___y_2347_) == 0)
{
lean_object* v_a_2348_; uint8_t v___x_2349_; 
v_a_2348_ = lean_ctor_get(v___y_2347_, 0);
lean_inc(v_a_2348_);
lean_dec_ref_known(v___y_2347_, 1);
v___x_2349_ = lean_unbox(v_a_2348_);
lean_dec(v_a_2348_);
if (v___x_2349_ == 0)
{
v_a_2338_ = v_b_2331_;
goto v___jp_2337_;
}
else
{
lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; 
v___x_2350_ = lean_st_ref_take(v_val_2321_);
lean_inc(v_a_2330_);
lean_inc(v_next_2323_);
v___x_2351_ = l_Lean_Elab_FixedParams_Info_setCallerParam(v_val_2322_, v_next_2323_, v_next_2324_, v_a_2330_, v___x_2350_);
v___x_2352_ = lean_st_ref_put(v_val_2321_, v___x_2351_);
v_a_2338_ = v___x_2345_;
goto v___jp_2337_;
}
}
else
{
lean_object* v_a_2353_; lean_object* v___x_2355_; uint8_t v_isShared_2356_; uint8_t v_isSharedCheck_2360_; 
lean_dec(v_a_2330_);
lean_dec_ref(v___x_2329_);
lean_dec(v_next_2323_);
v_a_2353_ = lean_ctor_get(v___y_2347_, 0);
v_isSharedCheck_2360_ = !lean_is_exclusive(v___y_2347_);
if (v_isSharedCheck_2360_ == 0)
{
v___x_2355_ = v___y_2347_;
v_isShared_2356_ = v_isSharedCheck_2360_;
goto v_resetjp_2354_;
}
else
{
lean_inc(v_a_2353_);
lean_dec(v___y_2347_);
v___x_2355_ = lean_box(0);
v_isShared_2356_ = v_isSharedCheck_2360_;
goto v_resetjp_2354_;
}
v_resetjp_2354_:
{
lean_object* v___x_2358_; 
if (v_isShared_2356_ == 0)
{
v___x_2358_ = v___x_2355_;
goto v_reusejp_2357_;
}
else
{
lean_object* v_reuseFailAlloc_2359_; 
v_reuseFailAlloc_2359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2359_, 0, v_a_2353_);
v___x_2358_ = v_reuseFailAlloc_2359_;
goto v_reusejp_2357_;
}
v_reusejp_2357_:
{
return v___x_2358_;
}
}
}
}
}
v___jp_2337_:
{
lean_object* v___x_2339_; lean_object* v___x_2340_; 
v___x_2339_ = lean_unsigned_to_nat(1u);
v___x_2340_ = lean_nat_add(v_a_2330_, v___x_2339_);
lean_dec(v_a_2330_);
v_a_2330_ = v___x_2340_;
v_b_2331_ = v_a_2338_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg___boxed(lean_object* v_val_2414_, lean_object* v_val_2415_, lean_object* v_next_2416_, lean_object* v_next_2417_, lean_object* v___x_2418_, lean_object* v___x_2419_, lean_object* v_upperBound_2420_, lean_object* v_params_2421_, lean_object* v___x_2422_, lean_object* v_a_2423_, lean_object* v_b_2424_, lean_object* v___y_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_){
_start:
{
uint8_t v_b_boxed_2430_; lean_object* v_res_2431_; 
v_b_boxed_2430_ = lean_unbox(v_b_2424_);
v_res_2431_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg(v_val_2414_, v_val_2415_, v_next_2416_, v_next_2417_, v___x_2418_, v___x_2419_, v_upperBound_2420_, v_params_2421_, v___x_2422_, v_a_2423_, v_b_boxed_2430_, v___y_2425_, v___y_2426_, v___y_2427_, v___y_2428_);
lean_dec(v___y_2428_);
lean_dec_ref(v___y_2427_);
lean_dec(v___y_2426_);
lean_dec_ref(v___y_2425_);
lean_dec_ref(v_params_2421_);
lean_dec(v_upperBound_2420_);
lean_dec(v___x_2419_);
lean_dec(v___x_2418_);
lean_dec(v_next_2417_);
lean_dec(v_val_2415_);
lean_dec(v_val_2414_);
return v_res_2431_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6(void){
_start:
{
lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; 
v___x_2442_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_2443_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__5));
v___x_2444_ = l_Lean_Name_append(v___x_2443_, v___x_2442_);
return v___x_2444_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8(void){
_start:
{
lean_object* v___x_2446_; lean_object* v___x_2447_; 
v___x_2446_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__7));
v___x_2447_ = l_Lean_stringToMessageData(v___x_2446_);
return v___x_2447_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9(void){
_start:
{
lean_object* v___x_2448_; lean_object* v___x_2449_; 
v___x_2448_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__2));
v___x_2449_ = l_Lean_stringToMessageData(v___x_2448_);
return v___x_2449_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11(void){
_start:
{
lean_object* v___x_2451_; lean_object* v___x_2452_; 
v___x_2451_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__10));
v___x_2452_ = l_Lean_stringToMessageData(v___x_2451_);
return v___x_2452_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__13(void){
_start:
{
lean_object* v___x_2454_; lean_object* v___x_2455_; 
v___x_2454_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__12));
v___x_2455_ = l_Lean_stringToMessageData(v___x_2454_);
return v___x_2455_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15(void){
_start:
{
lean_object* v___x_2457_; lean_object* v___x_2458_; 
v___x_2457_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__14));
v___x_2458_ = l_Lean_stringToMessageData(v___x_2457_);
return v___x_2458_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__17(void){
_start:
{
lean_object* v___x_2460_; lean_object* v___x_2461_; 
v___x_2460_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__16));
v___x_2461_ = l_Lean_stringToMessageData(v___x_2460_);
return v___x_2461_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__19(void){
_start:
{
lean_object* v___x_2463_; lean_object* v___x_2464_; 
v___x_2463_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__18));
v___x_2464_ = l_Lean_stringToMessageData(v___x_2463_);
return v___x_2464_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg(lean_object* v_val_2465_, lean_object* v_val_2466_, lean_object* v_upperBound_2467_, lean_object* v_args_2468_, lean_object* v_e_2469_, lean_object* v_next_2470_, lean_object* v_params_2471_, lean_object* v___x_2472_, lean_object* v___x_2473_, lean_object* v_a_2474_, lean_object* v_b_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_){
_start:
{
lean_object* v_a_2482_; lean_object* v___y_2487_; uint8_t v___x_2506_; 
v___x_2506_ = lean_nat_dec_lt(v_a_2474_, v_upperBound_2467_);
if (v___x_2506_ == 0)
{
lean_object* v___x_2507_; 
lean_dec(v_a_2474_);
lean_dec_ref(v_e_2469_);
v___x_2507_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2507_, 0, v_b_2475_);
return v___x_2507_;
}
else
{
lean_object* v___x_2508_; lean_object* v___x_2515_; lean_object* v___x_2516_; 
v___x_2508_ = lean_box(0);
v___x_2515_ = l_Lean_instInhabitedExpr;
v___x_2516_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0(v_val_2465_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
if (lean_ptr_tag(v___x_2516_) == 0)
{
lean_object* v_a_2517_; uint8_t v___x_2518_; 
v_a_2517_ = lean_ctor_get(v___x_2516_, 0);
lean_inc(v_a_2517_);
lean_dec_ref_known(v___x_2516_, 1);
v___x_2518_ = l_Lean_Elab_FixedParams_Info_mayBeFixed(v_val_2466_, v_a_2474_, v_a_2517_);
lean_dec(v_a_2517_);
if (v___x_2518_ == 0)
{
v_a_2482_ = v___x_2508_;
goto v___jp_2481_;
}
else
{
lean_object* v___x_2519_; uint8_t v___x_2520_; 
v___x_2519_ = lean_array_get_size(v_args_2468_);
v___x_2520_ = lean_nat_dec_lt(v_a_2474_, v___x_2519_);
if (v___x_2520_ == 0)
{
lean_object* v_toCold_2521_; lean_object* v_options_2522_; uint8_t v_hasTrace_2523_; 
v_toCold_2521_ = lean_ctor_get(v___y_2478_, 0);
v_options_2522_ = lean_ctor_get(v_toCold_2521_, 2);
v_hasTrace_2523_ = lean_ctor_get_uint8(v_options_2522_, sizeof(void*)*1);
if (v_hasTrace_2523_ == 0)
{
goto v___jp_2511_;
}
else
{
lean_object* v_inheritedTraceOptions_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; uint8_t v___x_2527_; 
v_inheritedTraceOptions_2524_ = lean_ctor_get(v_toCold_2521_, 11);
v___x_2525_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_2526_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6);
v___x_2527_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2524_, v_options_2522_, v___x_2526_);
if (v___x_2527_ == 0)
{
goto v___jp_2511_;
}
else
{
lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; 
v___x_2528_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8);
v___x_2529_ = l_Nat_reprFast(v_val_2466_);
v___x_2530_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2530_, 0, v___x_2529_);
v___x_2531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2531_, 0, v___x_2530_);
v___x_2532_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2532_, 0, v___x_2528_);
lean_ctor_set(v___x_2532_, 1, v___x_2531_);
v___x_2533_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9);
v___x_2534_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2534_, 0, v___x_2532_);
lean_ctor_set(v___x_2534_, 1, v___x_2533_);
v___x_2535_ = l_Nat_reprFast(v_a_2474_);
v___x_2536_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2536_, 0, v___x_2535_);
v___x_2537_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2537_, 0, v___x_2536_);
lean_inc_ref(v___x_2537_);
v___x_2538_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2538_, 0, v___x_2534_);
lean_ctor_set(v___x_2538_, 1, v___x_2537_);
v___x_2539_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11);
v___x_2540_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2540_, 0, v___x_2538_);
lean_ctor_set(v___x_2540_, 1, v___x_2539_);
lean_inc_ref(v_e_2469_);
v___x_2541_ = l_Lean_MessageData_ofExpr(v_e_2469_);
v___x_2542_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2542_, 0, v___x_2540_);
lean_ctor_set(v___x_2542_, 1, v___x_2541_);
v___x_2543_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__13, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__13_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__13);
v___x_2544_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2544_, 0, v___x_2542_);
lean_ctor_set(v___x_2544_, 1, v___x_2543_);
v___x_2545_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2545_, 0, v___x_2544_);
lean_ctor_set(v___x_2545_, 1, v___x_2537_);
v___x_2546_ = l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(v___x_2525_, v___x_2545_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
if (lean_ptr_tag(v___x_2546_) == 0)
{
lean_object* v_a_2547_; lean_object* v___x_2548_; 
v_a_2547_ = lean_ctor_get(v___x_2546_, 0);
lean_inc(v_a_2547_);
lean_dec_ref_known(v___x_2546_, 1);
lean_inc(v_a_2474_);
v___x_2548_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2465_, v_val_2466_, v_a_2474_, v___x_2508_, v_a_2547_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
v___y_2487_ = v___x_2548_;
goto v___jp_2486_;
}
else
{
lean_dec(v_a_2474_);
lean_dec_ref(v_e_2469_);
return v___x_2546_;
}
}
}
}
else
{
lean_object* v___x_2549_; lean_object* v___x_2550_; 
v___x_2549_ = lean_array_fget_borrowed(v_args_2468_, v_a_2474_);
v___x_2550_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0(v_val_2465_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
if (lean_ptr_tag(v___x_2550_) == 0)
{
lean_object* v_a_2551_; lean_object* v___x_2552_; 
v_a_2551_ = lean_ctor_get(v___x_2550_, 0);
lean_inc(v_a_2551_);
lean_dec_ref_known(v___x_2550_, 1);
v___x_2552_ = l_Lean_Elab_FixedParams_Info_getCallerParam_x3f(v_val_2466_, v_a_2474_, v_next_2470_, v_a_2551_);
lean_dec(v_a_2551_);
if (lean_obj_tag(v___x_2552_) == 1)
{
lean_object* v_val_2553_; lean_object* v___x_2555_; uint8_t v_isShared_2556_; uint8_t v_isSharedCheck_2655_; 
v_val_2553_ = lean_ctor_get(v___x_2552_, 0);
v_isSharedCheck_2655_ = !lean_is_exclusive(v___x_2552_);
if (v_isSharedCheck_2655_ == 0)
{
v___x_2555_ = v___x_2552_;
v_isShared_2556_ = v_isSharedCheck_2655_;
goto v_resetjp_2554_;
}
else
{
lean_inc(v_val_2553_);
lean_dec(v___x_2552_);
v___x_2555_ = lean_box(0);
v_isShared_2556_ = v_isSharedCheck_2655_;
goto v_resetjp_2554_;
}
v_resetjp_2554_:
{
lean_object* v___x_2557_; uint8_t v_foApprox_2558_; uint8_t v_ctxApprox_2559_; uint8_t v_quasiPatternApprox_2560_; uint8_t v_constApprox_2561_; uint8_t v_isDefEqStuckEx_2562_; uint8_t v_unificationHints_2563_; uint8_t v_assignSyntheticOpaque_2564_; uint8_t v_offsetCnstrs_2565_; uint8_t v_transparency_2566_; uint8_t v_etaStruct_2567_; uint8_t v_univApprox_2568_; uint8_t v_iota_2569_; uint8_t v_beta_2570_; uint8_t v_proj_2571_; uint8_t v_zeta_2572_; uint8_t v_zetaDelta_2573_; uint8_t v_zetaUnused_2574_; uint8_t v_zetaHave_2575_; uint8_t v_canUnfoldPredicateConfig_2576_; uint8_t v_stringLitToCtor_2577_; lean_object* v___x_2579_; uint8_t v_isShared_2580_; uint8_t v_isSharedCheck_2654_; 
v___x_2557_ = l_Lean_Meta_Context_config(v___y_2476_);
v_foApprox_2558_ = lean_ctor_get_uint8(v___x_2557_, 0);
v_ctxApprox_2559_ = lean_ctor_get_uint8(v___x_2557_, 1);
v_quasiPatternApprox_2560_ = lean_ctor_get_uint8(v___x_2557_, 2);
v_constApprox_2561_ = lean_ctor_get_uint8(v___x_2557_, 3);
v_isDefEqStuckEx_2562_ = lean_ctor_get_uint8(v___x_2557_, 4);
v_unificationHints_2563_ = lean_ctor_get_uint8(v___x_2557_, 5);
v_assignSyntheticOpaque_2564_ = lean_ctor_get_uint8(v___x_2557_, 7);
v_offsetCnstrs_2565_ = lean_ctor_get_uint8(v___x_2557_, 8);
v_transparency_2566_ = lean_ctor_get_uint8(v___x_2557_, 9);
v_etaStruct_2567_ = lean_ctor_get_uint8(v___x_2557_, 10);
v_univApprox_2568_ = lean_ctor_get_uint8(v___x_2557_, 11);
v_iota_2569_ = lean_ctor_get_uint8(v___x_2557_, 12);
v_beta_2570_ = lean_ctor_get_uint8(v___x_2557_, 13);
v_proj_2571_ = lean_ctor_get_uint8(v___x_2557_, 14);
v_zeta_2572_ = lean_ctor_get_uint8(v___x_2557_, 15);
v_zetaDelta_2573_ = lean_ctor_get_uint8(v___x_2557_, 16);
v_zetaUnused_2574_ = lean_ctor_get_uint8(v___x_2557_, 17);
v_zetaHave_2575_ = lean_ctor_get_uint8(v___x_2557_, 18);
v_canUnfoldPredicateConfig_2576_ = lean_ctor_get_uint8(v___x_2557_, 19);
v_stringLitToCtor_2577_ = lean_ctor_get_uint8(v___x_2557_, 20);
v_isSharedCheck_2654_ = !lean_is_exclusive(v___x_2557_);
if (v_isSharedCheck_2654_ == 0)
{
v___x_2579_ = v___x_2557_;
v_isShared_2580_ = v_isSharedCheck_2654_;
goto v_resetjp_2578_;
}
else
{
lean_dec(v___x_2557_);
v___x_2579_ = lean_box(0);
v_isShared_2580_ = v_isSharedCheck_2654_;
goto v_resetjp_2578_;
}
v_resetjp_2578_:
{
uint8_t v_trackZetaDelta_2581_; lean_object* v_zetaDeltaSet_2582_; lean_object* v_lctx_2583_; lean_object* v_localInstances_2584_; lean_object* v_defEqCtx_x3f_2585_; lean_object* v_synthPendingDepth_2586_; lean_object* v_customCanUnfoldPredicate_x3f_2587_; uint8_t v_univApprox_2588_; uint8_t v_inTypeClassResolution_2589_; uint8_t v_cacheInferType_2590_; uint8_t v___x_2591_; lean_object* v___x_2593_; 
v_trackZetaDelta_2581_ = lean_ctor_get_uint8(v___y_2476_, sizeof(void*)*7);
v_zetaDeltaSet_2582_ = lean_ctor_get(v___y_2476_, 1);
v_lctx_2583_ = lean_ctor_get(v___y_2476_, 2);
v_localInstances_2584_ = lean_ctor_get(v___y_2476_, 3);
v_defEqCtx_x3f_2585_ = lean_ctor_get(v___y_2476_, 4);
v_synthPendingDepth_2586_ = lean_ctor_get(v___y_2476_, 5);
v_customCanUnfoldPredicate_x3f_2587_ = lean_ctor_get(v___y_2476_, 6);
v_univApprox_2588_ = lean_ctor_get_uint8(v___y_2476_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2589_ = lean_ctor_get_uint8(v___y_2476_, sizeof(void*)*7 + 2);
v_cacheInferType_2590_ = lean_ctor_get_uint8(v___y_2476_, sizeof(void*)*7 + 3);
v___x_2591_ = 0;
if (v_isShared_2580_ == 0)
{
v___x_2593_ = v___x_2579_;
goto v_reusejp_2592_;
}
else
{
lean_object* v_reuseFailAlloc_2653_; 
v_reuseFailAlloc_2653_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 0, v_foApprox_2558_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 1, v_ctxApprox_2559_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 2, v_quasiPatternApprox_2560_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 3, v_constApprox_2561_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 4, v_isDefEqStuckEx_2562_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 5, v_unificationHints_2563_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 7, v_assignSyntheticOpaque_2564_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 8, v_offsetCnstrs_2565_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 9, v_transparency_2566_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 10, v_etaStruct_2567_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 11, v_univApprox_2568_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 12, v_iota_2569_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 13, v_beta_2570_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 14, v_proj_2571_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 15, v_zeta_2572_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 16, v_zetaDelta_2573_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 17, v_zetaUnused_2574_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 18, v_zetaHave_2575_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 19, v_canUnfoldPredicateConfig_2576_);
lean_ctor_set_uint8(v_reuseFailAlloc_2653_, 20, v_stringLitToCtor_2577_);
v___x_2593_ = v_reuseFailAlloc_2653_;
goto v_reusejp_2592_;
}
v_reusejp_2592_:
{
uint64_t v___x_2594_; lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; uint8_t v_transparency_2598_; lean_object* v___x_2599_; lean_object* v___y_2601_; uint8_t v___x_2647_; uint8_t v___x_2648_; 
lean_ctor_set_uint8(v___x_2593_, 6, v___x_2591_);
v___x_2594_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2593_);
v___x_2595_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2595_, 0, v___x_2593_);
lean_ctor_set_uint64(v___x_2595_, sizeof(void*)*1, v___x_2594_);
lean_inc(v_customCanUnfoldPredicate_x3f_2587_);
lean_inc(v_synthPendingDepth_2586_);
lean_inc(v_defEqCtx_x3f_2585_);
lean_inc_ref(v_localInstances_2584_);
lean_inc_ref(v_lctx_2583_);
lean_inc(v_zetaDeltaSet_2582_);
lean_inc_ref(v___x_2595_);
v___x_2596_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2596_, 0, v___x_2595_);
lean_ctor_set(v___x_2596_, 1, v_zetaDeltaSet_2582_);
lean_ctor_set(v___x_2596_, 2, v_lctx_2583_);
lean_ctor_set(v___x_2596_, 3, v_localInstances_2584_);
lean_ctor_set(v___x_2596_, 4, v_defEqCtx_x3f_2585_);
lean_ctor_set(v___x_2596_, 5, v_synthPendingDepth_2586_);
lean_ctor_set(v___x_2596_, 6, v_customCanUnfoldPredicate_x3f_2587_);
lean_ctor_set_uint8(v___x_2596_, sizeof(void*)*7, v_trackZetaDelta_2581_);
lean_ctor_set_uint8(v___x_2596_, sizeof(void*)*7 + 1, v_univApprox_2588_);
lean_ctor_set_uint8(v___x_2596_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2589_);
lean_ctor_set_uint8(v___x_2596_, sizeof(void*)*7 + 3, v_cacheInferType_2590_);
v___x_2597_ = l_Lean_Meta_Context_config(v___x_2596_);
v_transparency_2598_ = lean_ctor_get_uint8(v___x_2597_, 9);
lean_dec_ref(v___x_2597_);
v___x_2599_ = lean_array_get_borrowed(v___x_2515_, v_params_2471_, v_val_2553_);
lean_dec(v_val_2553_);
v___x_2647_ = 2;
v___x_2648_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2598_, v___x_2647_);
if (v___x_2648_ == 0)
{
lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; 
lean_dec_ref_known(v___x_2596_, 7);
v___x_2649_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2647_, v___x_2595_);
lean_inc(v_customCanUnfoldPredicate_x3f_2587_);
lean_inc(v_synthPendingDepth_2586_);
lean_inc(v_defEqCtx_x3f_2585_);
lean_inc_ref(v_localInstances_2584_);
lean_inc_ref(v_lctx_2583_);
lean_inc(v_zetaDeltaSet_2582_);
v___x_2650_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2650_, 0, v___x_2649_);
lean_ctor_set(v___x_2650_, 1, v_zetaDeltaSet_2582_);
lean_ctor_set(v___x_2650_, 2, v_lctx_2583_);
lean_ctor_set(v___x_2650_, 3, v_localInstances_2584_);
lean_ctor_set(v___x_2650_, 4, v_defEqCtx_x3f_2585_);
lean_ctor_set(v___x_2650_, 5, v_synthPendingDepth_2586_);
lean_ctor_set(v___x_2650_, 6, v_customCanUnfoldPredicate_x3f_2587_);
lean_ctor_set_uint8(v___x_2650_, sizeof(void*)*7, v_trackZetaDelta_2581_);
lean_ctor_set_uint8(v___x_2650_, sizeof(void*)*7 + 1, v_univApprox_2588_);
lean_ctor_set_uint8(v___x_2650_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2589_);
lean_ctor_set_uint8(v___x_2650_, sizeof(void*)*7 + 3, v_cacheInferType_2590_);
lean_inc(v___x_2549_);
lean_inc(v___x_2599_);
v___x_2651_ = l_Lean_Meta_isExprDefEq(v___x_2599_, v___x_2549_, v___x_2650_, v___y_2477_, v___y_2478_, v___y_2479_);
lean_dec_ref_known(v___x_2650_, 7);
v___y_2601_ = v___x_2651_;
goto v___jp_2600_;
}
else
{
lean_object* v___x_2652_; 
lean_dec_ref_known(v___x_2595_, 1);
lean_inc(v___x_2549_);
lean_inc(v___x_2599_);
v___x_2652_ = l_Lean_Meta_isExprDefEq(v___x_2599_, v___x_2549_, v___x_2596_, v___y_2477_, v___y_2478_, v___y_2479_);
lean_dec_ref_known(v___x_2596_, 7);
v___y_2601_ = v___x_2652_;
goto v___jp_2600_;
}
v___jp_2600_:
{
if (lean_ptr_tag(v___y_2601_) == 0)
{
lean_object* v_a_2602_; uint8_t v___x_2603_; 
v_a_2602_ = lean_ctor_get(v___y_2601_, 0);
lean_inc(v_a_2602_);
lean_dec_ref_known(v___y_2601_, 1);
v___x_2603_ = lean_unbox(v_a_2602_);
lean_dec(v_a_2602_);
if (v___x_2603_ == 0)
{
lean_object* v_toCold_2604_; lean_object* v_options_2605_; uint8_t v_hasTrace_2606_; 
v_toCold_2604_ = lean_ctor_get(v___y_2478_, 0);
v_options_2605_ = lean_ctor_get(v_toCold_2604_, 2);
v_hasTrace_2606_ = lean_ctor_get_uint8(v_options_2605_, sizeof(void*)*1);
if (v_hasTrace_2606_ == 0)
{
lean_del_object(v___x_2555_);
goto v___jp_2513_;
}
else
{
lean_object* v_inheritedTraceOptions_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; uint8_t v___x_2610_; 
v_inheritedTraceOptions_2607_ = lean_ctor_get(v_toCold_2604_, 11);
v___x_2608_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_2609_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6);
v___x_2610_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2607_, v_options_2605_, v___x_2609_);
if (v___x_2610_ == 0)
{
lean_del_object(v___x_2555_);
goto v___jp_2513_;
}
else
{
lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2614_; 
v___x_2611_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8);
v___x_2612_ = l_Nat_reprFast(v_val_2466_);
if (v_isShared_2556_ == 0)
{
lean_ctor_set_tag(v___x_2555_, 3);
lean_ctor_set(v___x_2555_, 0, v___x_2612_);
v___x_2614_ = v___x_2555_;
goto v_reusejp_2613_;
}
else
{
lean_object* v_reuseFailAlloc_2638_; 
v_reuseFailAlloc_2638_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2638_, 0, v___x_2612_);
v___x_2614_ = v_reuseFailAlloc_2638_;
goto v_reusejp_2613_;
}
v_reusejp_2613_:
{
lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; 
v___x_2615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2615_, 0, v___x_2614_);
v___x_2616_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2616_, 0, v___x_2611_);
lean_ctor_set(v___x_2616_, 1, v___x_2615_);
v___x_2617_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9);
v___x_2618_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2618_, 0, v___x_2616_);
lean_ctor_set(v___x_2618_, 1, v___x_2617_);
v___x_2619_ = l_Nat_reprFast(v_a_2474_);
v___x_2620_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2620_, 0, v___x_2619_);
v___x_2621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2621_, 0, v___x_2620_);
v___x_2622_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2622_, 0, v___x_2618_);
lean_ctor_set(v___x_2622_, 1, v___x_2621_);
v___x_2623_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11);
v___x_2624_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2624_, 0, v___x_2622_);
lean_ctor_set(v___x_2624_, 1, v___x_2623_);
lean_inc_ref(v_e_2469_);
v___x_2625_ = l_Lean_MessageData_ofExpr(v_e_2469_);
v___x_2626_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2626_, 0, v___x_2624_);
lean_ctor_set(v___x_2626_, 1, v___x_2625_);
v___x_2627_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15);
v___x_2628_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2628_, 0, v___x_2626_);
lean_ctor_set(v___x_2628_, 1, v___x_2627_);
lean_inc(v___x_2599_);
v___x_2629_ = l_Lean_MessageData_ofExpr(v___x_2599_);
v___x_2630_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2630_, 0, v___x_2628_);
lean_ctor_set(v___x_2630_, 1, v___x_2629_);
v___x_2631_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__17, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__17_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__17);
v___x_2632_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2632_, 0, v___x_2630_);
lean_ctor_set(v___x_2632_, 1, v___x_2631_);
lean_inc(v___x_2549_);
v___x_2633_ = l_Lean_MessageData_ofExpr(v___x_2549_);
v___x_2634_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2634_, 0, v___x_2632_);
lean_ctor_set(v___x_2634_, 1, v___x_2633_);
v___x_2635_ = l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(v___x_2608_, v___x_2634_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
if (lean_ptr_tag(v___x_2635_) == 0)
{
lean_object* v_a_2636_; lean_object* v___x_2637_; 
v_a_2636_ = lean_ctor_get(v___x_2635_, 0);
lean_inc(v_a_2636_);
lean_dec_ref_known(v___x_2635_, 1);
lean_inc(v_a_2474_);
v___x_2637_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2465_, v_val_2466_, v_a_2474_, v___x_2508_, v_a_2636_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
v___y_2487_ = v___x_2637_;
goto v___jp_2486_;
}
else
{
lean_dec(v_a_2474_);
lean_dec_ref(v_e_2469_);
return v___x_2635_;
}
}
}
}
}
else
{
lean_del_object(v___x_2555_);
v_a_2482_ = v___x_2508_;
goto v___jp_2481_;
}
}
else
{
lean_object* v_a_2639_; lean_object* v___x_2641_; uint8_t v_isShared_2642_; uint8_t v_isSharedCheck_2646_; 
lean_del_object(v___x_2555_);
lean_dec(v_a_2474_);
lean_dec_ref(v_e_2469_);
v_a_2639_ = lean_ctor_get(v___y_2601_, 0);
v_isSharedCheck_2646_ = !lean_is_exclusive(v___y_2601_);
if (v_isSharedCheck_2646_ == 0)
{
v___x_2641_ = v___y_2601_;
v_isShared_2642_ = v_isSharedCheck_2646_;
goto v_resetjp_2640_;
}
else
{
lean_inc(v_a_2639_);
lean_dec(v___y_2601_);
v___x_2641_ = lean_box(0);
v_isShared_2642_ = v_isSharedCheck_2646_;
goto v_resetjp_2640_;
}
v_resetjp_2640_:
{
lean_object* v___x_2644_; 
if (v_isShared_2642_ == 0)
{
v___x_2644_ = v___x_2641_;
goto v_reusejp_2643_;
}
else
{
lean_object* v_reuseFailAlloc_2645_; 
v_reuseFailAlloc_2645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2645_, 0, v_a_2639_);
v___x_2644_ = v_reuseFailAlloc_2645_;
goto v_reusejp_2643_;
}
v_reusejp_2643_:
{
return v___x_2644_;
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
lean_object* v___x_2656_; uint8_t v___x_2657_; lean_object* v___x_2658_; 
lean_dec(v___x_2552_);
v___x_2656_ = lean_unsigned_to_nat(0u);
v___x_2657_ = 0;
lean_inc(v___x_2549_);
lean_inc(v_a_2474_);
v___x_2658_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg(v_val_2465_, v_val_2466_, v_a_2474_, v_next_2470_, v___x_2472_, v___x_2473_, v___x_2472_, v_params_2471_, v___x_2549_, v___x_2656_, v___x_2657_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
if (lean_ptr_tag(v___x_2658_) == 0)
{
lean_object* v_a_2659_; uint8_t v___x_2660_; 
v_a_2659_ = lean_ctor_get(v___x_2658_, 0);
lean_inc(v_a_2659_);
lean_dec_ref_known(v___x_2658_, 1);
v___x_2660_ = lean_unbox(v_a_2659_);
lean_dec(v_a_2659_);
if (v___x_2660_ == 0)
{
lean_object* v_toCold_2661_; lean_object* v_options_2662_; uint8_t v_hasTrace_2663_; 
v_toCold_2661_ = lean_ctor_get(v___y_2478_, 0);
v_options_2662_ = lean_ctor_get(v_toCold_2661_, 2);
v_hasTrace_2663_ = lean_ctor_get_uint8(v_options_2662_, sizeof(void*)*1);
if (v_hasTrace_2663_ == 0)
{
goto v___jp_2509_;
}
else
{
lean_object* v_inheritedTraceOptions_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; uint8_t v___x_2667_; 
v_inheritedTraceOptions_2664_ = lean_ctor_get(v_toCold_2661_, 11);
v___x_2665_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_2666_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6);
v___x_2667_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2664_, v_options_2662_, v___x_2666_);
if (v___x_2667_ == 0)
{
goto v___jp_2509_;
}
else
{
lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; 
v___x_2668_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8);
v___x_2669_ = l_Nat_reprFast(v_val_2466_);
v___x_2670_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2670_, 0, v___x_2669_);
v___x_2671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2671_, 0, v___x_2670_);
v___x_2672_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2672_, 0, v___x_2668_);
lean_ctor_set(v___x_2672_, 1, v___x_2671_);
v___x_2673_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9);
v___x_2674_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2674_, 0, v___x_2672_);
lean_ctor_set(v___x_2674_, 1, v___x_2673_);
v___x_2675_ = l_Nat_reprFast(v_a_2474_);
v___x_2676_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2676_, 0, v___x_2675_);
v___x_2677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2677_, 0, v___x_2676_);
v___x_2678_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2678_, 0, v___x_2674_);
lean_ctor_set(v___x_2678_, 1, v___x_2677_);
v___x_2679_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11);
v___x_2680_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2680_, 0, v___x_2678_);
lean_ctor_set(v___x_2680_, 1, v___x_2679_);
lean_inc_ref(v_e_2469_);
v___x_2681_ = l_Lean_MessageData_ofExpr(v_e_2469_);
v___x_2682_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2682_, 0, v___x_2680_);
lean_ctor_set(v___x_2682_, 1, v___x_2681_);
v___x_2683_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15);
v___x_2684_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2684_, 0, v___x_2682_);
lean_ctor_set(v___x_2684_, 1, v___x_2683_);
lean_inc(v___x_2549_);
v___x_2685_ = l_Lean_MessageData_ofExpr(v___x_2549_);
v___x_2686_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2686_, 0, v___x_2684_);
lean_ctor_set(v___x_2686_, 1, v___x_2685_);
v___x_2687_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__19, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__19_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__19);
v___x_2688_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2688_, 0, v___x_2686_);
lean_ctor_set(v___x_2688_, 1, v___x_2687_);
v___x_2689_ = l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(v___x_2665_, v___x_2688_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
if (lean_ptr_tag(v___x_2689_) == 0)
{
lean_object* v_a_2690_; lean_object* v___x_2691_; 
v_a_2690_ = lean_ctor_get(v___x_2689_, 0);
lean_inc(v_a_2690_);
lean_dec_ref_known(v___x_2689_, 1);
lean_inc(v_a_2474_);
v___x_2691_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2465_, v_val_2466_, v_a_2474_, v___x_2508_, v_a_2690_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
v___y_2487_ = v___x_2691_;
goto v___jp_2486_;
}
else
{
lean_dec(v_a_2474_);
lean_dec_ref(v_e_2469_);
return v___x_2689_;
}
}
}
}
else
{
v_a_2482_ = v___x_2508_;
goto v___jp_2481_;
}
}
else
{
lean_object* v_a_2692_; lean_object* v___x_2694_; uint8_t v_isShared_2695_; uint8_t v_isSharedCheck_2699_; 
lean_dec(v_a_2474_);
lean_dec_ref(v_e_2469_);
v_a_2692_ = lean_ctor_get(v___x_2658_, 0);
v_isSharedCheck_2699_ = !lean_is_exclusive(v___x_2658_);
if (v_isSharedCheck_2699_ == 0)
{
v___x_2694_ = v___x_2658_;
v_isShared_2695_ = v_isSharedCheck_2699_;
goto v_resetjp_2693_;
}
else
{
lean_inc(v_a_2692_);
lean_dec(v___x_2658_);
v___x_2694_ = lean_box(0);
v_isShared_2695_ = v_isSharedCheck_2699_;
goto v_resetjp_2693_;
}
v_resetjp_2693_:
{
lean_object* v___x_2697_; 
if (v_isShared_2695_ == 0)
{
v___x_2697_ = v___x_2694_;
goto v_reusejp_2696_;
}
else
{
lean_object* v_reuseFailAlloc_2698_; 
v_reuseFailAlloc_2698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2698_, 0, v_a_2692_);
v___x_2697_ = v_reuseFailAlloc_2698_;
goto v_reusejp_2696_;
}
v_reusejp_2696_:
{
return v___x_2697_;
}
}
}
}
}
else
{
lean_object* v_a_2700_; lean_object* v___x_2702_; uint8_t v_isShared_2703_; uint8_t v_isSharedCheck_2707_; 
lean_dec(v_a_2474_);
lean_dec_ref(v_e_2469_);
v_a_2700_ = lean_ctor_get(v___x_2550_, 0);
v_isSharedCheck_2707_ = !lean_is_exclusive(v___x_2550_);
if (v_isSharedCheck_2707_ == 0)
{
v___x_2702_ = v___x_2550_;
v_isShared_2703_ = v_isSharedCheck_2707_;
goto v_resetjp_2701_;
}
else
{
lean_inc(v_a_2700_);
lean_dec(v___x_2550_);
v___x_2702_ = lean_box(0);
v_isShared_2703_ = v_isSharedCheck_2707_;
goto v_resetjp_2701_;
}
v_resetjp_2701_:
{
lean_object* v___x_2705_; 
if (v_isShared_2703_ == 0)
{
v___x_2705_ = v___x_2702_;
goto v_reusejp_2704_;
}
else
{
lean_object* v_reuseFailAlloc_2706_; 
v_reuseFailAlloc_2706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2706_, 0, v_a_2700_);
v___x_2705_ = v_reuseFailAlloc_2706_;
goto v_reusejp_2704_;
}
v_reusejp_2704_:
{
return v___x_2705_;
}
}
}
}
}
}
else
{
lean_object* v_a_2708_; lean_object* v___x_2710_; uint8_t v_isShared_2711_; uint8_t v_isSharedCheck_2715_; 
lean_dec(v_a_2474_);
lean_dec_ref(v_e_2469_);
v_a_2708_ = lean_ctor_get(v___x_2516_, 0);
v_isSharedCheck_2715_ = !lean_is_exclusive(v___x_2516_);
if (v_isSharedCheck_2715_ == 0)
{
v___x_2710_ = v___x_2516_;
v_isShared_2711_ = v_isSharedCheck_2715_;
goto v_resetjp_2709_;
}
else
{
lean_inc(v_a_2708_);
lean_dec(v___x_2516_);
v___x_2710_ = lean_box(0);
v_isShared_2711_ = v_isSharedCheck_2715_;
goto v_resetjp_2709_;
}
v_resetjp_2709_:
{
lean_object* v___x_2713_; 
if (v_isShared_2711_ == 0)
{
v___x_2713_ = v___x_2710_;
goto v_reusejp_2712_;
}
else
{
lean_object* v_reuseFailAlloc_2714_; 
v_reuseFailAlloc_2714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2714_, 0, v_a_2708_);
v___x_2713_ = v_reuseFailAlloc_2714_;
goto v_reusejp_2712_;
}
v_reusejp_2712_:
{
return v___x_2713_;
}
}
}
v___jp_2509_:
{
lean_object* v___x_2510_; 
lean_inc(v_a_2474_);
v___x_2510_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2465_, v_val_2466_, v_a_2474_, v___x_2508_, v___x_2508_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
v___y_2487_ = v___x_2510_;
goto v___jp_2486_;
}
v___jp_2511_:
{
lean_object* v___x_2512_; 
lean_inc(v_a_2474_);
v___x_2512_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2465_, v_val_2466_, v_a_2474_, v___x_2508_, v___x_2508_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
v___y_2487_ = v___x_2512_;
goto v___jp_2486_;
}
v___jp_2513_:
{
lean_object* v___x_2514_; 
lean_inc(v_a_2474_);
v___x_2514_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2465_, v_val_2466_, v_a_2474_, v___x_2508_, v___x_2508_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
v___y_2487_ = v___x_2514_;
goto v___jp_2486_;
}
}
v___jp_2481_:
{
lean_object* v___x_2483_; lean_object* v___x_2484_; 
v___x_2483_ = lean_unsigned_to_nat(1u);
v___x_2484_ = lean_nat_add(v_a_2474_, v___x_2483_);
lean_dec(v_a_2474_);
v_a_2474_ = v___x_2484_;
v_b_2475_ = v_a_2482_;
goto _start;
}
v___jp_2486_:
{
if (lean_ptr_tag(v___y_2487_) == 0)
{
lean_object* v_a_2488_; lean_object* v___x_2490_; uint8_t v_isShared_2491_; uint8_t v_isSharedCheck_2497_; 
v_a_2488_ = lean_ctor_get(v___y_2487_, 0);
v_isSharedCheck_2497_ = !lean_is_exclusive(v___y_2487_);
if (v_isSharedCheck_2497_ == 0)
{
v___x_2490_ = v___y_2487_;
v_isShared_2491_ = v_isSharedCheck_2497_;
goto v_resetjp_2489_;
}
else
{
lean_inc(v_a_2488_);
lean_dec(v___y_2487_);
v___x_2490_ = lean_box(0);
v_isShared_2491_ = v_isSharedCheck_2497_;
goto v_resetjp_2489_;
}
v_resetjp_2489_:
{
if (lean_obj_tag(v_a_2488_) == 0)
{
lean_object* v_a_2492_; lean_object* v___x_2494_; 
lean_dec(v_a_2474_);
lean_dec_ref(v_e_2469_);
v_a_2492_ = lean_ctor_get(v_a_2488_, 0);
lean_inc(v_a_2492_);
lean_dec_ref_known(v_a_2488_, 1);
if (v_isShared_2491_ == 0)
{
lean_ctor_set(v___x_2490_, 0, v_a_2492_);
v___x_2494_ = v___x_2490_;
goto v_reusejp_2493_;
}
else
{
lean_object* v_reuseFailAlloc_2495_; 
v_reuseFailAlloc_2495_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2495_, 0, v_a_2492_);
v___x_2494_ = v_reuseFailAlloc_2495_;
goto v_reusejp_2493_;
}
v_reusejp_2493_:
{
return v___x_2494_;
}
}
else
{
lean_object* v_a_2496_; 
lean_del_object(v___x_2490_);
v_a_2496_ = lean_ctor_get(v_a_2488_, 0);
lean_inc(v_a_2496_);
lean_dec_ref_known(v_a_2488_, 1);
v_a_2482_ = v_a_2496_;
goto v___jp_2481_;
}
}
}
else
{
lean_object* v_a_2498_; lean_object* v___x_2500_; uint8_t v_isShared_2501_; uint8_t v_isSharedCheck_2505_; 
lean_dec(v_a_2474_);
lean_dec_ref(v_e_2469_);
v_a_2498_ = lean_ctor_get(v___y_2487_, 0);
v_isSharedCheck_2505_ = !lean_is_exclusive(v___y_2487_);
if (v_isSharedCheck_2505_ == 0)
{
v___x_2500_ = v___y_2487_;
v_isShared_2501_ = v_isSharedCheck_2505_;
goto v_resetjp_2499_;
}
else
{
lean_inc(v_a_2498_);
lean_dec(v___y_2487_);
v___x_2500_ = lean_box(0);
v_isShared_2501_ = v_isSharedCheck_2505_;
goto v_resetjp_2499_;
}
v_resetjp_2499_:
{
lean_object* v___x_2503_; 
if (v_isShared_2501_ == 0)
{
v___x_2503_ = v___x_2500_;
goto v_reusejp_2502_;
}
else
{
lean_object* v_reuseFailAlloc_2504_; 
v_reuseFailAlloc_2504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2504_, 0, v_a_2498_);
v___x_2503_ = v_reuseFailAlloc_2504_;
goto v_reusejp_2502_;
}
v_reusejp_2502_:
{
return v___x_2503_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___boxed(lean_object* v_val_2716_, lean_object* v_val_2717_, lean_object* v_upperBound_2718_, lean_object* v_args_2719_, lean_object* v_e_2720_, lean_object* v_next_2721_, lean_object* v_params_2722_, lean_object* v___x_2723_, lean_object* v___x_2724_, lean_object* v_a_2725_, lean_object* v_b_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_, lean_object* v___y_2731_){
_start:
{
lean_object* v_res_2732_; 
v_res_2732_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg(v_val_2716_, v_val_2717_, v_upperBound_2718_, v_args_2719_, v_e_2720_, v_next_2721_, v_params_2722_, v___x_2723_, v___x_2724_, v_a_2725_, v_b_2726_, v___y_2727_, v___y_2728_, v___y_2729_, v___y_2730_);
lean_dec(v___y_2730_);
lean_dec_ref(v___y_2729_);
lean_dec(v___y_2728_);
lean_dec_ref(v___y_2727_);
lean_dec(v___x_2724_);
lean_dec(v___x_2723_);
lean_dec_ref(v_params_2722_);
lean_dec(v_next_2721_);
lean_dec_ref(v_args_2719_);
lean_dec(v_upperBound_2718_);
lean_dec(v_val_2717_);
lean_dec(v_val_2716_);
return v_res_2732_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1(lean_object* v_preDefs_2735_, lean_object* v___x_2736_, lean_object* v___x_2737_, lean_object* v_val_2738_, lean_object* v_a_2739_, lean_object* v_params_2740_, lean_object* v___x_2741_, lean_object* v___x_2742_, lean_object* v___x_2743_, lean_object* v_e_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_){
_start:
{
lean_object* v_f_2751_; lean_object* v_args_2752_; lean_object* v___x_2781_; uint8_t v___x_2782_; 
v___x_2781_ = l_Lean_Expr_getAppFn(v_e_2744_);
v___x_2782_ = l_Lean_Expr_isApp(v_e_2744_);
if (v___x_2782_ == 0)
{
lean_object* v___x_2783_; 
v___x_2783_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0));
v_f_2751_ = v___x_2781_;
v_args_2752_ = v___x_2783_;
goto v___jp_2750_;
}
else
{
lean_object* v___x_2784_; lean_object* v___x_2785_; 
v___x_2784_ = l_Lean_Expr_getAppNumArgs(v_e_2744_);
v___x_2785_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2784_, v_e_2744_);
lean_dec(v___x_2784_);
v_f_2751_ = v___x_2781_;
v_args_2752_ = v___x_2785_;
goto v___jp_2750_;
}
v___jp_2750_:
{
uint8_t v___x_2753_; 
v___x_2753_ = l_Lean_Expr_isConst(v_f_2751_);
if (v___x_2753_ == 0)
{
lean_object* v___x_2754_; lean_object* v___x_2755_; 
lean_dec_ref(v_args_2752_);
lean_dec_ref(v_f_2751_);
lean_dec_ref(v_e_2744_);
v___x_2754_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___closed__0));
v___x_2755_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2755_, 0, v___x_2754_);
return v___x_2755_;
}
else
{
lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; 
v___x_2756_ = l_Lean_Expr_constName_x21(v_f_2751_);
lean_dec_ref(v_f_2751_);
v___x_2757_ = lean_unsigned_to_nat(0u);
v___x_2758_ = l_Array_findIdx_x3f_loop___at___00Lean_Elab_getFixedParamsInfo_spec__3(v___x_2756_, v_preDefs_2735_, v___x_2757_);
lean_dec(v___x_2756_);
if (lean_obj_tag(v___x_2758_) == 1)
{
lean_object* v_val_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; 
v_val_2759_ = lean_ctor_get(v___x_2758_, 0);
lean_inc(v_val_2759_);
lean_dec_ref_known(v___x_2758_, 1);
v___x_2760_ = lean_array_get_borrowed(v___x_2736_, v___x_2737_, v_val_2759_);
v___x_2761_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg(v_val_2738_, v_val_2759_, v___x_2760_, v_args_2752_, v_e_2744_, v_a_2739_, v_params_2740_, v___x_2741_, v___x_2742_, v___x_2757_, v___x_2743_, v___y_2745_, v___y_2746_, v___y_2747_, v___y_2748_);
lean_dec_ref(v_args_2752_);
lean_dec(v_val_2759_);
if (lean_ptr_tag(v___x_2761_) == 0)
{
lean_object* v___x_2763_; uint8_t v_isShared_2764_; uint8_t v_isSharedCheck_2769_; 
v_isSharedCheck_2769_ = !lean_is_exclusive(v___x_2761_);
if (v_isSharedCheck_2769_ == 0)
{
lean_object* v_unused_2770_; 
v_unused_2770_ = lean_ctor_get(v___x_2761_, 0);
lean_dec(v_unused_2770_);
v___x_2763_ = v___x_2761_;
v_isShared_2764_ = v_isSharedCheck_2769_;
goto v_resetjp_2762_;
}
else
{
lean_dec(v___x_2761_);
v___x_2763_ = lean_box(0);
v_isShared_2764_ = v_isSharedCheck_2769_;
goto v_resetjp_2762_;
}
v_resetjp_2762_:
{
lean_object* v___x_2765_; lean_object* v___x_2767_; 
v___x_2765_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___closed__0));
if (v_isShared_2764_ == 0)
{
lean_ctor_set(v___x_2763_, 0, v___x_2765_);
v___x_2767_ = v___x_2763_;
goto v_reusejp_2766_;
}
else
{
lean_object* v_reuseFailAlloc_2768_; 
v_reuseFailAlloc_2768_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2768_, 0, v___x_2765_);
v___x_2767_ = v_reuseFailAlloc_2768_;
goto v_reusejp_2766_;
}
v_reusejp_2766_:
{
return v___x_2767_;
}
}
}
else
{
lean_object* v_a_2771_; lean_object* v___x_2773_; uint8_t v_isShared_2774_; uint8_t v_isSharedCheck_2778_; 
v_a_2771_ = lean_ctor_get(v___x_2761_, 0);
v_isSharedCheck_2778_ = !lean_is_exclusive(v___x_2761_);
if (v_isSharedCheck_2778_ == 0)
{
v___x_2773_ = v___x_2761_;
v_isShared_2774_ = v_isSharedCheck_2778_;
goto v_resetjp_2772_;
}
else
{
lean_inc(v_a_2771_);
lean_dec(v___x_2761_);
v___x_2773_ = lean_box(0);
v_isShared_2774_ = v_isSharedCheck_2778_;
goto v_resetjp_2772_;
}
v_resetjp_2772_:
{
lean_object* v___x_2776_; 
if (v_isShared_2774_ == 0)
{
v___x_2776_ = v___x_2773_;
goto v_reusejp_2775_;
}
else
{
lean_object* v_reuseFailAlloc_2777_; 
v_reuseFailAlloc_2777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2777_, 0, v_a_2771_);
v___x_2776_ = v_reuseFailAlloc_2777_;
goto v_reusejp_2775_;
}
v_reusejp_2775_:
{
return v___x_2776_;
}
}
}
}
else
{
lean_object* v___x_2779_; lean_object* v___x_2780_; 
lean_dec(v___x_2758_);
lean_dec_ref(v_args_2752_);
lean_dec_ref(v_e_2744_);
v___x_2779_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___closed__0));
v___x_2780_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2780_, 0, v___x_2779_);
return v___x_2780_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___boxed(lean_object* v_preDefs_2786_, lean_object* v___x_2787_, lean_object* v___x_2788_, lean_object* v_val_2789_, lean_object* v_a_2790_, lean_object* v_params_2791_, lean_object* v___x_2792_, lean_object* v___x_2793_, lean_object* v___x_2794_, lean_object* v_e_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_, lean_object* v___y_2800_){
_start:
{
lean_object* v_res_2801_; 
v_res_2801_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1(v_preDefs_2786_, v___x_2787_, v___x_2788_, v_val_2789_, v_a_2790_, v_params_2791_, v___x_2792_, v___x_2793_, v___x_2794_, v_e_2795_, v___y_2796_, v___y_2797_, v___y_2798_, v___y_2799_);
lean_dec(v___y_2799_);
lean_dec_ref(v___y_2798_);
lean_dec(v___y_2797_);
lean_dec_ref(v___y_2796_);
lean_dec(v___x_2793_);
lean_dec(v___x_2792_);
lean_dec_ref(v_params_2791_);
lean_dec(v_a_2790_);
lean_dec(v_val_2789_);
lean_dec_ref(v___x_2788_);
lean_dec(v___x_2787_);
lean_dec_ref(v_preDefs_2786_);
return v_res_2801_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__3(void){
_start:
{
lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; 
v___x_2805_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__2));
v___x_2806_ = lean_unsigned_to_nat(6u);
v___x_2807_ = lean_unsigned_to_nat(201u);
v___x_2808_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__1));
v___x_2809_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_2810_ = l_mkPanicMessageWithDecl(v___x_2809_, v___x_2808_, v___x_2807_, v___x_2806_, v___x_2805_);
return v___x_2810_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2(lean_object* v___x_2811_, lean_object* v___x_2812_, lean_object* v_a_2813_, lean_object* v_preDefs_2814_, lean_object* v_val_2815_, lean_object* v___x_2816_, lean_object* v___f_2817_, lean_object* v_params_2818_, lean_object* v_body_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_){
_start:
{
lean_object* v___x_2825_; lean_object* v___x_2826_; uint8_t v___x_2827_; 
v___x_2825_ = lean_array_get_size(v_params_2818_);
v___x_2826_ = lean_array_get(v___x_2811_, v___x_2812_, v_a_2813_);
v___x_2827_ = lean_nat_dec_eq(v___x_2825_, v___x_2826_);
if (v___x_2827_ == 0)
{
lean_object* v___x_2828_; lean_object* v___x_2829_; 
lean_dec(v___x_2826_);
lean_dec_ref(v_body_2819_);
lean_dec_ref(v_params_2818_);
lean_dec_ref(v___f_2817_);
lean_dec(v_val_2815_);
lean_dec_ref(v_preDefs_2814_);
lean_dec(v_a_2813_);
lean_dec_ref(v___x_2812_);
lean_dec(v___x_2811_);
v___x_2828_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__3, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__3);
v___x_2829_ = l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6(v___x_2828_, v___y_2820_, v___y_2821_, v___y_2822_, v___y_2823_);
return v___x_2829_;
}
else
{
lean_object* v___f_2830_; uint8_t v___x_2831_; lean_object* v___x_2832_; 
v___f_2830_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___boxed), 15, 9);
lean_closure_set(v___f_2830_, 0, v_preDefs_2814_);
lean_closure_set(v___f_2830_, 1, v___x_2811_);
lean_closure_set(v___f_2830_, 2, v___x_2812_);
lean_closure_set(v___f_2830_, 3, v_val_2815_);
lean_closure_set(v___f_2830_, 4, v_a_2813_);
lean_closure_set(v___f_2830_, 5, v_params_2818_);
lean_closure_set(v___f_2830_, 6, v___x_2825_);
lean_closure_set(v___f_2830_, 7, v___x_2826_);
lean_closure_set(v___f_2830_, 8, v___x_2816_);
v___x_2831_ = 0;
v___x_2832_ = l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7(v_body_2819_, v___f_2830_, v___f_2817_, v___x_2831_, v___x_2827_, v___y_2820_, v___y_2821_, v___y_2822_, v___y_2823_);
if (lean_ptr_tag(v___x_2832_) == 0)
{
lean_object* v___x_2834_; uint8_t v_isShared_2835_; uint8_t v_isSharedCheck_2839_; 
v_isSharedCheck_2839_ = !lean_is_exclusive(v___x_2832_);
if (v_isSharedCheck_2839_ == 0)
{
lean_object* v_unused_2840_; 
v_unused_2840_ = lean_ctor_get(v___x_2832_, 0);
lean_dec(v_unused_2840_);
v___x_2834_ = v___x_2832_;
v_isShared_2835_ = v_isSharedCheck_2839_;
goto v_resetjp_2833_;
}
else
{
lean_dec(v___x_2832_);
v___x_2834_ = lean_box(0);
v_isShared_2835_ = v_isSharedCheck_2839_;
goto v_resetjp_2833_;
}
v_resetjp_2833_:
{
lean_object* v___x_2837_; 
if (v_isShared_2835_ == 0)
{
lean_ctor_set(v___x_2834_, 0, v___x_2816_);
v___x_2837_ = v___x_2834_;
goto v_reusejp_2836_;
}
else
{
lean_object* v_reuseFailAlloc_2838_; 
v_reuseFailAlloc_2838_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2838_, 0, v___x_2816_);
v___x_2837_ = v_reuseFailAlloc_2838_;
goto v_reusejp_2836_;
}
v_reusejp_2836_:
{
return v___x_2837_;
}
}
}
else
{
lean_object* v_a_2841_; lean_object* v___x_2843_; uint8_t v_isShared_2844_; uint8_t v_isSharedCheck_2848_; 
v_a_2841_ = lean_ctor_get(v___x_2832_, 0);
v_isSharedCheck_2848_ = !lean_is_exclusive(v___x_2832_);
if (v_isSharedCheck_2848_ == 0)
{
v___x_2843_ = v___x_2832_;
v_isShared_2844_ = v_isSharedCheck_2848_;
goto v_resetjp_2842_;
}
else
{
lean_inc(v_a_2841_);
lean_dec(v___x_2832_);
v___x_2843_ = lean_box(0);
v_isShared_2844_ = v_isSharedCheck_2848_;
goto v_resetjp_2842_;
}
v_resetjp_2842_:
{
lean_object* v___x_2846_; 
if (v_isShared_2844_ == 0)
{
v___x_2846_ = v___x_2843_;
goto v_reusejp_2845_;
}
else
{
lean_object* v_reuseFailAlloc_2847_; 
v_reuseFailAlloc_2847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2847_, 0, v_a_2841_);
v___x_2846_ = v_reuseFailAlloc_2847_;
goto v_reusejp_2845_;
}
v_reusejp_2845_:
{
return v___x_2846_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___boxed(lean_object* v___x_2849_, lean_object* v___x_2850_, lean_object* v_a_2851_, lean_object* v_preDefs_2852_, lean_object* v_val_2853_, lean_object* v___x_2854_, lean_object* v___f_2855_, lean_object* v_params_2856_, lean_object* v_body_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_){
_start:
{
lean_object* v_res_2863_; 
v_res_2863_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2(v___x_2849_, v___x_2850_, v_a_2851_, v_preDefs_2852_, v_val_2853_, v___x_2854_, v___f_2855_, v_params_2856_, v_body_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_);
lean_dec(v___y_2861_);
lean_dec_ref(v___y_2860_);
lean_dec(v___y_2859_);
lean_dec_ref(v___y_2858_);
return v_res_2863_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg(lean_object* v___x_2865_, lean_object* v_preDefs_2866_, lean_object* v_val_2867_, lean_object* v_upperBound_2868_, lean_object* v_a_2869_, lean_object* v_b_2870_, lean_object* v___y_2871_, lean_object* v___y_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_){
_start:
{
uint8_t v___x_2876_; 
v___x_2876_ = lean_nat_dec_lt(v_a_2869_, v_upperBound_2868_);
if (v___x_2876_ == 0)
{
lean_object* v___x_2877_; 
lean_dec(v_a_2869_);
lean_dec(v_val_2867_);
lean_dec_ref(v_preDefs_2866_);
lean_dec_ref(v___x_2865_);
v___x_2877_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2877_, 0, v_b_2870_);
return v___x_2877_;
}
else
{
lean_object* v___x_2878_; lean_object* v_value_2879_; lean_object* v___f_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___f_2883_; uint8_t v___x_2884_; lean_object* v___x_2885_; 
v___x_2878_ = lean_array_fget_borrowed(v_preDefs_2866_, v_a_2869_);
v_value_2879_ = lean_ctor_get(v___x_2878_, 7);
v___f_2880_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___closed__0));
v___x_2881_ = lean_unsigned_to_nat(0u);
v___x_2882_ = lean_box(0);
lean_inc(v_val_2867_);
lean_inc_ref(v_preDefs_2866_);
lean_inc(v_a_2869_);
lean_inc_ref(v___x_2865_);
v___f_2883_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___boxed), 14, 7);
lean_closure_set(v___f_2883_, 0, v___x_2881_);
lean_closure_set(v___f_2883_, 1, v___x_2865_);
lean_closure_set(v___f_2883_, 2, v_a_2869_);
lean_closure_set(v___f_2883_, 3, v_preDefs_2866_);
lean_closure_set(v___f_2883_, 4, v_val_2867_);
lean_closure_set(v___f_2883_, 5, v___x_2882_);
lean_closure_set(v___f_2883_, 6, v___f_2880_);
v___x_2884_ = 0;
lean_inc_ref(v_value_2879_);
v___x_2885_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(v_value_2879_, v___f_2883_, v___x_2884_, v___y_2871_, v___y_2872_, v___y_2873_, v___y_2874_);
if (lean_ptr_tag(v___x_2885_) == 0)
{
lean_object* v___x_2886_; lean_object* v___x_2887_; 
lean_dec_ref_known(v___x_2885_, 1);
v___x_2886_ = lean_unsigned_to_nat(1u);
v___x_2887_ = lean_nat_add(v_a_2869_, v___x_2886_);
lean_dec(v_a_2869_);
v_a_2869_ = v___x_2887_;
v_b_2870_ = v___x_2882_;
goto _start;
}
else
{
lean_dec(v_a_2869_);
lean_dec(v_val_2867_);
lean_dec_ref(v_preDefs_2866_);
lean_dec_ref(v___x_2865_);
return v___x_2885_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___boxed(lean_object* v___x_2889_, lean_object* v_preDefs_2890_, lean_object* v_val_2891_, lean_object* v_upperBound_2892_, lean_object* v_a_2893_, lean_object* v_b_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_){
_start:
{
lean_object* v_res_2900_; 
v_res_2900_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg(v___x_2889_, v_preDefs_2890_, v_val_2891_, v_upperBound_2892_, v_a_2893_, v_b_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_);
lean_dec(v___y_2898_);
lean_dec_ref(v___y_2897_);
lean_dec(v___y_2896_);
lean_dec_ref(v___y_2895_);
lean_dec(v_upperBound_2892_);
return v_res_2900_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__1(size_t v_sz_2901_, size_t v_i_2902_, lean_object* v_bs_2903_){
_start:
{
uint8_t v___x_2904_; 
v___x_2904_ = lean_usize_dec_lt(v_i_2902_, v_sz_2901_);
if (v___x_2904_ == 0)
{
return v_bs_2903_;
}
else
{
lean_object* v_v_2905_; lean_object* v___x_2906_; lean_object* v_bs_x27_2907_; lean_object* v___x_2908_; size_t v___x_2909_; size_t v___x_2910_; lean_object* v___x_2911_; 
v_v_2905_ = lean_array_uget(v_bs_2903_, v_i_2902_);
v___x_2906_ = lean_unsigned_to_nat(0u);
v_bs_x27_2907_ = lean_array_uset(v_bs_2903_, v_i_2902_, v___x_2906_);
v___x_2908_ = lean_array_get_size(v_v_2905_);
lean_dec(v_v_2905_);
v___x_2909_ = ((size_t)1ULL);
v___x_2910_ = lean_usize_add(v_i_2902_, v___x_2909_);
v___x_2911_ = lean_array_uset(v_bs_x27_2907_, v_i_2902_, v___x_2908_);
v_i_2902_ = v___x_2910_;
v_bs_2903_ = v___x_2911_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__1___boxed(lean_object* v_sz_2913_, lean_object* v_i_2914_, lean_object* v_bs_2915_){
_start:
{
size_t v_sz_boxed_2916_; size_t v_i_boxed_2917_; lean_object* v_res_2918_; 
v_sz_boxed_2916_ = lean_unbox_usize(v_sz_2913_);
lean_dec(v_sz_2913_);
v_i_boxed_2917_ = lean_unbox_usize(v_i_2914_);
lean_dec(v_i_2914_);
v_res_2918_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__1(v_sz_boxed_2916_, v_i_boxed_2917_, v_bs_2915_);
return v_res_2918_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__0(size_t v_sz_2919_, size_t v_i_2920_, lean_object* v_bs_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_){
_start:
{
uint8_t v___x_2927_; 
v___x_2927_ = lean_usize_dec_lt(v_i_2920_, v_sz_2919_);
if (v___x_2927_ == 0)
{
lean_object* v___x_2928_; 
v___x_2928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2928_, 0, v_bs_2921_);
return v___x_2928_;
}
else
{
lean_object* v_v_2929_; lean_object* v_value_2930_; lean_object* v___x_2931_; lean_object* v_bs_x27_2932_; lean_object* v___x_2933_; 
v_v_2929_ = lean_array_uget_borrowed(v_bs_2921_, v_i_2920_);
v_value_2930_ = lean_ctor_get(v_v_2929_, 7);
lean_inc_ref(v_value_2930_);
v___x_2931_ = lean_unsigned_to_nat(0u);
v_bs_x27_2932_ = lean_array_uset(v_bs_2921_, v_i_2920_, v___x_2931_);
v___x_2933_ = l_Lean_Elab_getParamRevDeps(v_value_2930_, v___y_2922_, v___y_2923_, v___y_2924_, v___y_2925_);
if (lean_ptr_tag(v___x_2933_) == 0)
{
lean_object* v_a_2934_; size_t v___x_2935_; size_t v___x_2936_; lean_object* v___x_2937_; 
v_a_2934_ = lean_ctor_get(v___x_2933_, 0);
lean_inc(v_a_2934_);
lean_dec_ref_known(v___x_2933_, 1);
v___x_2935_ = ((size_t)1ULL);
v___x_2936_ = lean_usize_add(v_i_2920_, v___x_2935_);
v___x_2937_ = lean_array_uset(v_bs_x27_2932_, v_i_2920_, v_a_2934_);
v_i_2920_ = v___x_2936_;
v_bs_2921_ = v___x_2937_;
goto _start;
}
else
{
lean_object* v_a_2939_; lean_object* v___x_2941_; uint8_t v_isShared_2942_; uint8_t v_isSharedCheck_2946_; 
lean_dec_ref(v_bs_x27_2932_);
v_a_2939_ = lean_ctor_get(v___x_2933_, 0);
v_isSharedCheck_2946_ = !lean_is_exclusive(v___x_2933_);
if (v_isSharedCheck_2946_ == 0)
{
v___x_2941_ = v___x_2933_;
v_isShared_2942_ = v_isSharedCheck_2946_;
goto v_resetjp_2940_;
}
else
{
lean_inc(v_a_2939_);
lean_dec(v___x_2933_);
v___x_2941_ = lean_box(0);
v_isShared_2942_ = v_isSharedCheck_2946_;
goto v_resetjp_2940_;
}
v_resetjp_2940_:
{
lean_object* v___x_2944_; 
if (v_isShared_2942_ == 0)
{
v___x_2944_ = v___x_2941_;
goto v_reusejp_2943_;
}
else
{
lean_object* v_reuseFailAlloc_2945_; 
v_reuseFailAlloc_2945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2945_, 0, v_a_2939_);
v___x_2944_ = v_reuseFailAlloc_2945_;
goto v_reusejp_2943_;
}
v_reusejp_2943_:
{
return v___x_2944_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__0___boxed(lean_object* v_sz_2947_, lean_object* v_i_2948_, lean_object* v_bs_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_, lean_object* v___y_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_){
_start:
{
size_t v_sz_boxed_2955_; size_t v_i_boxed_2956_; lean_object* v_res_2957_; 
v_sz_boxed_2955_ = lean_unbox_usize(v_sz_2947_);
lean_dec(v_sz_2947_);
v_i_boxed_2956_ = lean_unbox_usize(v_i_2948_);
lean_dec(v_i_2948_);
v_res_2957_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__0(v_sz_boxed_2955_, v_i_boxed_2956_, v_bs_2949_, v___y_2950_, v___y_2951_, v___y_2952_, v___y_2953_);
lean_dec(v___y_2953_);
lean_dec_ref(v___y_2952_);
lean_dec(v___y_2951_);
lean_dec_ref(v___y_2950_);
return v_res_2957_;
}
}
static lean_object* _init_l_Lean_Elab_getFixedParamsInfo___closed__1(void){
_start:
{
lean_object* v___x_2959_; lean_object* v___x_2960_; 
v___x_2959_ = ((lean_object*)(l_Lean_Elab_getFixedParamsInfo___closed__0));
v___x_2960_ = l_Lean_stringToMessageData(v___x_2959_);
return v___x_2960_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamsInfo(lean_object* v_preDefs_2961_, lean_object* v_a_2962_, lean_object* v_a_2963_, lean_object* v_a_2964_, lean_object* v_a_2965_){
_start:
{
size_t v_sz_2967_; size_t v___x_2968_; lean_object* v___x_2969_; 
v_sz_2967_ = lean_array_size(v_preDefs_2961_);
v___x_2968_ = ((size_t)0ULL);
lean_inc_ref(v_preDefs_2961_);
v___x_2969_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__0(v_sz_2967_, v___x_2968_, v_preDefs_2961_, v_a_2962_, v_a_2963_, v_a_2964_, v_a_2965_);
if (lean_ptr_tag(v___x_2969_) == 0)
{
lean_object* v_a_2970_; size_t v_sz_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; 
v_a_2970_ = lean_ctor_get(v___x_2969_, 0);
lean_inc_n(v_a_2970_, 2);
lean_dec_ref_known(v___x_2969_, 1);
v_sz_2971_ = lean_array_size(v_a_2970_);
v___x_2972_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__1(v_sz_2971_, v___x_2968_, v_a_2970_);
v___x_2973_ = l_Lean_Elab_FixedParams_Info_init(v_a_2970_);
v___x_2974_ = lean_st_mk_ref(v___x_2973_);
v___x_2975_ = lean_st_ref_take(v___x_2974_);
v___x_2976_ = l_Lean_Elab_FixedParams_Info_addSelfCalls(v___x_2975_);
v___x_2977_ = lean_st_ref_put(v___x_2974_, v___x_2976_);
v___x_2978_ = lean_array_get_size(v_preDefs_2961_);
v___x_2979_ = lean_unsigned_to_nat(0u);
v___x_2980_ = lean_box(0);
lean_inc(v___x_2974_);
v___x_2981_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg(v___x_2972_, v_preDefs_2961_, v___x_2974_, v___x_2978_, v___x_2979_, v___x_2980_, v_a_2962_, v_a_2963_, v_a_2964_, v_a_2965_);
if (lean_ptr_tag(v___x_2981_) == 0)
{
lean_object* v___x_2983_; uint8_t v_isShared_2984_; uint8_t v_isSharedCheck_3021_; 
v_isSharedCheck_3021_ = !lean_is_exclusive(v___x_2981_);
if (v_isSharedCheck_3021_ == 0)
{
lean_object* v_unused_3022_; 
v_unused_3022_ = lean_ctor_get(v___x_2981_, 0);
lean_dec(v_unused_3022_);
v___x_2983_ = v___x_2981_;
v_isShared_2984_ = v_isSharedCheck_3021_;
goto v_resetjp_2982_;
}
else
{
lean_dec(v___x_2981_);
v___x_2983_ = lean_box(0);
v_isShared_2984_ = v_isSharedCheck_3021_;
goto v_resetjp_2982_;
}
v_resetjp_2982_:
{
lean_object* v___x_2985_; lean_object* v_toCold_2986_; lean_object* v_options_2987_; uint8_t v_hasTrace_2988_; 
v___x_2985_ = lean_st_ref_get(v___x_2974_);
lean_dec(v___x_2974_);
v_toCold_2986_ = lean_ctor_get(v_a_2964_, 0);
v_options_2987_ = lean_ctor_get(v_toCold_2986_, 2);
v_hasTrace_2988_ = lean_ctor_get_uint8(v_options_2987_, sizeof(void*)*1);
if (v_hasTrace_2988_ == 0)
{
lean_object* v___x_2990_; 
if (v_isShared_2984_ == 0)
{
lean_ctor_set(v___x_2983_, 0, v___x_2985_);
v___x_2990_ = v___x_2983_;
goto v_reusejp_2989_;
}
else
{
lean_object* v_reuseFailAlloc_2991_; 
v_reuseFailAlloc_2991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2991_, 0, v___x_2985_);
v___x_2990_ = v_reuseFailAlloc_2991_;
goto v_reusejp_2989_;
}
v_reusejp_2989_:
{
return v___x_2990_;
}
}
else
{
lean_object* v_inheritedTraceOptions_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; uint8_t v___x_2995_; 
v_inheritedTraceOptions_2992_ = lean_ctor_get(v_toCold_2986_, 11);
v___x_2993_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_2994_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6);
v___x_2995_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2992_, v_options_2987_, v___x_2994_);
if (v___x_2995_ == 0)
{
lean_object* v___x_2997_; 
if (v_isShared_2984_ == 0)
{
lean_ctor_set(v___x_2983_, 0, v___x_2985_);
v___x_2997_ = v___x_2983_;
goto v_reusejp_2996_;
}
else
{
lean_object* v_reuseFailAlloc_2998_; 
v_reuseFailAlloc_2998_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2998_, 0, v___x_2985_);
v___x_2997_ = v_reuseFailAlloc_2998_;
goto v_reusejp_2996_;
}
v_reusejp_2996_:
{
return v___x_2997_;
}
}
else
{
lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; 
lean_del_object(v___x_2983_);
v___x_2999_ = lean_obj_once(&l_Lean_Elab_getFixedParamsInfo___closed__1, &l_Lean_Elab_getFixedParamsInfo___closed__1_once, _init_l_Lean_Elab_getFixedParamsInfo___closed__1);
lean_inc(v___x_2985_);
v___x_3000_ = l_Lean_Elab_FixedParams_Info_format(v___x_2985_);
v___x_3001_ = l_Std_Format_indentD(v___x_3000_);
v___x_3002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3002_, 0, v___x_3001_);
v___x_3003_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3003_, 0, v___x_2999_);
lean_ctor_set(v___x_3003_, 1, v___x_3002_);
v___x_3004_ = l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(v___x_2993_, v___x_3003_, v_a_2962_, v_a_2963_, v_a_2964_, v_a_2965_);
if (lean_ptr_tag(v___x_3004_) == 0)
{
lean_object* v___x_3006_; uint8_t v_isShared_3007_; uint8_t v_isSharedCheck_3011_; 
v_isSharedCheck_3011_ = !lean_is_exclusive(v___x_3004_);
if (v_isSharedCheck_3011_ == 0)
{
lean_object* v_unused_3012_; 
v_unused_3012_ = lean_ctor_get(v___x_3004_, 0);
lean_dec(v_unused_3012_);
v___x_3006_ = v___x_3004_;
v_isShared_3007_ = v_isSharedCheck_3011_;
goto v_resetjp_3005_;
}
else
{
lean_dec(v___x_3004_);
v___x_3006_ = lean_box(0);
v_isShared_3007_ = v_isSharedCheck_3011_;
goto v_resetjp_3005_;
}
v_resetjp_3005_:
{
lean_object* v___x_3009_; 
if (v_isShared_3007_ == 0)
{
lean_ctor_set(v___x_3006_, 0, v___x_2985_);
v___x_3009_ = v___x_3006_;
goto v_reusejp_3008_;
}
else
{
lean_object* v_reuseFailAlloc_3010_; 
v_reuseFailAlloc_3010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3010_, 0, v___x_2985_);
v___x_3009_ = v_reuseFailAlloc_3010_;
goto v_reusejp_3008_;
}
v_reusejp_3008_:
{
return v___x_3009_;
}
}
}
else
{
lean_object* v_a_3013_; lean_object* v___x_3015_; uint8_t v_isShared_3016_; uint8_t v_isSharedCheck_3020_; 
lean_dec(v___x_2985_);
v_a_3013_ = lean_ctor_get(v___x_3004_, 0);
v_isSharedCheck_3020_ = !lean_is_exclusive(v___x_3004_);
if (v_isSharedCheck_3020_ == 0)
{
v___x_3015_ = v___x_3004_;
v_isShared_3016_ = v_isSharedCheck_3020_;
goto v_resetjp_3014_;
}
else
{
lean_inc(v_a_3013_);
lean_dec(v___x_3004_);
v___x_3015_ = lean_box(0);
v_isShared_3016_ = v_isSharedCheck_3020_;
goto v_resetjp_3014_;
}
v_resetjp_3014_:
{
lean_object* v___x_3018_; 
if (v_isShared_3016_ == 0)
{
v___x_3018_ = v___x_3015_;
goto v_reusejp_3017_;
}
else
{
lean_object* v_reuseFailAlloc_3019_; 
v_reuseFailAlloc_3019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3019_, 0, v_a_3013_);
v___x_3018_ = v_reuseFailAlloc_3019_;
goto v_reusejp_3017_;
}
v_reusejp_3017_:
{
return v___x_3018_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3023_; lean_object* v___x_3025_; uint8_t v_isShared_3026_; uint8_t v_isSharedCheck_3030_; 
lean_dec(v___x_2974_);
v_a_3023_ = lean_ctor_get(v___x_2981_, 0);
v_isSharedCheck_3030_ = !lean_is_exclusive(v___x_2981_);
if (v_isSharedCheck_3030_ == 0)
{
v___x_3025_ = v___x_2981_;
v_isShared_3026_ = v_isSharedCheck_3030_;
goto v_resetjp_3024_;
}
else
{
lean_inc(v_a_3023_);
lean_dec(v___x_2981_);
v___x_3025_ = lean_box(0);
v_isShared_3026_ = v_isSharedCheck_3030_;
goto v_resetjp_3024_;
}
v_resetjp_3024_:
{
lean_object* v___x_3028_; 
if (v_isShared_3026_ == 0)
{
v___x_3028_ = v___x_3025_;
goto v_reusejp_3027_;
}
else
{
lean_object* v_reuseFailAlloc_3029_; 
v_reuseFailAlloc_3029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3029_, 0, v_a_3023_);
v___x_3028_ = v_reuseFailAlloc_3029_;
goto v_reusejp_3027_;
}
v_reusejp_3027_:
{
return v___x_3028_;
}
}
}
}
else
{
lean_object* v_a_3031_; lean_object* v___x_3033_; uint8_t v_isShared_3034_; uint8_t v_isSharedCheck_3038_; 
lean_dec_ref(v_preDefs_2961_);
v_a_3031_ = lean_ctor_get(v___x_2969_, 0);
v_isSharedCheck_3038_ = !lean_is_exclusive(v___x_2969_);
if (v_isSharedCheck_3038_ == 0)
{
v___x_3033_ = v___x_2969_;
v_isShared_3034_ = v_isSharedCheck_3038_;
goto v_resetjp_3032_;
}
else
{
lean_inc(v_a_3031_);
lean_dec(v___x_2969_);
v___x_3033_ = lean_box(0);
v_isShared_3034_ = v_isSharedCheck_3038_;
goto v_resetjp_3032_;
}
v_resetjp_3032_:
{
lean_object* v___x_3036_; 
if (v_isShared_3034_ == 0)
{
v___x_3036_ = v___x_3033_;
goto v_reusejp_3035_;
}
else
{
lean_object* v_reuseFailAlloc_3037_; 
v_reuseFailAlloc_3037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3037_, 0, v_a_3031_);
v___x_3036_ = v_reuseFailAlloc_3037_;
goto v_reusejp_3035_;
}
v_reusejp_3035_:
{
return v___x_3036_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamsInfo___boxed(lean_object* v_preDefs_3039_, lean_object* v_a_3040_, lean_object* v_a_3041_, lean_object* v_a_3042_, lean_object* v_a_3043_, lean_object* v_a_3044_){
_start:
{
lean_object* v_res_3045_; 
v_res_3045_ = l_Lean_Elab_getFixedParamsInfo(v_preDefs_3039_, v_a_3040_, v_a_3041_, v_a_3042_, v_a_3043_);
lean_dec(v_a_3043_);
lean_dec_ref(v_a_3042_);
lean_dec(v_a_3041_);
lean_dec_ref(v_a_3040_);
return v_res_3045_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4(lean_object* v_val_3046_, lean_object* v_val_3047_, lean_object* v_next_3048_, lean_object* v_next_3049_, lean_object* v___x_3050_, lean_object* v___x_3051_, lean_object* v_upperBound_3052_, lean_object* v_params_3053_, lean_object* v___x_3054_, lean_object* v_inst_3055_, lean_object* v_R_3056_, lean_object* v_a_3057_, uint8_t v_b_3058_, lean_object* v_c_3059_, lean_object* v___y_3060_, lean_object* v___y_3061_, lean_object* v___y_3062_, lean_object* v___y_3063_){
_start:
{
lean_object* v___x_3065_; 
v___x_3065_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg(v_val_3046_, v_val_3047_, v_next_3048_, v_next_3049_, v___x_3050_, v___x_3051_, v_upperBound_3052_, v_params_3053_, v___x_3054_, v_a_3057_, v_b_3058_, v___y_3060_, v___y_3061_, v___y_3062_, v___y_3063_);
return v___x_3065_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___boxed(lean_object** _args){
lean_object* v_val_3066_ = _args[0];
lean_object* v_val_3067_ = _args[1];
lean_object* v_next_3068_ = _args[2];
lean_object* v_next_3069_ = _args[3];
lean_object* v___x_3070_ = _args[4];
lean_object* v___x_3071_ = _args[5];
lean_object* v_upperBound_3072_ = _args[6];
lean_object* v_params_3073_ = _args[7];
lean_object* v___x_3074_ = _args[8];
lean_object* v_inst_3075_ = _args[9];
lean_object* v_R_3076_ = _args[10];
lean_object* v_a_3077_ = _args[11];
lean_object* v_b_3078_ = _args[12];
lean_object* v_c_3079_ = _args[13];
lean_object* v___y_3080_ = _args[14];
lean_object* v___y_3081_ = _args[15];
lean_object* v___y_3082_ = _args[16];
lean_object* v___y_3083_ = _args[17];
lean_object* v___y_3084_ = _args[18];
_start:
{
uint8_t v_b_boxed_3085_; lean_object* v_res_3086_; 
v_b_boxed_3085_ = lean_unbox(v_b_3078_);
v_res_3086_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4(v_val_3066_, v_val_3067_, v_next_3068_, v_next_3069_, v___x_3070_, v___x_3071_, v_upperBound_3072_, v_params_3073_, v___x_3074_, v_inst_3075_, v_R_3076_, v_a_3077_, v_b_boxed_3085_, v_c_3079_, v___y_3080_, v___y_3081_, v___y_3082_, v___y_3083_);
lean_dec(v___y_3083_);
lean_dec_ref(v___y_3082_);
lean_dec(v___y_3081_);
lean_dec_ref(v___y_3080_);
lean_dec_ref(v_params_3073_);
lean_dec(v_upperBound_3072_);
lean_dec(v___x_3071_);
lean_dec(v___x_3070_);
lean_dec(v_next_3069_);
lean_dec(v_val_3067_);
lean_dec(v_val_3066_);
return v_res_3086_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5(lean_object* v_val_3087_, lean_object* v_val_3088_, lean_object* v_upperBound_3089_, lean_object* v_args_3090_, lean_object* v_e_3091_, lean_object* v_next_3092_, lean_object* v_params_3093_, lean_object* v___x_3094_, lean_object* v___x_3095_, lean_object* v_inst_3096_, lean_object* v_R_3097_, lean_object* v_a_3098_, lean_object* v_b_3099_, lean_object* v_c_3100_, lean_object* v___y_3101_, lean_object* v___y_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_){
_start:
{
lean_object* v___x_3106_; 
v___x_3106_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg(v_val_3087_, v_val_3088_, v_upperBound_3089_, v_args_3090_, v_e_3091_, v_next_3092_, v_params_3093_, v___x_3094_, v___x_3095_, v_a_3098_, v_b_3099_, v___y_3101_, v___y_3102_, v___y_3103_, v___y_3104_);
return v___x_3106_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___boxed(lean_object** _args){
lean_object* v_val_3107_ = _args[0];
lean_object* v_val_3108_ = _args[1];
lean_object* v_upperBound_3109_ = _args[2];
lean_object* v_args_3110_ = _args[3];
lean_object* v_e_3111_ = _args[4];
lean_object* v_next_3112_ = _args[5];
lean_object* v_params_3113_ = _args[6];
lean_object* v___x_3114_ = _args[7];
lean_object* v___x_3115_ = _args[8];
lean_object* v_inst_3116_ = _args[9];
lean_object* v_R_3117_ = _args[10];
lean_object* v_a_3118_ = _args[11];
lean_object* v_b_3119_ = _args[12];
lean_object* v_c_3120_ = _args[13];
lean_object* v___y_3121_ = _args[14];
lean_object* v___y_3122_ = _args[15];
lean_object* v___y_3123_ = _args[16];
lean_object* v___y_3124_ = _args[17];
lean_object* v___y_3125_ = _args[18];
_start:
{
lean_object* v_res_3126_; 
v_res_3126_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5(v_val_3107_, v_val_3108_, v_upperBound_3109_, v_args_3110_, v_e_3111_, v_next_3112_, v_params_3113_, v___x_3114_, v___x_3115_, v_inst_3116_, v_R_3117_, v_a_3118_, v_b_3119_, v_c_3120_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_);
lean_dec(v___y_3124_);
lean_dec_ref(v___y_3123_);
lean_dec(v___y_3122_);
lean_dec_ref(v___y_3121_);
lean_dec(v___x_3115_);
lean_dec(v___x_3114_);
lean_dec_ref(v_params_3113_);
lean_dec(v_next_3112_);
lean_dec_ref(v_args_3110_);
lean_dec(v_upperBound_3109_);
lean_dec(v_val_3108_);
lean_dec(v_val_3107_);
return v_res_3126_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8(lean_object* v___x_3127_, lean_object* v_preDefs_3128_, lean_object* v_val_3129_, lean_object* v_upperBound_3130_, lean_object* v_inst_3131_, lean_object* v_R_3132_, lean_object* v_a_3133_, lean_object* v_b_3134_, lean_object* v_c_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_){
_start:
{
lean_object* v___x_3141_; 
v___x_3141_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg(v___x_3127_, v_preDefs_3128_, v_val_3129_, v_upperBound_3130_, v_a_3133_, v_b_3134_, v___y_3136_, v___y_3137_, v___y_3138_, v___y_3139_);
return v___x_3141_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___boxed(lean_object* v___x_3142_, lean_object* v_preDefs_3143_, lean_object* v_val_3144_, lean_object* v_upperBound_3145_, lean_object* v_inst_3146_, lean_object* v_R_3147_, lean_object* v_a_3148_, lean_object* v_b_3149_, lean_object* v_c_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_, lean_object* v___y_3154_, lean_object* v___y_3155_){
_start:
{
lean_object* v_res_3156_; 
v_res_3156_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8(v___x_3142_, v_preDefs_3143_, v_val_3144_, v_upperBound_3145_, v_inst_3146_, v_R_3147_, v_a_3148_, v_b_3149_, v_c_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_);
lean_dec(v___y_3154_);
lean_dec_ref(v___y_3153_);
lean_dec(v___y_3152_);
lean_dec_ref(v___y_3151_);
lean_dec(v_upperBound_3145_);
return v_res_3156_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9(lean_object* v_00_u03b2_3157_, lean_object* v_m_3158_, lean_object* v_a_3159_){
_start:
{
lean_object* v___x_3160_; 
v___x_3160_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg(v_m_3158_, v_a_3159_);
return v___x_3160_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___boxed(lean_object* v_00_u03b2_3161_, lean_object* v_m_3162_, lean_object* v_a_3163_){
_start:
{
lean_object* v_res_3164_; 
v_res_3164_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9(v_00_u03b2_3161_, v_m_3162_, v_a_3163_);
lean_dec_ref(v_a_3163_);
lean_dec_ref(v_m_3162_);
return v_res_3164_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12(lean_object* v_upperBound_3165_, lean_object* v___x_3166_, lean_object* v_pre_3167_, lean_object* v_post_3168_, uint8_t v_usedLetOnly_3169_, uint8_t v_skipConstInApp_3170_, uint8_t v_skipInstances_3171_, lean_object* v___x_3172_, lean_object* v_inst_3173_, lean_object* v_R_3174_, lean_object* v_a_3175_, lean_object* v_b_3176_, lean_object* v_c_3177_, lean_object* v___y_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_){
_start:
{
lean_object* v___x_3184_; 
v___x_3184_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg(v_upperBound_3165_, v___x_3166_, v_pre_3167_, v_post_3168_, v_usedLetOnly_3169_, v_skipConstInApp_3170_, v_skipInstances_3171_, v_a_3175_, v_b_3176_, v___y_3178_, v___y_3179_, v___y_3180_, v___y_3181_, v___y_3182_);
return v___x_3184_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___boxed(lean_object** _args){
lean_object* v_upperBound_3185_ = _args[0];
lean_object* v___x_3186_ = _args[1];
lean_object* v_pre_3187_ = _args[2];
lean_object* v_post_3188_ = _args[3];
lean_object* v_usedLetOnly_3189_ = _args[4];
lean_object* v_skipConstInApp_3190_ = _args[5];
lean_object* v_skipInstances_3191_ = _args[6];
lean_object* v___x_3192_ = _args[7];
lean_object* v_inst_3193_ = _args[8];
lean_object* v_R_3194_ = _args[9];
lean_object* v_a_3195_ = _args[10];
lean_object* v_b_3196_ = _args[11];
lean_object* v_c_3197_ = _args[12];
lean_object* v___y_3198_ = _args[13];
lean_object* v___y_3199_ = _args[14];
lean_object* v___y_3200_ = _args[15];
lean_object* v___y_3201_ = _args[16];
lean_object* v___y_3202_ = _args[17];
lean_object* v___y_3203_ = _args[18];
_start:
{
uint8_t v_usedLetOnly_boxed_3204_; uint8_t v_skipConstInApp_boxed_3205_; uint8_t v_skipInstances_boxed_3206_; lean_object* v_res_3207_; 
v_usedLetOnly_boxed_3204_ = lean_unbox(v_usedLetOnly_3189_);
v_skipConstInApp_boxed_3205_ = lean_unbox(v_skipConstInApp_3190_);
v_skipInstances_boxed_3206_ = lean_unbox(v_skipInstances_3191_);
v_res_3207_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12(v_upperBound_3185_, v___x_3186_, v_pre_3187_, v_post_3188_, v_usedLetOnly_boxed_3204_, v_skipConstInApp_boxed_3205_, v_skipInstances_boxed_3206_, v___x_3192_, v_inst_3193_, v_R_3194_, v_a_3195_, v_b_3196_, v_c_3197_, v___y_3198_, v___y_3199_, v___y_3200_, v___y_3201_, v___y_3202_);
lean_dec(v___y_3202_);
lean_dec_ref(v___y_3201_);
lean_dec(v___y_3200_);
lean_dec_ref(v___y_3199_);
lean_dec(v___y_3198_);
lean_dec(v___x_3192_);
lean_dec_ref(v___x_3186_);
lean_dec(v_upperBound_3185_);
return v_res_3207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16(lean_object* v_00_u03b1_3208_, lean_object* v_name_3209_, uint8_t v_bi_3210_, lean_object* v_type_3211_, lean_object* v_k_3212_, uint8_t v_kind_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_, lean_object* v___y_3218_){
_start:
{
lean_object* v___x_3220_; 
v___x_3220_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(v_name_3209_, v_bi_3210_, v_type_3211_, v_k_3212_, v_kind_3213_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_);
return v___x_3220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___boxed(lean_object* v_00_u03b1_3221_, lean_object* v_name_3222_, lean_object* v_bi_3223_, lean_object* v_type_3224_, lean_object* v_k_3225_, lean_object* v_kind_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_){
_start:
{
uint8_t v_bi_boxed_3233_; uint8_t v_kind_boxed_3234_; lean_object* v_res_3235_; 
v_bi_boxed_3233_ = lean_unbox(v_bi_3223_);
v_kind_boxed_3234_ = lean_unbox(v_kind_3226_);
v_res_3235_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16(v_00_u03b1_3221_, v_name_3222_, v_bi_boxed_3233_, v_type_3224_, v_k_3225_, v_kind_boxed_3234_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_, v___y_3231_);
lean_dec(v___y_3231_);
lean_dec_ref(v___y_3230_);
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3228_);
lean_dec(v___y_3227_);
return v_res_3235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19(lean_object* v_00_u03b1_3236_, lean_object* v_name_3237_, lean_object* v_type_3238_, lean_object* v_val_3239_, lean_object* v_k_3240_, uint8_t v_nondep_3241_, uint8_t v_kind_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_){
_start:
{
lean_object* v___x_3249_; 
v___x_3249_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg(v_name_3237_, v_type_3238_, v_val_3239_, v_k_3240_, v_nondep_3241_, v_kind_3242_, v___y_3243_, v___y_3244_, v___y_3245_, v___y_3246_, v___y_3247_);
return v___x_3249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___boxed(lean_object* v_00_u03b1_3250_, lean_object* v_name_3251_, lean_object* v_type_3252_, lean_object* v_val_3253_, lean_object* v_k_3254_, lean_object* v_nondep_3255_, lean_object* v_kind_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_){
_start:
{
uint8_t v_nondep_boxed_3263_; uint8_t v_kind_boxed_3264_; lean_object* v_res_3265_; 
v_nondep_boxed_3263_ = lean_unbox(v_nondep_3255_);
v_kind_boxed_3264_ = lean_unbox(v_kind_3256_);
v_res_3265_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19(v_00_u03b1_3250_, v_name_3251_, v_type_3252_, v_val_3253_, v_k_3254_, v_nondep_boxed_3263_, v_kind_boxed_3264_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_, v___y_3261_);
lean_dec(v___y_3261_);
lean_dec_ref(v___y_3260_);
lean_dec(v___y_3259_);
lean_dec_ref(v___y_3258_);
lean_dec(v___y_3257_);
return v_res_3265_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21(lean_object* v_00_u03b1_3266_, lean_object* v_ref_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_){
_start:
{
lean_object* v___x_3273_; 
v___x_3273_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg(v_ref_3267_);
return v___x_3273_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___boxed(lean_object* v_00_u03b1_3274_, lean_object* v_ref_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_, lean_object* v___y_3279_, lean_object* v___y_3280_){
_start:
{
lean_object* v_res_3281_; 
v_res_3281_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21(v_00_u03b1_3274_, v_ref_3275_, v___y_3276_, v___y_3277_, v___y_3278_, v___y_3279_);
lean_dec(v___y_3279_);
lean_dec_ref(v___y_3278_);
lean_dec(v___y_3277_);
lean_dec_ref(v___y_3276_);
return v_res_3281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16(lean_object* v_00_u03b1_3282_, lean_object* v_x_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_, lean_object* v___y_3288_){
_start:
{
lean_object* v___x_3290_; 
v___x_3290_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg(v_x_3283_, v___y_3284_, v___y_3285_, v___y_3286_, v___y_3287_, v___y_3288_);
return v___x_3290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___boxed(lean_object* v_00_u03b1_3291_, lean_object* v_x_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_){
_start:
{
lean_object* v_res_3299_; 
v_res_3299_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16(v_00_u03b1_3291_, v_x_3292_, v___y_3293_, v___y_3294_, v___y_3295_, v___y_3296_, v___y_3297_);
lean_dec(v___y_3297_);
lean_dec_ref(v___y_3296_);
lean_dec(v___y_3295_);
lean_dec_ref(v___y_3294_);
lean_dec(v___y_3293_);
return v_res_3299_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17(lean_object* v_00_u03b2_3300_, lean_object* v_m_3301_, lean_object* v_a_3302_, lean_object* v_b_3303_){
_start:
{
lean_object* v___x_3304_; 
v___x_3304_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17___redArg(v_m_3301_, v_a_3302_, v_b_3303_);
return v___x_3304_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11(lean_object* v_00_u03b2_3305_, lean_object* v_a_3306_, lean_object* v_x_3307_){
_start:
{
lean_object* v___x_3308_; 
v___x_3308_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg(v_a_3306_, v_x_3307_);
return v___x_3308_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___boxed(lean_object* v_00_u03b2_3309_, lean_object* v_a_3310_, lean_object* v_x_3311_){
_start:
{
lean_object* v_res_3312_; 
v_res_3312_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11(v_00_u03b2_3309_, v_a_3310_, v_x_3311_);
lean_dec(v_x_3311_);
lean_dec_ref(v_a_3310_);
return v_res_3312_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23(lean_object* v_00_u03b2_3313_, lean_object* v_a_3314_, lean_object* v_x_3315_){
_start:
{
uint8_t v___x_3316_; 
v___x_3316_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg(v_a_3314_, v_x_3315_);
return v___x_3316_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___boxed(lean_object* v_00_u03b2_3317_, lean_object* v_a_3318_, lean_object* v_x_3319_){
_start:
{
uint8_t v_res_3320_; lean_object* v_r_3321_; 
v_res_3320_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23(v_00_u03b2_3317_, v_a_3318_, v_x_3319_);
lean_dec(v_x_3319_);
lean_dec_ref(v_a_3318_);
v_r_3321_ = lean_box(v_res_3320_);
return v_r_3321_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24(lean_object* v_00_u03b2_3322_, lean_object* v_data_3323_){
_start:
{
lean_object* v___x_3324_; 
v___x_3324_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24___redArg(v_data_3323_);
return v___x_3324_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25(lean_object* v_00_u03b2_3325_, lean_object* v_a_3326_, lean_object* v_b_3327_, lean_object* v_x_3328_){
_start:
{
lean_object* v___x_3329_; 
v___x_3329_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25___redArg(v_a_3326_, v_b_3327_, v_x_3328_);
return v___x_3329_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25(lean_object* v_00_u03b2_3330_, lean_object* v_i_3331_, lean_object* v_source_3332_, lean_object* v_target_3333_){
_start:
{
lean_object* v___x_3334_; 
v___x_3334_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25___redArg(v_i_3331_, v_source_3332_, v_target_3333_);
return v___x_3334_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25_spec__26(lean_object* v_00_u03b2_3335_, lean_object* v_x_3336_, lean_object* v_x_3337_){
_start:
{
lean_object* v___x_3338_; 
v___x_3338_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25_spec__26___redArg(v_x_3336_, v_x_3337_);
return v___x_3338_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1(lean_object* v_x_3352_, lean_object* v_x_3353_){
_start:
{
if (!lean_is_scalar(v_x_3352_))
{
lean_object* v_val_3355_; lean_object* v___x_3357_; uint8_t v_isShared_3358_; uint8_t v_isSharedCheck_3366_; 
v_val_3355_ = lean_ctor_get(v_x_3352_, 0);
v_isSharedCheck_3366_ = !lean_is_exclusive(v_x_3352_);
if (v_isSharedCheck_3366_ == 0)
{
v___x_3357_ = v_x_3352_;
v_isShared_3358_ = v_isSharedCheck_3366_;
goto v_resetjp_3356_;
}
else
{
lean_inc(v_val_3355_);
lean_dec(v_x_3352_);
v___x_3357_ = lean_box(0);
v_isShared_3358_ = v_isSharedCheck_3366_;
goto v_resetjp_3356_;
}
v_resetjp_3356_:
{
lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3362_; 
v___x_3359_ = ((lean_object*)(l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__3));
v___x_3360_ = l_Nat_reprFast(v_val_3355_);
lean_dec(v_val_3355_);
if (v_isShared_3358_ == 0)
{
lean_ctor_set_tag(v___x_3357_, 3);
lean_ctor_set(v___x_3357_, 0, v___x_3360_);
v___x_3362_ = v___x_3357_;
goto v_reusejp_3361_;
}
else
{
lean_object* v_reuseFailAlloc_3365_; 
v_reuseFailAlloc_3365_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3365_, 0, v___x_3360_);
v___x_3362_ = v_reuseFailAlloc_3365_;
goto v_reusejp_3361_;
}
v_reusejp_3361_:
{
lean_object* v___x_3363_; lean_object* v___x_3364_; 
v___x_3363_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3363_, 0, v___x_3359_);
lean_ctor_set(v___x_3363_, 1, v___x_3362_);
v___x_3364_ = l_Repr_addAppParen(v___x_3363_, v_x_3353_);
return v___x_3364_;
}
}
}
else
{
lean_object* v___x_3354_; 
v___x_3354_ = ((lean_object*)(l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__1));
return v___x_3354_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___boxed(lean_object* v_x_3367_, lean_object* v_x_3368_){
_start:
{
lean_object* v_res_3369_; 
v_res_3369_ = l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1(v_x_3367_, v_x_3368_);
lean_dec(v_x_3368_);
return v_res_3369_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2_spec__4_spec__8(lean_object* v_x_3370_, lean_object* v_x_3371_, lean_object* v_x_3372_){
_start:
{
if (!lean_is_scalar(v_x_3372_))
{
lean_object* v_head_3373_; lean_object* v_tail_3374_; lean_object* v___x_3376_; uint8_t v_isShared_3377_; uint8_t v_isSharedCheck_3385_; 
v_head_3373_ = lean_ctor_get(v_x_3372_, 0);
v_tail_3374_ = lean_ctor_get(v_x_3372_, 1);
v_isSharedCheck_3385_ = !lean_is_exclusive(v_x_3372_);
if (v_isSharedCheck_3385_ == 0)
{
v___x_3376_ = v_x_3372_;
v_isShared_3377_ = v_isSharedCheck_3385_;
goto v_resetjp_3375_;
}
else
{
lean_inc(v_tail_3374_);
lean_inc(v_head_3373_);
lean_dec(v_x_3372_);
v___x_3376_ = lean_box(0);
v_isShared_3377_ = v_isSharedCheck_3385_;
goto v_resetjp_3375_;
}
v_resetjp_3375_:
{
lean_object* v___x_3379_; 
lean_inc(v_x_3370_);
if (v_isShared_3377_ == 0)
{
lean_ctor_set_tag(v___x_3376_, 5);
lean_ctor_set(v___x_3376_, 1, v_x_3370_);
lean_ctor_set(v___x_3376_, 0, v_x_3371_);
v___x_3379_ = v___x_3376_;
goto v_reusejp_3378_;
}
else
{
lean_object* v_reuseFailAlloc_3384_; 
v_reuseFailAlloc_3384_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3384_, 0, v_x_3371_);
lean_ctor_set(v_reuseFailAlloc_3384_, 1, v_x_3370_);
v___x_3379_ = v_reuseFailAlloc_3384_;
goto v_reusejp_3378_;
}
v_reusejp_3378_:
{
lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; 
v___x_3380_ = lean_unsigned_to_nat(0u);
v___x_3381_ = l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1(v_head_3373_, v___x_3380_);
v___x_3382_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3382_, 0, v___x_3379_);
lean_ctor_set(v___x_3382_, 1, v___x_3381_);
v_x_3371_ = v___x_3382_;
v_x_3372_ = v_tail_3374_;
goto _start;
}
}
}
else
{
lean_dec(v_x_3370_);
return v_x_3371_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2_spec__4(lean_object* v_x_3386_, lean_object* v_x_3387_, lean_object* v_x_3388_){
_start:
{
if (!lean_is_scalar(v_x_3388_))
{
lean_object* v_head_3389_; lean_object* v_tail_3390_; lean_object* v___x_3392_; uint8_t v_isShared_3393_; uint8_t v_isSharedCheck_3401_; 
v_head_3389_ = lean_ctor_get(v_x_3388_, 0);
v_tail_3390_ = lean_ctor_get(v_x_3388_, 1);
v_isSharedCheck_3401_ = !lean_is_exclusive(v_x_3388_);
if (v_isSharedCheck_3401_ == 0)
{
v___x_3392_ = v_x_3388_;
v_isShared_3393_ = v_isSharedCheck_3401_;
goto v_resetjp_3391_;
}
else
{
lean_inc(v_tail_3390_);
lean_inc(v_head_3389_);
lean_dec(v_x_3388_);
v___x_3392_ = lean_box(0);
v_isShared_3393_ = v_isSharedCheck_3401_;
goto v_resetjp_3391_;
}
v_resetjp_3391_:
{
lean_object* v___x_3395_; 
lean_inc(v_x_3386_);
if (v_isShared_3393_ == 0)
{
lean_ctor_set_tag(v___x_3392_, 5);
lean_ctor_set(v___x_3392_, 1, v_x_3386_);
lean_ctor_set(v___x_3392_, 0, v_x_3387_);
v___x_3395_ = v___x_3392_;
goto v_reusejp_3394_;
}
else
{
lean_object* v_reuseFailAlloc_3400_; 
v_reuseFailAlloc_3400_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3400_, 0, v_x_3387_);
lean_ctor_set(v_reuseFailAlloc_3400_, 1, v_x_3386_);
v___x_3395_ = v_reuseFailAlloc_3400_;
goto v_reusejp_3394_;
}
v_reusejp_3394_:
{
lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; 
v___x_3396_ = lean_unsigned_to_nat(0u);
v___x_3397_ = l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1(v_head_3389_, v___x_3396_);
v___x_3398_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3398_, 0, v___x_3395_);
lean_ctor_set(v___x_3398_, 1, v___x_3397_);
v___x_3399_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2_spec__4_spec__8(v_x_3386_, v___x_3398_, v_tail_3390_);
return v___x_3399_;
}
}
}
else
{
lean_dec(v_x_3386_);
return v_x_3387_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2___lam__0(lean_object* v___y_3402_){
_start:
{
lean_object* v___x_3403_; lean_object* v___x_3404_; 
v___x_3403_ = lean_unsigned_to_nat(0u);
v___x_3404_ = l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1(v___y_3402_, v___x_3403_);
return v___x_3404_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2(lean_object* v_x_3405_, lean_object* v_x_3406_){
_start:
{
if (!lean_is_scalar(v_x_3405_))
{
lean_object* v_tail_3408_; 
v_tail_3408_ = lean_ctor_get(v_x_3405_, 1);
if (!lean_is_scalar(v_tail_3408_))
{
lean_object* v_head_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; 
lean_inc_ref(v_tail_3408_);
v_head_3411_ = lean_ctor_get(v_x_3405_, 0);
lean_inc(v_head_3411_);
lean_dec_ref_known(v_x_3405_, 2);
v___x_3412_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2___lam__0(v_head_3411_);
v___x_3413_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2_spec__4(v_x_3406_, v___x_3412_, v_tail_3408_);
return v___x_3413_;
}
else
{
lean_object* v_head_3409_; lean_object* v___x_3410_; 
lean_dec(v_x_3406_);
v_head_3409_ = lean_ctor_get(v_x_3405_, 0);
lean_inc(v_head_3409_);
lean_dec_ref_known(v_x_3405_, 2);
v___x_3410_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2___lam__0(v_head_3409_);
return v___x_3410_;
}
}
else
{
lean_object* v___x_3407_; 
lean_dec(v_x_3406_);
v___x_3407_ = lean_box(0);
return v___x_3407_;
}
}
}
static lean_object* _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_3421_; lean_object* v___x_3422_; 
v___x_3421_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__0));
v___x_3422_ = lean_string_length(v___x_3421_);
return v___x_3422_;
}
}
static lean_object* _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_3423_; lean_object* v___x_3424_; 
v___x_3423_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__4, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__4_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__4);
v___x_3424_ = lean_nat_to_int(v___x_3423_);
return v___x_3424_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0(lean_object* v_xs_3430_){
_start:
{
lean_object* v___x_3431_; lean_object* v___x_3432_; uint8_t v___x_3433_; 
v___x_3431_ = lean_array_get_size(v_xs_3430_);
v___x_3432_ = lean_unsigned_to_nat(0u);
v___x_3433_ = lean_nat_dec_eq(v___x_3431_, v___x_3432_);
if (v___x_3433_ == 0)
{
lean_object* v___x_3434_; lean_object* v___x_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; 
v___x_3434_ = lean_array_to_list(v_xs_3430_);
v___x_3435_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3));
v___x_3436_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2(v___x_3434_, v___x_3435_);
v___x_3437_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5);
v___x_3438_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6));
v___x_3439_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3439_, 0, v___x_3438_);
lean_ctor_set(v___x_3439_, 1, v___x_3436_);
v___x_3440_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_3441_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3441_, 0, v___x_3439_);
lean_ctor_set(v___x_3441_, 1, v___x_3440_);
v___x_3442_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3442_, 0, v___x_3437_);
lean_ctor_set(v___x_3442_, 1, v___x_3441_);
v___x_3443_ = l_Std_Format_fill(v___x_3442_);
return v___x_3443_;
}
else
{
lean_object* v___x_3444_; 
lean_dec_ref(v_xs_3430_);
v___x_3444_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8));
return v___x_3444_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__1_spec__4(lean_object* v_x_3445_, lean_object* v_x_3446_, lean_object* v_x_3447_){
_start:
{
if (!lean_is_scalar(v_x_3447_))
{
lean_object* v_head_3448_; lean_object* v_tail_3449_; lean_object* v___x_3451_; uint8_t v_isShared_3452_; uint8_t v_isSharedCheck_3459_; 
v_head_3448_ = lean_ctor_get(v_x_3447_, 0);
v_tail_3449_ = lean_ctor_get(v_x_3447_, 1);
v_isSharedCheck_3459_ = !lean_is_exclusive(v_x_3447_);
if (v_isSharedCheck_3459_ == 0)
{
v___x_3451_ = v_x_3447_;
v_isShared_3452_ = v_isSharedCheck_3459_;
goto v_resetjp_3450_;
}
else
{
lean_inc(v_tail_3449_);
lean_inc(v_head_3448_);
lean_dec(v_x_3447_);
v___x_3451_ = lean_box(0);
v_isShared_3452_ = v_isSharedCheck_3459_;
goto v_resetjp_3450_;
}
v_resetjp_3450_:
{
lean_object* v___x_3454_; 
lean_inc(v_x_3445_);
if (v_isShared_3452_ == 0)
{
lean_ctor_set_tag(v___x_3451_, 5);
lean_ctor_set(v___x_3451_, 1, v_x_3445_);
lean_ctor_set(v___x_3451_, 0, v_x_3446_);
v___x_3454_ = v___x_3451_;
goto v_reusejp_3453_;
}
else
{
lean_object* v_reuseFailAlloc_3458_; 
v_reuseFailAlloc_3458_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3458_, 0, v_x_3446_);
lean_ctor_set(v_reuseFailAlloc_3458_, 1, v_x_3445_);
v___x_3454_ = v_reuseFailAlloc_3458_;
goto v_reusejp_3453_;
}
v_reusejp_3453_:
{
lean_object* v___x_3455_; lean_object* v___x_3456_; 
v___x_3455_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0(v_head_3448_);
v___x_3456_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3456_, 0, v___x_3454_);
lean_ctor_set(v___x_3456_, 1, v___x_3455_);
v_x_3446_ = v___x_3456_;
v_x_3447_ = v_tail_3449_;
goto _start;
}
}
}
else
{
lean_dec(v_x_3445_);
return v_x_3446_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__1(lean_object* v_x_3460_, lean_object* v_x_3461_){
_start:
{
if (!lean_is_scalar(v_x_3460_))
{
lean_object* v_tail_3463_; 
v_tail_3463_ = lean_ctor_get(v_x_3460_, 1);
if (!lean_is_scalar(v_tail_3463_))
{
lean_object* v_head_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; 
lean_inc_ref(v_tail_3463_);
v_head_3466_ = lean_ctor_get(v_x_3460_, 0);
lean_inc(v_head_3466_);
lean_dec_ref_known(v_x_3460_, 2);
v___x_3467_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0(v_head_3466_);
v___x_3468_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__1_spec__4(v_x_3461_, v___x_3467_, v_tail_3463_);
return v___x_3468_;
}
else
{
lean_object* v_head_3464_; lean_object* v___x_3465_; 
lean_dec(v_x_3461_);
v_head_3464_ = lean_ctor_get(v_x_3460_, 0);
lean_inc(v_head_3464_);
lean_dec_ref_known(v_x_3460_, 2);
v___x_3465_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0(v_head_3464_);
return v___x_3465_;
}
}
else
{
lean_object* v___x_3462_; 
lean_dec(v_x_3461_);
v___x_3462_ = lean_box(0);
return v___x_3462_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0(lean_object* v_xs_3469_){
_start:
{
lean_object* v___x_3470_; lean_object* v___x_3471_; uint8_t v___x_3472_; 
v___x_3470_ = lean_array_get_size(v_xs_3469_);
v___x_3471_ = lean_unsigned_to_nat(0u);
v___x_3472_ = lean_nat_dec_eq(v___x_3470_, v___x_3471_);
if (v___x_3472_ == 0)
{
lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; lean_object* v___x_3482_; 
v___x_3473_ = lean_array_to_list(v_xs_3469_);
v___x_3474_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3));
v___x_3475_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__1(v___x_3473_, v___x_3474_);
v___x_3476_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5);
v___x_3477_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6));
v___x_3478_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3478_, 0, v___x_3477_);
lean_ctor_set(v___x_3478_, 1, v___x_3475_);
v___x_3479_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_3480_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3480_, 0, v___x_3478_);
lean_ctor_set(v___x_3480_, 1, v___x_3479_);
v___x_3481_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3481_, 0, v___x_3476_);
lean_ctor_set(v___x_3481_, 1, v___x_3480_);
v___x_3482_ = l_Std_Format_fill(v___x_3481_);
return v___x_3482_;
}
else
{
lean_object* v___x_3483_; 
lean_dec_ref(v_xs_3469_);
v___x_3483_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8));
return v___x_3483_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9_spec__12_spec__15(lean_object* v_x_3484_, lean_object* v_x_3485_, lean_object* v_x_3486_){
_start:
{
if (!lean_is_scalar(v_x_3486_))
{
lean_object* v_head_3487_; lean_object* v_tail_3488_; lean_object* v___x_3490_; uint8_t v_isShared_3491_; uint8_t v_isSharedCheck_3499_; 
v_head_3487_ = lean_ctor_get(v_x_3486_, 0);
v_tail_3488_ = lean_ctor_get(v_x_3486_, 1);
v_isSharedCheck_3499_ = !lean_is_exclusive(v_x_3486_);
if (v_isSharedCheck_3499_ == 0)
{
v___x_3490_ = v_x_3486_;
v_isShared_3491_ = v_isSharedCheck_3499_;
goto v_resetjp_3489_;
}
else
{
lean_inc(v_tail_3488_);
lean_inc(v_head_3487_);
lean_dec(v_x_3486_);
v___x_3490_ = lean_box(0);
v_isShared_3491_ = v_isSharedCheck_3499_;
goto v_resetjp_3489_;
}
v_resetjp_3489_:
{
lean_object* v___x_3493_; 
lean_inc(v_x_3484_);
if (v_isShared_3491_ == 0)
{
lean_ctor_set_tag(v___x_3490_, 5);
lean_ctor_set(v___x_3490_, 1, v_x_3484_);
lean_ctor_set(v___x_3490_, 0, v_x_3485_);
v___x_3493_ = v___x_3490_;
goto v_reusejp_3492_;
}
else
{
lean_object* v_reuseFailAlloc_3498_; 
v_reuseFailAlloc_3498_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3498_, 0, v_x_3485_);
lean_ctor_set(v_reuseFailAlloc_3498_, 1, v_x_3484_);
v___x_3493_ = v_reuseFailAlloc_3498_;
goto v_reusejp_3492_;
}
v_reusejp_3492_:
{
lean_object* v___x_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; 
v___x_3494_ = l_Nat_reprFast(v_head_3487_);
lean_dec(v_head_3487_);
v___x_3495_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3495_, 0, v___x_3494_);
v___x_3496_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3496_, 0, v___x_3493_);
lean_ctor_set(v___x_3496_, 1, v___x_3495_);
v_x_3485_ = v___x_3496_;
v_x_3486_ = v_tail_3488_;
goto _start;
}
}
}
else
{
lean_dec(v_x_3484_);
return v_x_3485_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9_spec__12(lean_object* v_x_3500_, lean_object* v_x_3501_, lean_object* v_x_3502_){
_start:
{
if (!lean_is_scalar(v_x_3502_))
{
lean_object* v_head_3503_; lean_object* v_tail_3504_; lean_object* v___x_3506_; uint8_t v_isShared_3507_; uint8_t v_isSharedCheck_3515_; 
v_head_3503_ = lean_ctor_get(v_x_3502_, 0);
v_tail_3504_ = lean_ctor_get(v_x_3502_, 1);
v_isSharedCheck_3515_ = !lean_is_exclusive(v_x_3502_);
if (v_isSharedCheck_3515_ == 0)
{
v___x_3506_ = v_x_3502_;
v_isShared_3507_ = v_isSharedCheck_3515_;
goto v_resetjp_3505_;
}
else
{
lean_inc(v_tail_3504_);
lean_inc(v_head_3503_);
lean_dec(v_x_3502_);
v___x_3506_ = lean_box(0);
v_isShared_3507_ = v_isSharedCheck_3515_;
goto v_resetjp_3505_;
}
v_resetjp_3505_:
{
lean_object* v___x_3509_; 
lean_inc(v_x_3500_);
if (v_isShared_3507_ == 0)
{
lean_ctor_set_tag(v___x_3506_, 5);
lean_ctor_set(v___x_3506_, 1, v_x_3500_);
lean_ctor_set(v___x_3506_, 0, v_x_3501_);
v___x_3509_ = v___x_3506_;
goto v_reusejp_3508_;
}
else
{
lean_object* v_reuseFailAlloc_3514_; 
v_reuseFailAlloc_3514_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3514_, 0, v_x_3501_);
lean_ctor_set(v_reuseFailAlloc_3514_, 1, v_x_3500_);
v___x_3509_ = v_reuseFailAlloc_3514_;
goto v_reusejp_3508_;
}
v_reusejp_3508_:
{
lean_object* v___x_3510_; lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; 
v___x_3510_ = l_Nat_reprFast(v_head_3503_);
lean_dec(v_head_3503_);
v___x_3511_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3511_, 0, v___x_3510_);
v___x_3512_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3512_, 0, v___x_3509_);
lean_ctor_set(v___x_3512_, 1, v___x_3511_);
v___x_3513_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9_spec__12_spec__15(v_x_3500_, v___x_3512_, v_tail_3504_);
return v___x_3513_;
}
}
}
else
{
lean_dec(v_x_3500_);
return v_x_3501_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0(lean_object* v___y_3516_){
_start:
{
lean_object* v___x_3517_; lean_object* v___x_3518_; 
v___x_3517_ = l_Nat_reprFast(v___y_3516_);
v___x_3518_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3518_, 0, v___x_3517_);
return v___x_3518_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0___boxed(lean_object* v___y_3519_){
_start:
{
lean_object* v_res_3520_; 
v_res_3520_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0(v___y_3519_);
lean_dec(v___y_3519_);
return v_res_3520_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9(lean_object* v_x_3521_, lean_object* v_x_3522_){
_start:
{
if (!lean_is_scalar(v_x_3521_))
{
lean_object* v_tail_3524_; 
v_tail_3524_ = lean_ctor_get(v_x_3521_, 1);
if (!lean_is_scalar(v_tail_3524_))
{
lean_object* v_head_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; 
lean_inc_ref(v_tail_3524_);
v_head_3527_ = lean_ctor_get(v_x_3521_, 0);
lean_inc(v_head_3527_);
lean_dec_ref_known(v_x_3521_, 2);
v___x_3528_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0(v_head_3527_);
lean_dec(v_head_3527_);
v___x_3529_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9_spec__12(v_x_3522_, v___x_3528_, v_tail_3524_);
return v___x_3529_;
}
else
{
lean_object* v_head_3525_; lean_object* v___x_3526_; 
lean_dec(v_x_3522_);
v_head_3525_ = lean_ctor_get(v_x_3521_, 0);
lean_inc(v_head_3525_);
lean_dec_ref_known(v_x_3521_, 2);
v___x_3526_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0(v_head_3525_);
lean_dec(v_head_3525_);
return v___x_3526_;
}
}
else
{
lean_object* v___x_3523_; 
lean_dec(v_x_3522_);
v___x_3523_ = lean_box(0);
return v___x_3523_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7(lean_object* v_xs_3530_){
_start:
{
lean_object* v___x_3531_; lean_object* v___x_3532_; uint8_t v___x_3533_; 
v___x_3531_ = lean_array_get_size(v_xs_3530_);
v___x_3532_ = lean_unsigned_to_nat(0u);
v___x_3533_ = lean_nat_dec_eq(v___x_3531_, v___x_3532_);
if (v___x_3533_ == 0)
{
lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; 
v___x_3534_ = lean_array_to_list(v_xs_3530_);
v___x_3535_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3));
v___x_3536_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9(v___x_3534_, v___x_3535_);
v___x_3537_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5);
v___x_3538_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6));
v___x_3539_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3539_, 0, v___x_3538_);
lean_ctor_set(v___x_3539_, 1, v___x_3536_);
v___x_3540_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_3541_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3541_, 0, v___x_3539_);
lean_ctor_set(v___x_3541_, 1, v___x_3540_);
v___x_3542_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3542_, 0, v___x_3537_);
lean_ctor_set(v___x_3542_, 1, v___x_3541_);
v___x_3543_ = l_Std_Format_fill(v___x_3542_);
return v___x_3543_;
}
else
{
lean_object* v___x_3544_; 
lean_dec_ref(v_xs_3530_);
v___x_3544_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8));
return v___x_3544_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__8_spec__11(lean_object* v_x_3545_, lean_object* v_x_3546_, lean_object* v_x_3547_){
_start:
{
if (!lean_is_scalar(v_x_3547_))
{
lean_object* v_head_3548_; lean_object* v_tail_3549_; lean_object* v___x_3551_; uint8_t v_isShared_3552_; uint8_t v_isSharedCheck_3559_; 
v_head_3548_ = lean_ctor_get(v_x_3547_, 0);
v_tail_3549_ = lean_ctor_get(v_x_3547_, 1);
v_isSharedCheck_3559_ = !lean_is_exclusive(v_x_3547_);
if (v_isSharedCheck_3559_ == 0)
{
v___x_3551_ = v_x_3547_;
v_isShared_3552_ = v_isSharedCheck_3559_;
goto v_resetjp_3550_;
}
else
{
lean_inc(v_tail_3549_);
lean_inc(v_head_3548_);
lean_dec(v_x_3547_);
v___x_3551_ = lean_box(0);
v_isShared_3552_ = v_isSharedCheck_3559_;
goto v_resetjp_3550_;
}
v_resetjp_3550_:
{
lean_object* v___x_3554_; 
lean_inc(v_x_3545_);
if (v_isShared_3552_ == 0)
{
lean_ctor_set_tag(v___x_3551_, 5);
lean_ctor_set(v___x_3551_, 1, v_x_3545_);
lean_ctor_set(v___x_3551_, 0, v_x_3546_);
v___x_3554_ = v___x_3551_;
goto v_reusejp_3553_;
}
else
{
lean_object* v_reuseFailAlloc_3558_; 
v_reuseFailAlloc_3558_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3558_, 0, v_x_3546_);
lean_ctor_set(v_reuseFailAlloc_3558_, 1, v_x_3545_);
v___x_3554_ = v_reuseFailAlloc_3558_;
goto v_reusejp_3553_;
}
v_reusejp_3553_:
{
lean_object* v___x_3555_; lean_object* v___x_3556_; 
v___x_3555_ = l_Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7(v_head_3548_);
v___x_3556_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3556_, 0, v___x_3554_);
lean_ctor_set(v___x_3556_, 1, v___x_3555_);
v_x_3546_ = v___x_3556_;
v_x_3547_ = v_tail_3549_;
goto _start;
}
}
}
else
{
lean_dec(v_x_3545_);
return v_x_3546_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__8(lean_object* v_x_3560_, lean_object* v_x_3561_){
_start:
{
if (!lean_is_scalar(v_x_3560_))
{
lean_object* v_tail_3563_; 
v_tail_3563_ = lean_ctor_get(v_x_3560_, 1);
if (!lean_is_scalar(v_tail_3563_))
{
lean_object* v_head_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; 
lean_inc_ref(v_tail_3563_);
v_head_3566_ = lean_ctor_get(v_x_3560_, 0);
lean_inc(v_head_3566_);
lean_dec_ref_known(v_x_3560_, 2);
v___x_3567_ = l_Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7(v_head_3566_);
v___x_3568_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__8_spec__11(v_x_3561_, v___x_3567_, v_tail_3563_);
return v___x_3568_;
}
else
{
lean_object* v_head_3564_; lean_object* v___x_3565_; 
lean_dec(v_x_3561_);
v_head_3564_ = lean_ctor_get(v_x_3560_, 0);
lean_inc(v_head_3564_);
lean_dec_ref_known(v_x_3560_, 2);
v___x_3565_ = l_Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7(v_head_3564_);
return v___x_3565_;
}
}
else
{
lean_object* v___x_3562_; 
lean_dec(v_x_3561_);
v___x_3562_ = lean_box(0);
return v___x_3562_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3(lean_object* v_xs_3569_){
_start:
{
lean_object* v___x_3570_; lean_object* v___x_3571_; uint8_t v___x_3572_; 
v___x_3570_ = lean_array_get_size(v_xs_3569_);
v___x_3571_ = lean_unsigned_to_nat(0u);
v___x_3572_ = lean_nat_dec_eq(v___x_3570_, v___x_3571_);
if (v___x_3572_ == 0)
{
lean_object* v___x_3573_; lean_object* v___x_3574_; lean_object* v___x_3575_; lean_object* v___x_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; 
v___x_3573_ = lean_array_to_list(v_xs_3569_);
v___x_3574_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3));
v___x_3575_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__8(v___x_3573_, v___x_3574_);
v___x_3576_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5);
v___x_3577_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6));
v___x_3578_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3578_, 0, v___x_3577_);
lean_ctor_set(v___x_3578_, 1, v___x_3575_);
v___x_3579_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_3580_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3580_, 0, v___x_3578_);
lean_ctor_set(v___x_3580_, 1, v___x_3579_);
v___x_3581_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3581_, 0, v___x_3576_);
lean_ctor_set(v___x_3581_, 1, v___x_3580_);
v___x_3582_ = l_Std_Format_fill(v___x_3581_);
return v___x_3582_;
}
else
{
lean_object* v___x_3583_; 
lean_dec_ref(v_xs_3569_);
v___x_3583_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8));
return v___x_3583_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__4_spec__10(lean_object* v_x_3584_, lean_object* v_x_3585_, lean_object* v_x_3586_){
_start:
{
if (!lean_is_scalar(v_x_3586_))
{
lean_object* v_head_3587_; lean_object* v_tail_3588_; lean_object* v___x_3590_; uint8_t v_isShared_3591_; uint8_t v_isSharedCheck_3598_; 
v_head_3587_ = lean_ctor_get(v_x_3586_, 0);
v_tail_3588_ = lean_ctor_get(v_x_3586_, 1);
v_isSharedCheck_3598_ = !lean_is_exclusive(v_x_3586_);
if (v_isSharedCheck_3598_ == 0)
{
v___x_3590_ = v_x_3586_;
v_isShared_3591_ = v_isSharedCheck_3598_;
goto v_resetjp_3589_;
}
else
{
lean_inc(v_tail_3588_);
lean_inc(v_head_3587_);
lean_dec(v_x_3586_);
v___x_3590_ = lean_box(0);
v_isShared_3591_ = v_isSharedCheck_3598_;
goto v_resetjp_3589_;
}
v_resetjp_3589_:
{
lean_object* v___x_3593_; 
lean_inc(v_x_3584_);
if (v_isShared_3591_ == 0)
{
lean_ctor_set_tag(v___x_3590_, 5);
lean_ctor_set(v___x_3590_, 1, v_x_3584_);
lean_ctor_set(v___x_3590_, 0, v_x_3585_);
v___x_3593_ = v___x_3590_;
goto v_reusejp_3592_;
}
else
{
lean_object* v_reuseFailAlloc_3597_; 
v_reuseFailAlloc_3597_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3597_, 0, v_x_3585_);
lean_ctor_set(v_reuseFailAlloc_3597_, 1, v_x_3584_);
v___x_3593_ = v_reuseFailAlloc_3597_;
goto v_reusejp_3592_;
}
v_reusejp_3592_:
{
lean_object* v___x_3594_; lean_object* v___x_3595_; 
v___x_3594_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3(v_head_3587_);
v___x_3595_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3595_, 0, v___x_3593_);
lean_ctor_set(v___x_3595_, 1, v___x_3594_);
v_x_3585_ = v___x_3595_;
v_x_3586_ = v_tail_3588_;
goto _start;
}
}
}
else
{
lean_dec(v_x_3584_);
return v_x_3585_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__4(lean_object* v_x_3599_, lean_object* v_x_3600_){
_start:
{
if (!lean_is_scalar(v_x_3599_))
{
lean_object* v_tail_3602_; 
v_tail_3602_ = lean_ctor_get(v_x_3599_, 1);
if (!lean_is_scalar(v_tail_3602_))
{
lean_object* v_head_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; 
lean_inc_ref(v_tail_3602_);
v_head_3605_ = lean_ctor_get(v_x_3599_, 0);
lean_inc(v_head_3605_);
lean_dec_ref_known(v_x_3599_, 2);
v___x_3606_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3(v_head_3605_);
v___x_3607_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__4_spec__10(v_x_3600_, v___x_3606_, v_tail_3602_);
return v___x_3607_;
}
else
{
lean_object* v_head_3603_; lean_object* v___x_3604_; 
lean_dec(v_x_3600_);
v_head_3603_ = lean_ctor_get(v_x_3599_, 0);
lean_inc(v_head_3603_);
lean_dec_ref_known(v_x_3599_, 2);
v___x_3604_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3(v_head_3603_);
return v___x_3604_;
}
}
else
{
lean_object* v___x_3601_; 
lean_dec(v_x_3600_);
v___x_3601_ = lean_box(0);
return v___x_3601_;
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1(lean_object* v_xs_3608_){
_start:
{
lean_object* v___x_3609_; lean_object* v___x_3610_; uint8_t v___x_3611_; 
v___x_3609_ = lean_array_get_size(v_xs_3608_);
v___x_3610_ = lean_unsigned_to_nat(0u);
v___x_3611_ = lean_nat_dec_eq(v___x_3609_, v___x_3610_);
if (v___x_3611_ == 0)
{
lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; 
v___x_3612_ = lean_array_to_list(v_xs_3608_);
v___x_3613_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3));
v___x_3614_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__4(v___x_3612_, v___x_3613_);
v___x_3615_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5);
v___x_3616_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6));
v___x_3617_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3617_, 0, v___x_3616_);
lean_ctor_set(v___x_3617_, 1, v___x_3614_);
v___x_3618_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_3619_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3619_, 0, v___x_3617_);
lean_ctor_set(v___x_3619_, 1, v___x_3618_);
v___x_3620_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3620_, 0, v___x_3615_);
lean_ctor_set(v___x_3620_, 1, v___x_3619_);
v___x_3621_ = l_Std_Format_fill(v___x_3620_);
return v___x_3621_;
}
else
{
lean_object* v___x_3622_; 
lean_dec_ref(v_xs_3608_);
v___x_3622_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8));
return v___x_3622_;
}
}
}
static lean_object* _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_3636_; lean_object* v___x_3637_; 
v___x_3636_ = lean_unsigned_to_nat(12u);
v___x_3637_ = lean_nat_to_int(v___x_3636_);
return v___x_3637_;
}
}
static lean_object* _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_3641_; lean_object* v___x_3642_; 
v___x_3641_ = lean_unsigned_to_nat(9u);
v___x_3642_ = lean_nat_to_int(v___x_3641_);
return v___x_3642_;
}
}
static lean_object* _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__13(void){
_start:
{
lean_object* v___x_3646_; lean_object* v___x_3647_; 
v___x_3646_ = lean_unsigned_to_nat(11u);
v___x_3647_ = lean_nat_to_int(v___x_3646_);
return v___x_3647_;
}
}
static lean_object* _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_3649_; lean_object* v___x_3650_; 
v___x_3649_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__0));
v___x_3650_ = lean_string_length(v___x_3649_);
return v___x_3650_;
}
}
static lean_object* _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__16(void){
_start:
{
lean_object* v___x_3651_; lean_object* v___x_3652_; 
v___x_3651_ = lean_obj_once(&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__15, &l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__15_once, _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__15);
v___x_3652_ = lean_nat_to_int(v___x_3651_);
return v___x_3652_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg(lean_object* v_x_3657_){
_start:
{
lean_object* v_numFixed_3658_; lean_object* v_perms_3659_; lean_object* v_revDeps_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; uint8_t v___x_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v___x_3677_; lean_object* v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; 
v_numFixed_3658_ = lean_ctor_get(v_x_3657_, 0);
lean_inc(v_numFixed_3658_);
v_perms_3659_ = lean_ctor_get(v_x_3657_, 1);
lean_inc_ref(v_perms_3659_);
v_revDeps_3660_ = lean_ctor_get(v_x_3657_, 2);
lean_inc_ref(v_revDeps_3660_);
lean_dec_ref(v_x_3657_);
v___x_3661_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__5));
v___x_3662_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__6));
v___x_3663_ = lean_obj_once(&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__7, &l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__7_once, _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__7);
v___x_3664_ = l_Nat_reprFast(v_numFixed_3658_);
lean_dec(v_numFixed_3658_);
v___x_3665_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3665_, 0, v___x_3664_);
v___x_3666_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3666_, 0, v___x_3663_);
lean_ctor_set(v___x_3666_, 1, v___x_3665_);
v___x_3667_ = 0;
v___x_3668_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3668_, 0, v___x_3666_);
lean_ctor_set_uint8(v___x_3668_, sizeof(void*)*1, v___x_3667_);
v___x_3669_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3669_, 0, v___x_3662_);
lean_ctor_set(v___x_3669_, 1, v___x_3668_);
v___x_3670_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__2));
v___x_3671_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3671_, 0, v___x_3669_);
lean_ctor_set(v___x_3671_, 1, v___x_3670_);
v___x_3672_ = lean_box(1);
v___x_3673_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3673_, 0, v___x_3671_);
lean_ctor_set(v___x_3673_, 1, v___x_3672_);
v___x_3674_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__9));
v___x_3675_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3675_, 0, v___x_3673_);
lean_ctor_set(v___x_3675_, 1, v___x_3674_);
v___x_3676_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3676_, 0, v___x_3675_);
lean_ctor_set(v___x_3676_, 1, v___x_3661_);
v___x_3677_ = lean_obj_once(&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__10, &l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__10_once, _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__10);
v___x_3678_ = l_Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0(v_perms_3659_);
v___x_3679_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3679_, 0, v___x_3677_);
lean_ctor_set(v___x_3679_, 1, v___x_3678_);
v___x_3680_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3680_, 0, v___x_3679_);
lean_ctor_set_uint8(v___x_3680_, sizeof(void*)*1, v___x_3667_);
v___x_3681_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3681_, 0, v___x_3676_);
lean_ctor_set(v___x_3681_, 1, v___x_3680_);
v___x_3682_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3682_, 0, v___x_3681_);
lean_ctor_set(v___x_3682_, 1, v___x_3670_);
v___x_3683_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3683_, 0, v___x_3682_);
lean_ctor_set(v___x_3683_, 1, v___x_3672_);
v___x_3684_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__12));
v___x_3685_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3685_, 0, v___x_3683_);
lean_ctor_set(v___x_3685_, 1, v___x_3684_);
v___x_3686_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3686_, 0, v___x_3685_);
lean_ctor_set(v___x_3686_, 1, v___x_3661_);
v___x_3687_ = lean_obj_once(&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__13, &l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__13_once, _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__13);
v___x_3688_ = l_Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1(v_revDeps_3660_);
v___x_3689_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3689_, 0, v___x_3687_);
lean_ctor_set(v___x_3689_, 1, v___x_3688_);
v___x_3690_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3690_, 0, v___x_3689_);
lean_ctor_set_uint8(v___x_3690_, sizeof(void*)*1, v___x_3667_);
v___x_3691_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3691_, 0, v___x_3686_);
lean_ctor_set(v___x_3691_, 1, v___x_3690_);
v___x_3692_ = lean_obj_once(&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__16, &l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__16_once, _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__16);
v___x_3693_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__17));
v___x_3694_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3694_, 0, v___x_3693_);
lean_ctor_set(v___x_3694_, 1, v___x_3691_);
v___x_3695_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__18));
v___x_3696_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3696_, 0, v___x_3694_);
lean_ctor_set(v___x_3696_, 1, v___x_3695_);
v___x_3697_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3697_, 0, v___x_3692_);
lean_ctor_set(v___x_3697_, 1, v___x_3696_);
v___x_3698_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3698_, 0, v___x_3697_);
lean_ctor_set_uint8(v___x_3698_, sizeof(void*)*1, v___x_3667_);
return v___x_3698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instReprFixedParamPerms_repr(lean_object* v_x_3699_, lean_object* v_prec_3700_){
_start:
{
lean_object* v___x_3701_; 
v___x_3701_ = l_Lean_Elab_instReprFixedParamPerms_repr___redArg(v_x_3699_);
return v___x_3701_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___boxed(lean_object* v_x_3702_, lean_object* v_prec_3703_){
_start:
{
lean_object* v_res_3704_; 
v_res_3704_ = l_Lean_Elab_instReprFixedParamPerms_repr(v_x_3702_, v_prec_3703_);
lean_dec(v_prec_3703_);
return v_res_3704_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__0(lean_object* v_msg_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_, lean_object* v___y_3710_, lean_object* v___y_3711_){
_start:
{
lean_object* v___f_3713_; lean_object* v___x_4777__overap_3714_; lean_object* v___x_3715_; 
v___f_3713_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_4777__overap_3714_ = lean_panic_fn_borrowed(v___f_3713_, v_msg_3707_);
lean_inc(v___y_3711_);
lean_inc_ref(v___y_3710_);
lean_inc(v___y_3709_);
lean_inc_ref(v___y_3708_);
v___x_3715_ = lean_apply_5(v___x_4777__overap_3714_, v___y_3708_, v___y_3709_, v___y_3710_, v___y_3711_, lean_box(0));
return v___x_3715_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__0___boxed(lean_object* v_msg_3716_, lean_object* v___y_3717_, lean_object* v___y_3718_, lean_object* v___y_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_){
_start:
{
lean_object* v_res_3722_; 
v_res_3722_ = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__0(v_msg_3716_, v___y_3717_, v___y_3718_, v___y_3719_, v___y_3720_);
lean_dec(v___y_3720_);
lean_dec_ref(v___y_3719_);
lean_dec(v___y_3718_);
lean_dec_ref(v___y_3717_);
return v_res_3722_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__1(lean_object* v_msg_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_, lean_object* v___y_3726_, lean_object* v___y_3727_){
_start:
{
lean_object* v___f_3729_; lean_object* v___x_4787__overap_3730_; lean_object* v___x_3731_; 
v___f_3729_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_4787__overap_3730_ = lean_panic_fn_borrowed(v___f_3729_, v_msg_3723_);
lean_inc(v___y_3727_);
lean_inc_ref(v___y_3726_);
lean_inc(v___y_3725_);
lean_inc_ref(v___y_3724_);
v___x_3731_ = lean_apply_5(v___x_4787__overap_3730_, v___y_3724_, v___y_3725_, v___y_3726_, v___y_3727_, lean_box(0));
return v___x_3731_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__1___boxed(lean_object* v_msg_3732_, lean_object* v___y_3733_, lean_object* v___y_3734_, lean_object* v___y_3735_, lean_object* v___y_3736_, lean_object* v___y_3737_){
_start:
{
lean_object* v_res_3738_; 
v_res_3738_ = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__1(v_msg_3732_, v___y_3733_, v___y_3734_, v___y_3735_, v___y_3736_);
lean_dec(v___y_3736_);
lean_dec_ref(v___y_3735_);
lean_dec(v___y_3734_);
lean_dec_ref(v___y_3733_);
return v_res_3738_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__2(lean_object* v_msg_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_, lean_object* v___y_3742_, lean_object* v___y_3743_){
_start:
{
lean_object* v___f_3745_; lean_object* v___x_4797__overap_3746_; lean_object* v___x_3747_; 
v___f_3745_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_4797__overap_3746_ = lean_panic_fn_borrowed(v___f_3745_, v_msg_3739_);
lean_inc(v___y_3743_);
lean_inc_ref(v___y_3742_);
lean_inc(v___y_3741_);
lean_inc_ref(v___y_3740_);
v___x_3747_ = lean_apply_5(v___x_4797__overap_3746_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, lean_box(0));
return v___x_3747_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__2___boxed(lean_object* v_msg_3748_, lean_object* v___y_3749_, lean_object* v___y_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_){
_start:
{
lean_object* v_res_3754_; 
v_res_3754_ = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__2(v_msg_3748_, v___y_3749_, v___y_3750_, v___y_3751_, v___y_3752_);
lean_dec(v___y_3752_);
lean_dec_ref(v___y_3751_);
lean_dec(v___y_3750_);
lean_dec_ref(v___y_3749_);
return v_res_3754_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__2(void){
_start:
{
lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; 
v___x_3757_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__1));
v___x_3758_ = lean_unsigned_to_nat(12u);
v___x_3759_ = lean_unsigned_to_nat(294u);
v___x_3760_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__0));
v___x_3761_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_3762_ = l_mkPanicMessageWithDecl(v___x_3761_, v___x_3760_, v___x_3759_, v___x_3758_, v___x_3757_);
return v___x_3762_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__4(void){
_start:
{
lean_object* v___x_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; 
v___x_3764_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__3));
v___x_3765_ = lean_unsigned_to_nat(12u);
v___x_3766_ = lean_unsigned_to_nat(297u);
v___x_3767_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__0));
v___x_3768_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_3769_ = l_mkPanicMessageWithDecl(v___x_3768_, v___x_3767_, v___x_3766_, v___x_3765_, v___x_3764_);
return v___x_3769_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3(lean_object* v___x_3770_, lean_object* v_as_3771_, size_t v_sz_3772_, size_t v_i_3773_, lean_object* v_b_3774_, lean_object* v___y_3775_, lean_object* v___y_3776_, lean_object* v___y_3777_, lean_object* v___y_3778_){
_start:
{
lean_object* v_a_3781_; uint8_t v___x_3785_; 
v___x_3785_ = lean_usize_dec_lt(v_i_3773_, v_sz_3772_);
if (v___x_3785_ == 0)
{
lean_object* v___x_3786_; 
v___x_3786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3786_, 0, v_b_3774_);
return v___x_3786_;
}
else
{
lean_object* v_a_3787_; 
v_a_3787_ = lean_array_uget_borrowed(v_as_3771_, v_i_3773_);
if (lean_obj_tag(v_a_3787_) == 1)
{
lean_object* v_val_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; 
v_val_3788_ = lean_ctor_get(v_a_3787_, 0);
v___x_3789_ = lean_box(0);
v___x_3790_ = lean_unsigned_to_nat(0u);
v___x_3791_ = lean_array_get_borrowed(v___x_3789_, v_val_3788_, v___x_3790_);
if (lean_obj_tag(v___x_3791_) == 1)
{
lean_object* v_val_3792_; lean_object* v___x_3793_; 
v_val_3792_ = lean_ctor_get(v___x_3791_, 0);
v___x_3793_ = lean_array_get_borrowed(v___x_3789_, v___x_3770_, v_val_3792_);
if (!lean_is_scalar(v___x_3793_))
{
lean_object* v___x_3814_; 
lean_inc_ref(v___x_3793_);
v___x_3814_ = lean_array_push(v_b_3774_, v___x_3793_);
v_a_3781_ = v___x_3814_;
goto v___jp_3780_;
}
else
{
lean_object* v___x_3794_; lean_object* v___x_3795_; 
lean_dec_ref(v_b_3774_);
v___x_3794_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__2);
v___x_3795_ = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__2(v___x_3794_, v___y_3775_, v___y_3776_, v___y_3777_, v___y_3778_);
if (lean_ptr_tag(v___x_3795_) == 0)
{
lean_object* v_a_3796_; lean_object* v___x_3798_; uint8_t v_isShared_3799_; uint8_t v_isSharedCheck_3805_; 
v_a_3796_ = lean_ctor_get(v___x_3795_, 0);
v_isSharedCheck_3805_ = !lean_is_exclusive(v___x_3795_);
if (v_isSharedCheck_3805_ == 0)
{
v___x_3798_ = v___x_3795_;
v_isShared_3799_ = v_isSharedCheck_3805_;
goto v_resetjp_3797_;
}
else
{
lean_inc(v_a_3796_);
lean_dec(v___x_3795_);
v___x_3798_ = lean_box(0);
v_isShared_3799_ = v_isSharedCheck_3805_;
goto v_resetjp_3797_;
}
v_resetjp_3797_:
{
if (lean_obj_tag(v_a_3796_) == 0)
{
lean_object* v_a_3800_; lean_object* v___x_3802_; 
v_a_3800_ = lean_ctor_get(v_a_3796_, 0);
lean_inc(v_a_3800_);
lean_dec_ref_known(v_a_3796_, 1);
if (v_isShared_3799_ == 0)
{
lean_ctor_set(v___x_3798_, 0, v_a_3800_);
v___x_3802_ = v___x_3798_;
goto v_reusejp_3801_;
}
else
{
lean_object* v_reuseFailAlloc_3803_; 
v_reuseFailAlloc_3803_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3803_, 0, v_a_3800_);
v___x_3802_ = v_reuseFailAlloc_3803_;
goto v_reusejp_3801_;
}
v_reusejp_3801_:
{
return v___x_3802_;
}
}
else
{
lean_object* v_a_3804_; 
lean_del_object(v___x_3798_);
v_a_3804_ = lean_ctor_get(v_a_3796_, 0);
lean_inc(v_a_3804_);
lean_dec_ref_known(v_a_3796_, 1);
v_a_3781_ = v_a_3804_;
goto v___jp_3780_;
}
}
}
else
{
lean_object* v_a_3806_; lean_object* v___x_3808_; uint8_t v_isShared_3809_; uint8_t v_isSharedCheck_3813_; 
v_a_3806_ = lean_ctor_get(v___x_3795_, 0);
v_isSharedCheck_3813_ = !lean_is_exclusive(v___x_3795_);
if (v_isSharedCheck_3813_ == 0)
{
v___x_3808_ = v___x_3795_;
v_isShared_3809_ = v_isSharedCheck_3813_;
goto v_resetjp_3807_;
}
else
{
lean_inc(v_a_3806_);
lean_dec(v___x_3795_);
v___x_3808_ = lean_box(0);
v_isShared_3809_ = v_isSharedCheck_3813_;
goto v_resetjp_3807_;
}
v_resetjp_3807_:
{
lean_object* v___x_3811_; 
if (v_isShared_3809_ == 0)
{
v___x_3811_ = v___x_3808_;
goto v_reusejp_3810_;
}
else
{
lean_object* v_reuseFailAlloc_3812_; 
v_reuseFailAlloc_3812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3812_, 0, v_a_3806_);
v___x_3811_ = v_reuseFailAlloc_3812_;
goto v_reusejp_3810_;
}
v_reusejp_3810_:
{
return v___x_3811_;
}
}
}
}
}
else
{
lean_object* v___x_3815_; lean_object* v___x_3816_; 
v___x_3815_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__4);
v___x_3816_ = l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6(v___x_3815_, v___y_3775_, v___y_3776_, v___y_3777_, v___y_3778_);
if (lean_ptr_tag(v___x_3816_) == 0)
{
lean_dec_ref_known(v___x_3816_, 1);
v_a_3781_ = v_b_3774_;
goto v___jp_3780_;
}
else
{
lean_object* v_a_3817_; lean_object* v___x_3819_; uint8_t v_isShared_3820_; uint8_t v_isSharedCheck_3824_; 
lean_dec_ref(v_b_3774_);
v_a_3817_ = lean_ctor_get(v___x_3816_, 0);
v_isSharedCheck_3824_ = !lean_is_exclusive(v___x_3816_);
if (v_isSharedCheck_3824_ == 0)
{
v___x_3819_ = v___x_3816_;
v_isShared_3820_ = v_isSharedCheck_3824_;
goto v_resetjp_3818_;
}
else
{
lean_inc(v_a_3817_);
lean_dec(v___x_3816_);
v___x_3819_ = lean_box(0);
v_isShared_3820_ = v_isSharedCheck_3824_;
goto v_resetjp_3818_;
}
v_resetjp_3818_:
{
lean_object* v___x_3822_; 
if (v_isShared_3820_ == 0)
{
v___x_3822_ = v___x_3819_;
goto v_reusejp_3821_;
}
else
{
lean_object* v_reuseFailAlloc_3823_; 
v_reuseFailAlloc_3823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3823_, 0, v_a_3817_);
v___x_3822_ = v_reuseFailAlloc_3823_;
goto v_reusejp_3821_;
}
v_reusejp_3821_:
{
return v___x_3822_;
}
}
}
}
}
else
{
lean_object* v___x_3825_; lean_object* v___x_3826_; 
v___x_3825_ = lean_box(0);
v___x_3826_ = lean_array_push(v_b_3774_, v___x_3825_);
v_a_3781_ = v___x_3826_;
goto v___jp_3780_;
}
}
v___jp_3780_:
{
size_t v___x_3782_; size_t v___x_3783_; 
v___x_3782_ = ((size_t)1ULL);
v___x_3783_ = lean_usize_add(v_i_3773_, v___x_3782_);
v_i_3773_ = v___x_3783_;
v_b_3774_ = v_a_3781_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___boxed(lean_object* v___x_3827_, lean_object* v_as_3828_, lean_object* v_sz_3829_, lean_object* v_i_3830_, lean_object* v_b_3831_, lean_object* v___y_3832_, lean_object* v___y_3833_, lean_object* v___y_3834_, lean_object* v___y_3835_, lean_object* v___y_3836_){
_start:
{
size_t v_sz_boxed_3837_; size_t v_i_boxed_3838_; lean_object* v_res_3839_; 
v_sz_boxed_3837_ = lean_unbox_usize(v_sz_3829_);
lean_dec(v_sz_3829_);
v_i_boxed_3838_ = lean_unbox_usize(v_i_3830_);
lean_dec(v_i_3830_);
v_res_3839_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3(v___x_3827_, v_as_3828_, v_sz_boxed_3837_, v_i_boxed_3838_, v_b_3831_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_);
lean_dec(v___y_3835_);
lean_dec_ref(v___y_3834_);
lean_dec(v___y_3833_);
lean_dec_ref(v___y_3832_);
lean_dec_ref(v_as_3828_);
lean_dec_ref(v___x_3827_);
return v_res_3839_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg(lean_object* v_upperBound_3842_, lean_object* v___x_3843_, lean_object* v___x_3844_, lean_object* v_a_3845_, lean_object* v_b_3846_, lean_object* v___y_3847_, lean_object* v___y_3848_, lean_object* v___y_3849_, lean_object* v___y_3850_){
_start:
{
uint8_t v___x_3852_; 
v___x_3852_ = lean_nat_dec_lt(v_a_3845_, v_upperBound_3842_);
if (v___x_3852_ == 0)
{
lean_object* v___x_3853_; 
lean_dec(v_a_3845_);
v___x_3853_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3853_, 0, v_b_3846_);
return v___x_3853_;
}
else
{
lean_object* v___x_3854_; lean_object* v___x_3855_; size_t v_sz_3856_; size_t v___x_3857_; lean_object* v___x_3858_; 
v___x_3854_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___closed__0));
v___x_3855_ = lean_array_fget_borrowed(v___x_3843_, v_a_3845_);
v_sz_3856_ = lean_array_size(v___x_3855_);
v___x_3857_ = ((size_t)0ULL);
v___x_3858_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3(v___x_3844_, v___x_3855_, v_sz_3856_, v___x_3857_, v___x_3854_, v___y_3847_, v___y_3848_, v___y_3849_, v___y_3850_);
if (lean_ptr_tag(v___x_3858_) == 0)
{
lean_object* v_a_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3862_; 
v_a_3859_ = lean_ctor_get(v___x_3858_, 0);
lean_inc(v_a_3859_);
lean_dec_ref_known(v___x_3858_, 1);
v___x_3860_ = lean_array_push(v_b_3846_, v_a_3859_);
v___x_3861_ = lean_unsigned_to_nat(1u);
v___x_3862_ = lean_nat_add(v_a_3845_, v___x_3861_);
lean_dec(v_a_3845_);
v_a_3845_ = v___x_3862_;
v_b_3846_ = v___x_3860_;
goto _start;
}
else
{
lean_object* v_a_3864_; lean_object* v___x_3866_; uint8_t v_isShared_3867_; uint8_t v_isSharedCheck_3871_; 
lean_dec_ref(v_b_3846_);
lean_dec(v_a_3845_);
v_a_3864_ = lean_ctor_get(v___x_3858_, 0);
v_isSharedCheck_3871_ = !lean_is_exclusive(v___x_3858_);
if (v_isSharedCheck_3871_ == 0)
{
v___x_3866_ = v___x_3858_;
v_isShared_3867_ = v_isSharedCheck_3871_;
goto v_resetjp_3865_;
}
else
{
lean_inc(v_a_3864_);
lean_dec(v___x_3858_);
v___x_3866_ = lean_box(0);
v_isShared_3867_ = v_isSharedCheck_3871_;
goto v_resetjp_3865_;
}
v_resetjp_3865_:
{
lean_object* v___x_3869_; 
if (v_isShared_3867_ == 0)
{
v___x_3869_ = v___x_3866_;
goto v_reusejp_3868_;
}
else
{
lean_object* v_reuseFailAlloc_3870_; 
v_reuseFailAlloc_3870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3870_, 0, v_a_3864_);
v___x_3869_ = v_reuseFailAlloc_3870_;
goto v_reusejp_3868_;
}
v_reusejp_3868_:
{
return v___x_3869_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___boxed(lean_object* v_upperBound_3872_, lean_object* v___x_3873_, lean_object* v___x_3874_, lean_object* v_a_3875_, lean_object* v_b_3876_, lean_object* v___y_3877_, lean_object* v___y_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_, lean_object* v___y_3881_){
_start:
{
lean_object* v_res_3882_; 
v_res_3882_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg(v_upperBound_3872_, v___x_3873_, v___x_3874_, v_a_3875_, v_b_3876_, v___y_3877_, v___y_3878_, v___y_3879_, v___y_3880_);
lean_dec(v___y_3880_);
lean_dec_ref(v___y_3879_);
lean_dec(v___y_3878_);
lean_dec_ref(v___y_3877_);
lean_dec_ref(v___x_3874_);
lean_dec_ref(v___x_3873_);
lean_dec(v_upperBound_3872_);
return v_res_3882_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_3884_; lean_object* v___x_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; 
v___x_3884_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__0));
v___x_3885_ = lean_unsigned_to_nat(8u);
v___x_3886_ = lean_unsigned_to_nat(281u);
v___x_3887_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__0));
v___x_3888_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_3889_ = l_mkPanicMessageWithDecl(v___x_3888_, v___x_3887_, v___x_3886_, v___x_3885_, v___x_3884_);
return v___x_3889_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg(lean_object* v_upperBound_3890_, lean_object* v_a_3891_, lean_object* v_b_3892_, lean_object* v___y_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_){
_start:
{
lean_object* v_a_3899_; uint8_t v___x_3903_; 
v___x_3903_ = lean_nat_dec_lt(v_a_3891_, v_upperBound_3890_);
if (v___x_3903_ == 0)
{
lean_object* v___x_3904_; 
lean_dec(v_a_3891_);
v___x_3904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3904_, 0, v_b_3892_);
return v___x_3904_;
}
else
{
lean_object* v_snd_3905_; lean_object* v_snd_3906_; lean_object* v_snd_3907_; lean_object* v_fst_3908_; lean_object* v___x_3910_; uint8_t v_isShared_3911_; uint8_t v_isSharedCheck_4032_; 
v_snd_3905_ = lean_ctor_get(v_b_3892_, 1);
lean_inc(v_snd_3905_);
v_snd_3906_ = lean_ctor_get(v_snd_3905_, 1);
lean_inc(v_snd_3906_);
v_snd_3907_ = lean_ctor_get(v_snd_3906_, 1);
lean_inc(v_snd_3907_);
v_fst_3908_ = lean_ctor_get(v_b_3892_, 0);
v_isSharedCheck_4032_ = !lean_is_exclusive(v_b_3892_);
if (v_isSharedCheck_4032_ == 0)
{
lean_object* v_unused_4033_; 
v_unused_4033_ = lean_ctor_get(v_b_3892_, 1);
lean_dec(v_unused_4033_);
v___x_3910_ = v_b_3892_;
v_isShared_3911_ = v_isSharedCheck_4032_;
goto v_resetjp_3909_;
}
else
{
lean_inc(v_fst_3908_);
lean_dec(v_b_3892_);
v___x_3910_ = lean_box(0);
v_isShared_3911_ = v_isSharedCheck_4032_;
goto v_resetjp_3909_;
}
v_resetjp_3909_:
{
lean_object* v_fst_3912_; lean_object* v___x_3914_; uint8_t v_isShared_3915_; uint8_t v_isSharedCheck_4030_; 
v_fst_3912_ = lean_ctor_get(v_snd_3905_, 0);
v_isSharedCheck_4030_ = !lean_is_exclusive(v_snd_3905_);
if (v_isSharedCheck_4030_ == 0)
{
lean_object* v_unused_4031_; 
v_unused_4031_ = lean_ctor_get(v_snd_3905_, 1);
lean_dec(v_unused_4031_);
v___x_3914_ = v_snd_3905_;
v_isShared_3915_ = v_isSharedCheck_4030_;
goto v_resetjp_3913_;
}
else
{
lean_inc(v_fst_3912_);
lean_dec(v_snd_3905_);
v___x_3914_ = lean_box(0);
v_isShared_3915_ = v_isSharedCheck_4030_;
goto v_resetjp_3913_;
}
v_resetjp_3913_:
{
lean_object* v_fst_3916_; lean_object* v___x_3918_; uint8_t v_isShared_3919_; uint8_t v_isSharedCheck_4028_; 
v_fst_3916_ = lean_ctor_get(v_snd_3906_, 0);
v_isSharedCheck_4028_ = !lean_is_exclusive(v_snd_3906_);
if (v_isSharedCheck_4028_ == 0)
{
lean_object* v_unused_4029_; 
v_unused_4029_ = lean_ctor_get(v_snd_3906_, 1);
lean_dec(v_unused_4029_);
v___x_3918_ = v_snd_3906_;
v_isShared_3919_ = v_isSharedCheck_4028_;
goto v_resetjp_3917_;
}
else
{
lean_inc(v_fst_3916_);
lean_dec(v_snd_3906_);
v___x_3918_ = lean_box(0);
v_isShared_3919_ = v_isSharedCheck_4028_;
goto v_resetjp_3917_;
}
v_resetjp_3917_:
{
lean_object* v_array_3920_; lean_object* v_start_3921_; lean_object* v_stop_3922_; uint8_t v___x_3923_; 
v_array_3920_ = lean_ctor_get(v_snd_3907_, 0);
v_start_3921_ = lean_ctor_get(v_snd_3907_, 1);
v_stop_3922_ = lean_ctor_get(v_snd_3907_, 2);
v___x_3923_ = lean_nat_dec_lt(v_start_3921_, v_stop_3922_);
if (v___x_3923_ == 0)
{
lean_object* v___x_3925_; 
lean_dec(v_a_3891_);
if (v_isShared_3919_ == 0)
{
v___x_3925_ = v___x_3918_;
goto v_reusejp_3924_;
}
else
{
lean_object* v_reuseFailAlloc_3933_; 
v_reuseFailAlloc_3933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3933_, 0, v_fst_3916_);
lean_ctor_set(v_reuseFailAlloc_3933_, 1, v_snd_3907_);
v___x_3925_ = v_reuseFailAlloc_3933_;
goto v_reusejp_3924_;
}
v_reusejp_3924_:
{
lean_object* v___x_3927_; 
if (v_isShared_3915_ == 0)
{
lean_ctor_set(v___x_3914_, 1, v___x_3925_);
v___x_3927_ = v___x_3914_;
goto v_reusejp_3926_;
}
else
{
lean_object* v_reuseFailAlloc_3932_; 
v_reuseFailAlloc_3932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3932_, 0, v_fst_3912_);
lean_ctor_set(v_reuseFailAlloc_3932_, 1, v___x_3925_);
v___x_3927_ = v_reuseFailAlloc_3932_;
goto v_reusejp_3926_;
}
v_reusejp_3926_:
{
lean_object* v___x_3929_; 
if (v_isShared_3911_ == 0)
{
lean_ctor_set(v___x_3910_, 1, v___x_3927_);
v___x_3929_ = v___x_3910_;
goto v_reusejp_3928_;
}
else
{
lean_object* v_reuseFailAlloc_3931_; 
v_reuseFailAlloc_3931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3931_, 0, v_fst_3908_);
lean_ctor_set(v_reuseFailAlloc_3931_, 1, v___x_3927_);
v___x_3929_ = v_reuseFailAlloc_3931_;
goto v_reusejp_3928_;
}
v_reusejp_3928_:
{
lean_object* v___x_3930_; 
v___x_3930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3930_, 0, v___x_3929_);
return v___x_3930_;
}
}
}
}
else
{
lean_object* v___x_3935_; uint8_t v_isShared_3936_; uint8_t v_isSharedCheck_4024_; 
lean_inc(v_stop_3922_);
lean_inc(v_start_3921_);
lean_inc_ref(v_array_3920_);
v_isSharedCheck_4024_ = !lean_is_exclusive(v_snd_3907_);
if (v_isSharedCheck_4024_ == 0)
{
lean_object* v_unused_4025_; lean_object* v_unused_4026_; lean_object* v_unused_4027_; 
v_unused_4025_ = lean_ctor_get(v_snd_3907_, 2);
lean_dec(v_unused_4025_);
v_unused_4026_ = lean_ctor_get(v_snd_3907_, 1);
lean_dec(v_unused_4026_);
v_unused_4027_ = lean_ctor_get(v_snd_3907_, 0);
lean_dec(v_unused_4027_);
v___x_3935_ = v_snd_3907_;
v_isShared_3936_ = v_isSharedCheck_4024_;
goto v_resetjp_3934_;
}
else
{
lean_dec(v_snd_3907_);
v___x_3935_ = lean_box(0);
v_isShared_3936_ = v_isSharedCheck_4024_;
goto v_resetjp_3934_;
}
v_resetjp_3934_:
{
lean_object* v_array_3937_; lean_object* v_start_3938_; lean_object* v_stop_3939_; lean_object* v___x_3940_; lean_object* v___x_3941_; lean_object* v___x_3942_; lean_object* v___x_3944_; 
v_array_3937_ = lean_ctor_get(v_fst_3916_, 0);
v_start_3938_ = lean_ctor_get(v_fst_3916_, 1);
v_stop_3939_ = lean_ctor_get(v_fst_3916_, 2);
v___x_3940_ = lean_array_fget(v_array_3920_, v_start_3921_);
v___x_3941_ = lean_unsigned_to_nat(1u);
v___x_3942_ = lean_nat_add(v_start_3921_, v___x_3941_);
lean_dec(v_start_3921_);
if (v_isShared_3936_ == 0)
{
lean_ctor_set(v___x_3935_, 1, v___x_3942_);
v___x_3944_ = v___x_3935_;
goto v_reusejp_3943_;
}
else
{
lean_object* v_reuseFailAlloc_4023_; 
v_reuseFailAlloc_4023_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4023_, 0, v_array_3920_);
lean_ctor_set(v_reuseFailAlloc_4023_, 1, v___x_3942_);
lean_ctor_set(v_reuseFailAlloc_4023_, 2, v_stop_3922_);
v___x_3944_ = v_reuseFailAlloc_4023_;
goto v_reusejp_3943_;
}
v_reusejp_3943_:
{
uint8_t v___x_3945_; 
v___x_3945_ = lean_nat_dec_lt(v_start_3938_, v_stop_3939_);
if (v___x_3945_ == 0)
{
lean_object* v___x_3947_; 
lean_dec(v___x_3940_);
lean_dec(v_a_3891_);
if (v_isShared_3919_ == 0)
{
lean_ctor_set(v___x_3918_, 1, v___x_3944_);
v___x_3947_ = v___x_3918_;
goto v_reusejp_3946_;
}
else
{
lean_object* v_reuseFailAlloc_3955_; 
v_reuseFailAlloc_3955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3955_, 0, v_fst_3916_);
lean_ctor_set(v_reuseFailAlloc_3955_, 1, v___x_3944_);
v___x_3947_ = v_reuseFailAlloc_3955_;
goto v_reusejp_3946_;
}
v_reusejp_3946_:
{
lean_object* v___x_3949_; 
if (v_isShared_3915_ == 0)
{
lean_ctor_set(v___x_3914_, 1, v___x_3947_);
v___x_3949_ = v___x_3914_;
goto v_reusejp_3948_;
}
else
{
lean_object* v_reuseFailAlloc_3954_; 
v_reuseFailAlloc_3954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3954_, 0, v_fst_3912_);
lean_ctor_set(v_reuseFailAlloc_3954_, 1, v___x_3947_);
v___x_3949_ = v_reuseFailAlloc_3954_;
goto v_reusejp_3948_;
}
v_reusejp_3948_:
{
lean_object* v___x_3951_; 
if (v_isShared_3911_ == 0)
{
lean_ctor_set(v___x_3910_, 1, v___x_3949_);
v___x_3951_ = v___x_3910_;
goto v_reusejp_3950_;
}
else
{
lean_object* v_reuseFailAlloc_3953_; 
v_reuseFailAlloc_3953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3953_, 0, v_fst_3908_);
lean_ctor_set(v_reuseFailAlloc_3953_, 1, v___x_3949_);
v___x_3951_ = v_reuseFailAlloc_3953_;
goto v_reusejp_3950_;
}
v_reusejp_3950_:
{
lean_object* v___x_3952_; 
v___x_3952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3952_, 0, v___x_3951_);
return v___x_3952_;
}
}
}
}
else
{
lean_object* v___x_3957_; uint8_t v_isShared_3958_; uint8_t v_isSharedCheck_4019_; 
lean_inc(v_stop_3939_);
lean_inc(v_start_3938_);
lean_inc_ref(v_array_3937_);
v_isSharedCheck_4019_ = !lean_is_exclusive(v_fst_3916_);
if (v_isSharedCheck_4019_ == 0)
{
lean_object* v_unused_4020_; lean_object* v_unused_4021_; lean_object* v_unused_4022_; 
v_unused_4020_ = lean_ctor_get(v_fst_3916_, 2);
lean_dec(v_unused_4020_);
v_unused_4021_ = lean_ctor_get(v_fst_3916_, 1);
lean_dec(v_unused_4021_);
v_unused_4022_ = lean_ctor_get(v_fst_3916_, 0);
lean_dec(v_unused_4022_);
v___x_3957_ = v_fst_3916_;
v_isShared_3958_ = v_isSharedCheck_4019_;
goto v_resetjp_3956_;
}
else
{
lean_dec(v_fst_3916_);
v___x_3957_ = lean_box(0);
v_isShared_3958_ = v_isSharedCheck_4019_;
goto v_resetjp_3956_;
}
v_resetjp_3956_:
{
lean_object* v___x_3959_; lean_object* v___x_3961_; 
v___x_3959_ = lean_nat_add(v_start_3938_, v___x_3941_);
lean_dec(v_start_3938_);
if (v_isShared_3958_ == 0)
{
lean_ctor_set(v___x_3957_, 1, v___x_3959_);
v___x_3961_ = v___x_3957_;
goto v_reusejp_3960_;
}
else
{
lean_object* v_reuseFailAlloc_4018_; 
v_reuseFailAlloc_4018_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4018_, 0, v_array_3937_);
lean_ctor_set(v_reuseFailAlloc_4018_, 1, v___x_3959_);
lean_ctor_set(v_reuseFailAlloc_4018_, 2, v_stop_3939_);
v___x_3961_ = v_reuseFailAlloc_4018_;
goto v_reusejp_3960_;
}
v_reusejp_3960_:
{
if (lean_obj_tag(v___x_3940_) == 1)
{
lean_object* v_val_3962_; lean_object* v___x_3964_; uint8_t v_isShared_3965_; uint8_t v_isSharedCheck_4006_; 
v_val_3962_ = lean_ctor_get(v___x_3940_, 0);
v_isSharedCheck_4006_ = !lean_is_exclusive(v___x_3940_);
if (v_isSharedCheck_4006_ == 0)
{
v___x_3964_ = v___x_3940_;
v_isShared_3965_ = v_isSharedCheck_4006_;
goto v_resetjp_3963_;
}
else
{
lean_inc(v_val_3962_);
lean_dec(v___x_3940_);
v___x_3964_ = lean_box(0);
v_isShared_3965_ = v_isSharedCheck_4006_;
goto v_resetjp_3963_;
}
v_resetjp_3963_:
{
lean_object* v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; lean_object* v___x_3971_; 
v___x_3966_ = lean_box(0);
v___x_3967_ = lean_unsigned_to_nat(0u);
v___x_3968_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___x_3969_ = lean_array_get(v___x_3966_, v_val_3962_, v___x_3967_);
lean_dec(v_val_3962_);
lean_inc(v_a_3891_);
if (v_isShared_3965_ == 0)
{
lean_ctor_set(v___x_3964_, 0, v_a_3891_);
v___x_3971_ = v___x_3964_;
goto v_reusejp_3970_;
}
else
{
lean_object* v_reuseFailAlloc_4005_; 
v_reuseFailAlloc_4005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4005_, 0, v_a_3891_);
v___x_3971_ = v_reuseFailAlloc_4005_;
goto v_reusejp_3970_;
}
v_reusejp_3970_:
{
uint8_t v___x_3972_; 
v___x_3972_ = l_Option_instDecidableEq___redArg(v___x_3968_, v___x_3969_, v___x_3971_);
if (v___x_3972_ == 0)
{
lean_object* v___x_3973_; lean_object* v___x_3974_; 
lean_dec_ref(v___x_3961_);
lean_dec_ref(v___x_3944_);
lean_del_object(v___x_3918_);
lean_del_object(v___x_3914_);
lean_dec(v_fst_3912_);
lean_del_object(v___x_3910_);
lean_dec(v_fst_3908_);
v___x_3973_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__1);
v___x_3974_ = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__1(v___x_3973_, v___y_3893_, v___y_3894_, v___y_3895_, v___y_3896_);
if (lean_ptr_tag(v___x_3974_) == 0)
{
lean_object* v_a_3975_; lean_object* v___x_3977_; uint8_t v_isShared_3978_; uint8_t v_isSharedCheck_3984_; 
v_a_3975_ = lean_ctor_get(v___x_3974_, 0);
v_isSharedCheck_3984_ = !lean_is_exclusive(v___x_3974_);
if (v_isSharedCheck_3984_ == 0)
{
v___x_3977_ = v___x_3974_;
v_isShared_3978_ = v_isSharedCheck_3984_;
goto v_resetjp_3976_;
}
else
{
lean_inc(v_a_3975_);
lean_dec(v___x_3974_);
v___x_3977_ = lean_box(0);
v_isShared_3978_ = v_isSharedCheck_3984_;
goto v_resetjp_3976_;
}
v_resetjp_3976_:
{
if (lean_obj_tag(v_a_3975_) == 0)
{
lean_object* v_a_3979_; lean_object* v___x_3981_; 
lean_dec(v_a_3891_);
v_a_3979_ = lean_ctor_get(v_a_3975_, 0);
lean_inc(v_a_3979_);
lean_dec_ref_known(v_a_3975_, 1);
if (v_isShared_3978_ == 0)
{
lean_ctor_set(v___x_3977_, 0, v_a_3979_);
v___x_3981_ = v___x_3977_;
goto v_reusejp_3980_;
}
else
{
lean_object* v_reuseFailAlloc_3982_; 
v_reuseFailAlloc_3982_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3982_, 0, v_a_3979_);
v___x_3981_ = v_reuseFailAlloc_3982_;
goto v_reusejp_3980_;
}
v_reusejp_3980_:
{
return v___x_3981_;
}
}
else
{
lean_object* v_a_3983_; 
lean_del_object(v___x_3977_);
v_a_3983_ = lean_ctor_get(v_a_3975_, 0);
lean_inc(v_a_3983_);
lean_dec_ref_known(v_a_3975_, 1);
v_a_3899_ = v_a_3983_;
goto v___jp_3898_;
}
}
}
else
{
lean_object* v_a_3985_; lean_object* v___x_3987_; uint8_t v_isShared_3988_; uint8_t v_isSharedCheck_3992_; 
lean_dec(v_a_3891_);
v_a_3985_ = lean_ctor_get(v___x_3974_, 0);
v_isSharedCheck_3992_ = !lean_is_exclusive(v___x_3974_);
if (v_isSharedCheck_3992_ == 0)
{
v___x_3987_ = v___x_3974_;
v_isShared_3988_ = v_isSharedCheck_3992_;
goto v_resetjp_3986_;
}
else
{
lean_inc(v_a_3985_);
lean_dec(v___x_3974_);
v___x_3987_ = lean_box(0);
v_isShared_3988_ = v_isSharedCheck_3992_;
goto v_resetjp_3986_;
}
v_resetjp_3986_:
{
lean_object* v___x_3990_; 
if (v_isShared_3988_ == 0)
{
v___x_3990_ = v___x_3987_;
goto v_reusejp_3989_;
}
else
{
lean_object* v_reuseFailAlloc_3991_; 
v_reuseFailAlloc_3991_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3991_, 0, v_a_3985_);
v___x_3990_ = v_reuseFailAlloc_3991_;
goto v_reusejp_3989_;
}
v_reusejp_3989_:
{
return v___x_3990_;
}
}
}
}
else
{
lean_object* v___x_3993_; lean_object* v___x_3994_; lean_object* v___x_3995_; lean_object* v___x_3997_; 
lean_inc(v_fst_3912_);
v___x_3993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3993_, 0, v_fst_3912_);
v___x_3994_ = lean_array_push(v_fst_3908_, v___x_3993_);
v___x_3995_ = lean_nat_add(v_fst_3912_, v___x_3941_);
lean_dec(v_fst_3912_);
if (v_isShared_3919_ == 0)
{
lean_ctor_set(v___x_3918_, 1, v___x_3944_);
lean_ctor_set(v___x_3918_, 0, v___x_3961_);
v___x_3997_ = v___x_3918_;
goto v_reusejp_3996_;
}
else
{
lean_object* v_reuseFailAlloc_4004_; 
v_reuseFailAlloc_4004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4004_, 0, v___x_3961_);
lean_ctor_set(v_reuseFailAlloc_4004_, 1, v___x_3944_);
v___x_3997_ = v_reuseFailAlloc_4004_;
goto v_reusejp_3996_;
}
v_reusejp_3996_:
{
lean_object* v___x_3999_; 
if (v_isShared_3915_ == 0)
{
lean_ctor_set(v___x_3914_, 1, v___x_3997_);
lean_ctor_set(v___x_3914_, 0, v___x_3995_);
v___x_3999_ = v___x_3914_;
goto v_reusejp_3998_;
}
else
{
lean_object* v_reuseFailAlloc_4003_; 
v_reuseFailAlloc_4003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4003_, 0, v___x_3995_);
lean_ctor_set(v_reuseFailAlloc_4003_, 1, v___x_3997_);
v___x_3999_ = v_reuseFailAlloc_4003_;
goto v_reusejp_3998_;
}
v_reusejp_3998_:
{
lean_object* v___x_4001_; 
if (v_isShared_3911_ == 0)
{
lean_ctor_set(v___x_3910_, 1, v___x_3999_);
lean_ctor_set(v___x_3910_, 0, v___x_3994_);
v___x_4001_ = v___x_3910_;
goto v_reusejp_4000_;
}
else
{
lean_object* v_reuseFailAlloc_4002_; 
v_reuseFailAlloc_4002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4002_, 0, v___x_3994_);
lean_ctor_set(v_reuseFailAlloc_4002_, 1, v___x_3999_);
v___x_4001_ = v_reuseFailAlloc_4002_;
goto v_reusejp_4000_;
}
v_reusejp_4000_:
{
v_a_3899_ = v___x_4001_;
goto v___jp_3898_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4010_; 
lean_dec(v___x_3940_);
v___x_4007_ = lean_box(0);
v___x_4008_ = lean_array_push(v_fst_3908_, v___x_4007_);
if (v_isShared_3919_ == 0)
{
lean_ctor_set(v___x_3918_, 1, v___x_3944_);
lean_ctor_set(v___x_3918_, 0, v___x_3961_);
v___x_4010_ = v___x_3918_;
goto v_reusejp_4009_;
}
else
{
lean_object* v_reuseFailAlloc_4017_; 
v_reuseFailAlloc_4017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4017_, 0, v___x_3961_);
lean_ctor_set(v_reuseFailAlloc_4017_, 1, v___x_3944_);
v___x_4010_ = v_reuseFailAlloc_4017_;
goto v_reusejp_4009_;
}
v_reusejp_4009_:
{
lean_object* v___x_4012_; 
if (v_isShared_3915_ == 0)
{
lean_ctor_set(v___x_3914_, 1, v___x_4010_);
v___x_4012_ = v___x_3914_;
goto v_reusejp_4011_;
}
else
{
lean_object* v_reuseFailAlloc_4016_; 
v_reuseFailAlloc_4016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4016_, 0, v_fst_3912_);
lean_ctor_set(v_reuseFailAlloc_4016_, 1, v___x_4010_);
v___x_4012_ = v_reuseFailAlloc_4016_;
goto v_reusejp_4011_;
}
v_reusejp_4011_:
{
lean_object* v___x_4014_; 
if (v_isShared_3911_ == 0)
{
lean_ctor_set(v___x_3910_, 1, v___x_4012_);
lean_ctor_set(v___x_3910_, 0, v___x_4008_);
v___x_4014_ = v___x_3910_;
goto v_reusejp_4013_;
}
else
{
lean_object* v_reuseFailAlloc_4015_; 
v_reuseFailAlloc_4015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4015_, 0, v___x_4008_);
lean_ctor_set(v_reuseFailAlloc_4015_, 1, v___x_4012_);
v___x_4014_ = v_reuseFailAlloc_4015_;
goto v_reusejp_4013_;
}
v_reusejp_4013_:
{
v_a_3899_ = v___x_4014_;
goto v___jp_3898_;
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
v___jp_3898_:
{
lean_object* v___x_3900_; lean_object* v___x_3901_; 
v___x_3900_ = lean_unsigned_to_nat(1u);
v___x_3901_ = lean_nat_add(v_a_3891_, v___x_3900_);
lean_dec(v_a_3891_);
v_a_3891_ = v___x_3901_;
v_b_3892_ = v_a_3899_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___boxed(lean_object* v_upperBound_4034_, lean_object* v_a_4035_, lean_object* v_b_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_, lean_object* v___y_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_){
_start:
{
lean_object* v_res_4042_; 
v_res_4042_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg(v_upperBound_4034_, v_a_4035_, v_b_4036_, v___y_4037_, v___y_4038_, v___y_4039_, v___y_4040_);
lean_dec(v___y_4040_);
lean_dec_ref(v___y_4039_);
lean_dec(v___y_4038_);
lean_dec_ref(v___y_4037_);
lean_dec(v_upperBound_4034_);
return v_res_4042_;
}
}
static lean_object* _init_l_Lean_Elab_getFixedParamPerms___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4044_; lean_object* v___x_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; lean_object* v___x_4048_; lean_object* v___x_4049_; 
v___x_4044_ = ((lean_object*)(l_Lean_Elab_getFixedParamPerms___lam__0___closed__0));
v___x_4045_ = lean_unsigned_to_nat(4u);
v___x_4046_ = lean_unsigned_to_nat(275u);
v___x_4047_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__0));
v___x_4048_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4049_ = l_mkPanicMessageWithDecl(v___x_4048_, v___x_4047_, v___x_4046_, v___x_4045_, v___x_4044_);
return v___x_4049_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamPerms___lam__0(lean_object* v_a_4050_, lean_object* v___x_4051_, lean_object* v___x_4052_, lean_object* v_xs_4053_, lean_object* v_x_4054_, lean_object* v___y_4055_, lean_object* v___y_4056_, lean_object* v___y_4057_, lean_object* v___y_4058_){
_start:
{
lean_object* v_graph_4060_; lean_object* v_revDeps_4061_; lean_object* v___x_4063_; uint8_t v_isShared_4064_; uint8_t v_isSharedCheck_4114_; 
v_graph_4060_ = lean_ctor_get(v_a_4050_, 0);
v_revDeps_4061_ = lean_ctor_get(v_a_4050_, 1);
v_isSharedCheck_4114_ = !lean_is_exclusive(v_a_4050_);
if (v_isSharedCheck_4114_ == 0)
{
v___x_4063_ = v_a_4050_;
v_isShared_4064_ = v_isSharedCheck_4114_;
goto v_resetjp_4062_;
}
else
{
lean_inc(v_revDeps_4061_);
lean_inc(v_graph_4060_);
lean_dec(v_a_4050_);
v___x_4063_ = lean_box(0);
v_isShared_4064_ = v_isSharedCheck_4114_;
goto v_resetjp_4062_;
}
v_resetjp_4062_:
{
lean_object* v___x_4065_; lean_object* v___x_4066_; lean_object* v___x_4067_; uint8_t v___x_4068_; 
v___x_4065_ = lean_array_get_borrowed(v___x_4051_, v_graph_4060_, v___x_4052_);
v___x_4066_ = lean_array_get_size(v_xs_4053_);
v___x_4067_ = lean_array_get_size(v___x_4065_);
v___x_4068_ = lean_nat_dec_eq(v___x_4066_, v___x_4067_);
if (v___x_4068_ == 0)
{
lean_object* v___x_4069_; lean_object* v___x_4070_; 
lean_del_object(v___x_4063_);
lean_dec_ref(v_revDeps_4061_);
lean_dec_ref(v_graph_4060_);
lean_dec_ref(v_xs_4053_);
lean_dec(v___x_4052_);
v___x_4069_ = lean_obj_once(&l_Lean_Elab_getFixedParamPerms___lam__0___closed__1, &l_Lean_Elab_getFixedParamPerms___lam__0___closed__1_once, _init_l_Lean_Elab_getFixedParamPerms___lam__0___closed__1);
v___x_4070_ = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__0(v___x_4069_, v___y_4055_, v___y_4056_, v___y_4057_, v___y_4058_);
return v___x_4070_;
}
else
{
lean_object* v___x_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; lean_object* v___x_4075_; 
v___x_4071_ = lean_mk_empty_array_with_capacity(v___x_4052_);
lean_inc_n(v___x_4052_, 2);
v___x_4072_ = l_Array_toSubarray___redArg(v_xs_4053_, v___x_4052_, v___x_4066_);
lean_inc(v___x_4065_);
v___x_4073_ = l_Array_toSubarray___redArg(v___x_4065_, v___x_4052_, v___x_4067_);
if (v_isShared_4064_ == 0)
{
lean_ctor_set(v___x_4063_, 1, v___x_4073_);
lean_ctor_set(v___x_4063_, 0, v___x_4072_);
v___x_4075_ = v___x_4063_;
goto v_reusejp_4074_;
}
else
{
lean_object* v_reuseFailAlloc_4113_; 
v_reuseFailAlloc_4113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4113_, 0, v___x_4072_);
lean_ctor_set(v_reuseFailAlloc_4113_, 1, v___x_4073_);
v___x_4075_ = v_reuseFailAlloc_4113_;
goto v_reusejp_4074_;
}
v_reusejp_4074_:
{
lean_object* v___x_4076_; lean_object* v___x_4077_; lean_object* v___x_4078_; 
lean_inc(v___x_4052_);
v___x_4076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4076_, 0, v___x_4052_);
lean_ctor_set(v___x_4076_, 1, v___x_4075_);
v___x_4077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4077_, 0, v___x_4071_);
lean_ctor_set(v___x_4077_, 1, v___x_4076_);
v___x_4078_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg(v___x_4066_, v___x_4052_, v___x_4077_, v___y_4055_, v___y_4056_, v___y_4057_, v___y_4058_);
if (lean_ptr_tag(v___x_4078_) == 0)
{
lean_object* v_a_4079_; lean_object* v_snd_4080_; lean_object* v_fst_4081_; lean_object* v_fst_4082_; lean_object* v___x_4083_; lean_object* v___x_4084_; lean_object* v___x_4085_; lean_object* v___x_4086_; lean_object* v___x_4087_; 
v_a_4079_ = lean_ctor_get(v___x_4078_, 0);
lean_inc(v_a_4079_);
lean_dec_ref_known(v___x_4078_, 1);
v_snd_4080_ = lean_ctor_get(v_a_4079_, 1);
lean_inc(v_snd_4080_);
v_fst_4081_ = lean_ctor_get(v_a_4079_, 0);
lean_inc_n(v_fst_4081_, 2);
lean_dec(v_a_4079_);
v_fst_4082_ = lean_ctor_get(v_snd_4080_, 0);
lean_inc(v_fst_4082_);
lean_dec(v_snd_4080_);
v___x_4083_ = lean_unsigned_to_nat(1u);
v___x_4084_ = lean_array_get_size(v_graph_4060_);
v___x_4085_ = lean_mk_empty_array_with_capacity(v___x_4083_);
v___x_4086_ = lean_array_push(v___x_4085_, v_fst_4081_);
v___x_4087_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg(v___x_4084_, v_graph_4060_, v_fst_4081_, v___x_4083_, v___x_4086_, v___y_4055_, v___y_4056_, v___y_4057_, v___y_4058_);
lean_dec(v_fst_4081_);
lean_dec_ref(v_graph_4060_);
if (lean_ptr_tag(v___x_4087_) == 0)
{
lean_object* v_a_4088_; lean_object* v___x_4090_; uint8_t v_isShared_4091_; uint8_t v_isSharedCheck_4096_; 
v_a_4088_ = lean_ctor_get(v___x_4087_, 0);
v_isSharedCheck_4096_ = !lean_is_exclusive(v___x_4087_);
if (v_isSharedCheck_4096_ == 0)
{
v___x_4090_ = v___x_4087_;
v_isShared_4091_ = v_isSharedCheck_4096_;
goto v_resetjp_4089_;
}
else
{
lean_inc(v_a_4088_);
lean_dec(v___x_4087_);
v___x_4090_ = lean_box(0);
v_isShared_4091_ = v_isSharedCheck_4096_;
goto v_resetjp_4089_;
}
v_resetjp_4089_:
{
lean_object* v___x_4092_; lean_object* v___x_4094_; 
v___x_4092_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4092_, 0, v_fst_4082_);
lean_ctor_set(v___x_4092_, 1, v_a_4088_);
lean_ctor_set(v___x_4092_, 2, v_revDeps_4061_);
if (v_isShared_4091_ == 0)
{
lean_ctor_set(v___x_4090_, 0, v___x_4092_);
v___x_4094_ = v___x_4090_;
goto v_reusejp_4093_;
}
else
{
lean_object* v_reuseFailAlloc_4095_; 
v_reuseFailAlloc_4095_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4095_, 0, v___x_4092_);
v___x_4094_ = v_reuseFailAlloc_4095_;
goto v_reusejp_4093_;
}
v_reusejp_4093_:
{
return v___x_4094_;
}
}
}
else
{
lean_object* v_a_4097_; lean_object* v___x_4099_; uint8_t v_isShared_4100_; uint8_t v_isSharedCheck_4104_; 
lean_dec(v_fst_4082_);
lean_dec_ref(v_revDeps_4061_);
v_a_4097_ = lean_ctor_get(v___x_4087_, 0);
v_isSharedCheck_4104_ = !lean_is_exclusive(v___x_4087_);
if (v_isSharedCheck_4104_ == 0)
{
v___x_4099_ = v___x_4087_;
v_isShared_4100_ = v_isSharedCheck_4104_;
goto v_resetjp_4098_;
}
else
{
lean_inc(v_a_4097_);
lean_dec(v___x_4087_);
v___x_4099_ = lean_box(0);
v_isShared_4100_ = v_isSharedCheck_4104_;
goto v_resetjp_4098_;
}
v_resetjp_4098_:
{
lean_object* v___x_4102_; 
if (v_isShared_4100_ == 0)
{
v___x_4102_ = v___x_4099_;
goto v_reusejp_4101_;
}
else
{
lean_object* v_reuseFailAlloc_4103_; 
v_reuseFailAlloc_4103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4103_, 0, v_a_4097_);
v___x_4102_ = v_reuseFailAlloc_4103_;
goto v_reusejp_4101_;
}
v_reusejp_4101_:
{
return v___x_4102_;
}
}
}
}
else
{
lean_object* v_a_4105_; lean_object* v___x_4107_; uint8_t v_isShared_4108_; uint8_t v_isSharedCheck_4112_; 
lean_dec_ref(v_revDeps_4061_);
lean_dec_ref(v_graph_4060_);
v_a_4105_ = lean_ctor_get(v___x_4078_, 0);
v_isSharedCheck_4112_ = !lean_is_exclusive(v___x_4078_);
if (v_isSharedCheck_4112_ == 0)
{
v___x_4107_ = v___x_4078_;
v_isShared_4108_ = v_isSharedCheck_4112_;
goto v_resetjp_4106_;
}
else
{
lean_inc(v_a_4105_);
lean_dec(v___x_4078_);
v___x_4107_ = lean_box(0);
v_isShared_4108_ = v_isSharedCheck_4112_;
goto v_resetjp_4106_;
}
v_resetjp_4106_:
{
lean_object* v___x_4110_; 
if (v_isShared_4108_ == 0)
{
v___x_4110_ = v___x_4107_;
goto v_reusejp_4109_;
}
else
{
lean_object* v_reuseFailAlloc_4111_; 
v_reuseFailAlloc_4111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4111_, 0, v_a_4105_);
v___x_4110_ = v_reuseFailAlloc_4111_;
goto v_reusejp_4109_;
}
v_reusejp_4109_:
{
return v___x_4110_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamPerms___lam__0___boxed(lean_object* v_a_4115_, lean_object* v___x_4116_, lean_object* v___x_4117_, lean_object* v_xs_4118_, lean_object* v_x_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_, lean_object* v___y_4123_, lean_object* v___y_4124_){
_start:
{
lean_object* v_res_4125_; 
v_res_4125_ = l_Lean_Elab_getFixedParamPerms___lam__0(v_a_4115_, v___x_4116_, v___x_4117_, v_xs_4118_, v_x_4119_, v___y_4120_, v___y_4121_, v___y_4122_, v___y_4123_);
lean_dec(v___y_4123_);
lean_dec_ref(v___y_4122_);
lean_dec(v___y_4121_);
lean_dec_ref(v___y_4120_);
lean_dec_ref(v_x_4119_);
lean_dec_ref(v___x_4116_);
return v_res_4125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamPerms(lean_object* v_preDefs_4126_, lean_object* v_a_4127_, lean_object* v_a_4128_, lean_object* v_a_4129_, lean_object* v_a_4130_){
_start:
{
lean_object* v___x_4132_; lean_object* v___x_4133_; lean_object* v___x_4134_; 
v___x_4132_ = l_Lean_Elab_instInhabitedPreDefinition_default;
v___x_4133_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
lean_inc_ref(v_preDefs_4126_);
v___x_4134_ = l_Lean_Elab_getFixedParamsInfo(v_preDefs_4126_, v_a_4127_, v_a_4128_, v_a_4129_, v_a_4130_);
if (lean_ptr_tag(v___x_4134_) == 0)
{
lean_object* v_a_4135_; lean_object* v___x_4136_; lean_object* v___x_4137_; lean_object* v_value_4138_; lean_object* v___f_4139_; uint8_t v___x_4140_; lean_object* v___x_4141_; 
v_a_4135_ = lean_ctor_get(v___x_4134_, 0);
lean_inc(v_a_4135_);
lean_dec_ref_known(v___x_4134_, 1);
v___x_4136_ = lean_unsigned_to_nat(0u);
v___x_4137_ = lean_array_get(v___x_4132_, v_preDefs_4126_, v___x_4136_);
lean_dec_ref(v_preDefs_4126_);
v_value_4138_ = lean_ctor_get(v___x_4137_, 7);
lean_inc_ref(v_value_4138_);
lean_dec(v___x_4137_);
v___f_4139_ = lean_alloc_closure((void*)(l_Lean_Elab_getFixedParamPerms___lam__0___boxed), 10, 3);
lean_closure_set(v___f_4139_, 0, v_a_4135_);
lean_closure_set(v___f_4139_, 1, v___x_4133_);
lean_closure_set(v___f_4139_, 2, v___x_4136_);
v___x_4140_ = 0;
v___x_4141_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(v_value_4138_, v___f_4139_, v___x_4140_, v_a_4127_, v_a_4128_, v_a_4129_, v_a_4130_);
return v___x_4141_;
}
else
{
lean_object* v_a_4142_; lean_object* v___x_4144_; uint8_t v_isShared_4145_; uint8_t v_isSharedCheck_4149_; 
lean_dec_ref(v_preDefs_4126_);
v_a_4142_ = lean_ctor_get(v___x_4134_, 0);
v_isSharedCheck_4149_ = !lean_is_exclusive(v___x_4134_);
if (v_isSharedCheck_4149_ == 0)
{
v___x_4144_ = v___x_4134_;
v_isShared_4145_ = v_isSharedCheck_4149_;
goto v_resetjp_4143_;
}
else
{
lean_inc(v_a_4142_);
lean_dec(v___x_4134_);
v___x_4144_ = lean_box(0);
v_isShared_4145_ = v_isSharedCheck_4149_;
goto v_resetjp_4143_;
}
v_resetjp_4143_:
{
lean_object* v___x_4147_; 
if (v_isShared_4145_ == 0)
{
v___x_4147_ = v___x_4144_;
goto v_reusejp_4146_;
}
else
{
lean_object* v_reuseFailAlloc_4148_; 
v_reuseFailAlloc_4148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4148_, 0, v_a_4142_);
v___x_4147_ = v_reuseFailAlloc_4148_;
goto v_reusejp_4146_;
}
v_reusejp_4146_:
{
return v___x_4147_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamPerms___boxed(lean_object* v_preDefs_4150_, lean_object* v_a_4151_, lean_object* v_a_4152_, lean_object* v_a_4153_, lean_object* v_a_4154_, lean_object* v_a_4155_){
_start:
{
lean_object* v_res_4156_; 
v_res_4156_ = l_Lean_Elab_getFixedParamPerms(v_preDefs_4150_, v_a_4151_, v_a_4152_, v_a_4153_, v_a_4154_);
lean_dec(v_a_4154_);
lean_dec_ref(v_a_4153_);
lean_dec(v_a_4152_);
lean_dec_ref(v_a_4151_);
return v_res_4156_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4(lean_object* v_upperBound_4157_, lean_object* v___x_4158_, lean_object* v___x_4159_, lean_object* v_inst_4160_, lean_object* v_R_4161_, lean_object* v_a_4162_, lean_object* v_b_4163_, lean_object* v_c_4164_, lean_object* v___y_4165_, lean_object* v___y_4166_, lean_object* v___y_4167_, lean_object* v___y_4168_){
_start:
{
lean_object* v___x_4170_; 
v___x_4170_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg(v_upperBound_4157_, v___x_4158_, v___x_4159_, v_a_4162_, v_b_4163_, v___y_4165_, v___y_4166_, v___y_4167_, v___y_4168_);
return v___x_4170_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___boxed(lean_object* v_upperBound_4171_, lean_object* v___x_4172_, lean_object* v___x_4173_, lean_object* v_inst_4174_, lean_object* v_R_4175_, lean_object* v_a_4176_, lean_object* v_b_4177_, lean_object* v_c_4178_, lean_object* v___y_4179_, lean_object* v___y_4180_, lean_object* v___y_4181_, lean_object* v___y_4182_, lean_object* v___y_4183_){
_start:
{
lean_object* v_res_4184_; 
v_res_4184_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4(v_upperBound_4171_, v___x_4172_, v___x_4173_, v_inst_4174_, v_R_4175_, v_a_4176_, v_b_4177_, v_c_4178_, v___y_4179_, v___y_4180_, v___y_4181_, v___y_4182_);
lean_dec(v___y_4182_);
lean_dec_ref(v___y_4181_);
lean_dec(v___y_4180_);
lean_dec_ref(v___y_4179_);
lean_dec_ref(v___x_4173_);
lean_dec_ref(v___x_4172_);
lean_dec(v_upperBound_4171_);
return v_res_4184_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5(lean_object* v_upperBound_4185_, lean_object* v_inst_4186_, lean_object* v_R_4187_, lean_object* v_a_4188_, lean_object* v_b_4189_, lean_object* v_c_4190_, lean_object* v___y_4191_, lean_object* v___y_4192_, lean_object* v___y_4193_, lean_object* v___y_4194_){
_start:
{
lean_object* v___x_4196_; 
v___x_4196_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg(v_upperBound_4185_, v_a_4188_, v_b_4189_, v___y_4191_, v___y_4192_, v___y_4193_, v___y_4194_);
return v___x_4196_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___boxed(lean_object* v_upperBound_4197_, lean_object* v_inst_4198_, lean_object* v_R_4199_, lean_object* v_a_4200_, lean_object* v_b_4201_, lean_object* v_c_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_, lean_object* v___y_4207_){
_start:
{
lean_object* v_res_4208_; 
v_res_4208_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5(v_upperBound_4197_, v_inst_4198_, v_R_4199_, v_a_4200_, v_b_4201_, v_c_4202_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_);
lean_dec(v___y_4206_);
lean_dec_ref(v___y_4205_);
lean_dec(v___y_4204_);
lean_dec_ref(v___y_4203_);
lean_dec(v_upperBound_4197_);
return v_res_4208_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_FixedParamPerm_numFixed_spec__0(lean_object* v_as_4209_, size_t v_i_4210_, size_t v_stop_4211_, lean_object* v_b_4212_){
_start:
{
uint8_t v___x_4213_; 
v___x_4213_ = lean_usize_dec_eq(v_i_4210_, v_stop_4211_);
if (v___x_4213_ == 0)
{
size_t v___x_4214_; size_t v___x_4215_; lean_object* v___x_4216_; 
v___x_4214_ = ((size_t)1ULL);
v___x_4215_ = lean_usize_sub(v_i_4210_, v___x_4214_);
v___x_4216_ = lean_array_uget_borrowed(v_as_4209_, v___x_4215_);
if (!lean_is_scalar(v___x_4216_))
{
lean_object* v___x_4218_; lean_object* v___x_4219_; 
v___x_4218_ = lean_unsigned_to_nat(1u);
v___x_4219_ = lean_nat_add(v_b_4212_, v___x_4218_);
lean_dec(v_b_4212_);
v_i_4210_ = v___x_4215_;
v_b_4212_ = v___x_4219_;
goto _start;
}
else
{
v_i_4210_ = v___x_4215_;
goto _start;
}
}
else
{
return v_b_4212_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_FixedParamPerm_numFixed_spec__0___boxed(lean_object* v_as_4221_, lean_object* v_i_4222_, lean_object* v_stop_4223_, lean_object* v_b_4224_){
_start:
{
size_t v_i_boxed_4225_; size_t v_stop_boxed_4226_; lean_object* v_res_4227_; 
v_i_boxed_4225_ = lean_unbox_usize(v_i_4222_);
lean_dec(v_i_4222_);
v_stop_boxed_4226_ = lean_unbox_usize(v_stop_4223_);
lean_dec(v_stop_4223_);
v_res_4227_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_FixedParamPerm_numFixed_spec__0(v_as_4221_, v_i_boxed_4225_, v_stop_boxed_4226_, v_b_4224_);
lean_dec_ref(v_as_4221_);
return v_res_4227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_numFixed(lean_object* v_perm_4228_){
_start:
{
lean_object* v___x_4229_; lean_object* v___x_4230_; uint8_t v___x_4231_; 
v___x_4229_ = lean_unsigned_to_nat(0u);
v___x_4230_ = lean_array_get_size(v_perm_4228_);
v___x_4231_ = lean_nat_dec_lt(v___x_4229_, v___x_4230_);
if (v___x_4231_ == 0)
{
return v___x_4229_;
}
else
{
size_t v___x_4232_; size_t v___x_4233_; lean_object* v___x_4234_; 
v___x_4232_ = lean_usize_of_nat(v___x_4230_);
v___x_4233_ = ((size_t)0ULL);
v___x_4234_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_FixedParamPerm_numFixed_spec__0(v_perm_4228_, v___x_4232_, v___x_4233_, v___x_4229_);
return v___x_4234_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_numFixed___boxed(lean_object* v_perm_4235_){
_start:
{
lean_object* v_res_4236_; 
v_res_4236_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_4235_);
lean_dec_ref(v_perm_4235_);
return v_res_4236_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_FixedParamPerm_isFixed(lean_object* v_perm_4237_, lean_object* v_i_4238_){
_start:
{
lean_object* v___x_4239_; uint8_t v___x_4240_; 
v___x_4239_ = lean_array_get_size(v_perm_4237_);
v___x_4240_ = lean_nat_dec_lt(v_i_4238_, v___x_4239_);
if (v___x_4240_ == 0)
{
return v___x_4240_;
}
else
{
lean_object* v___x_4241_; 
v___x_4241_ = lean_array_fget_borrowed(v_perm_4237_, v_i_4238_);
if (!lean_is_scalar(v___x_4241_))
{
return v___x_4240_;
}
else
{
uint8_t v___x_4242_; 
v___x_4242_ = 0;
return v___x_4242_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_isFixed___boxed(lean_object* v_perm_4243_, lean_object* v_i_4244_){
_start:
{
uint8_t v_res_4245_; lean_object* v_r_4246_; 
v_res_4245_ = l_Lean_Elab_FixedParamPerm_isFixed(v_perm_4243_, v_i_4244_);
lean_dec(v_i_4244_);
lean_dec_ref(v_perm_4243_);
v_r_4246_ = lean_box(v_res_4245_);
return v_r_4246_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(lean_object* v_msg_4247_, lean_object* v___y_4248_, lean_object* v___y_4249_, lean_object* v___y_4250_, lean_object* v___y_4251_){
_start:
{
lean_object* v___f_4253_; lean_object* v___x_709__overap_4254_; lean_object* v___x_4255_; 
v___f_4253_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_709__overap_4254_ = lean_panic_fn_borrowed(v___f_4253_, v_msg_4247_);
lean_inc(v___y_4251_);
lean_inc_ref(v___y_4250_);
lean_inc(v___y_4249_);
lean_inc_ref(v___y_4248_);
v___x_4255_ = lean_apply_5(v___x_709__overap_4254_, v___y_4248_, v___y_4249_, v___y_4250_, v___y_4251_, lean_box(0));
return v___x_4255_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg___boxed(lean_object* v_msg_4256_, lean_object* v___y_4257_, lean_object* v___y_4258_, lean_object* v___y_4259_, lean_object* v___y_4260_, lean_object* v___y_4261_){
_start:
{
lean_object* v_res_4262_; 
v_res_4262_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v_msg_4256_, v___y_4257_, v___y_4258_, v___y_4259_, v___y_4260_);
lean_dec(v___y_4260_);
lean_dec_ref(v___y_4259_);
lean_dec(v___y_4258_);
lean_dec_ref(v___y_4257_);
return v_res_4262_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0(lean_object* v_00_u03b1_4263_, lean_object* v_msg_4264_, lean_object* v___y_4265_, lean_object* v___y_4266_, lean_object* v___y_4267_, lean_object* v___y_4268_){
_start:
{
lean_object* v___x_4270_; 
v___x_4270_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v_msg_4264_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
return v___x_4270_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___boxed(lean_object* v_00_u03b1_4271_, lean_object* v_msg_4272_, lean_object* v___y_4273_, lean_object* v___y_4274_, lean_object* v___y_4275_, lean_object* v___y_4276_, lean_object* v___y_4277_){
_start:
{
lean_object* v_res_4278_; 
v_res_4278_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0(v_00_u03b1_4271_, v_msg_4272_, v___y_4273_, v___y_4274_, v___y_4275_, v___y_4276_);
lean_dec(v___y_4276_);
lean_dec_ref(v___y_4275_);
lean_dec(v___y_4274_);
lean_dec_ref(v___y_4273_);
return v_res_4278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(lean_object* v_type_4279_, lean_object* v_maxFVars_x3f_4280_, lean_object* v_k_4281_, uint8_t v_cleanupAnnotations_4282_, uint8_t v_whnfType_4283_, lean_object* v___y_4284_, lean_object* v___y_4285_, lean_object* v___y_4286_, lean_object* v___y_4287_){
_start:
{
lean_object* v___f_4289_; lean_object* v___x_4290_; 
v___f_4289_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_4289_, 0, v_k_4281_);
v___x_4290_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_4279_, v_maxFVars_x3f_4280_, v___f_4289_, v_cleanupAnnotations_4282_, v_whnfType_4283_, v___y_4284_, v___y_4285_, v___y_4286_, v___y_4287_);
if (lean_ptr_tag(v___x_4290_) == 0)
{
lean_object* v_a_4291_; lean_object* v___x_4293_; uint8_t v_isShared_4294_; uint8_t v_isSharedCheck_4298_; 
v_a_4291_ = lean_ctor_get(v___x_4290_, 0);
v_isSharedCheck_4298_ = !lean_is_exclusive(v___x_4290_);
if (v_isSharedCheck_4298_ == 0)
{
v___x_4293_ = v___x_4290_;
v_isShared_4294_ = v_isSharedCheck_4298_;
goto v_resetjp_4292_;
}
else
{
lean_inc(v_a_4291_);
lean_dec(v___x_4290_);
v___x_4293_ = lean_box(0);
v_isShared_4294_ = v_isSharedCheck_4298_;
goto v_resetjp_4292_;
}
v_resetjp_4292_:
{
lean_object* v___x_4296_; 
if (v_isShared_4294_ == 0)
{
v___x_4296_ = v___x_4293_;
goto v_reusejp_4295_;
}
else
{
lean_object* v_reuseFailAlloc_4297_; 
v_reuseFailAlloc_4297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4297_, 0, v_a_4291_);
v___x_4296_ = v_reuseFailAlloc_4297_;
goto v_reusejp_4295_;
}
v_reusejp_4295_:
{
return v___x_4296_;
}
}
}
else
{
lean_object* v_a_4299_; lean_object* v___x_4301_; uint8_t v_isShared_4302_; uint8_t v_isSharedCheck_4306_; 
v_a_4299_ = lean_ctor_get(v___x_4290_, 0);
v_isSharedCheck_4306_ = !lean_is_exclusive(v___x_4290_);
if (v_isSharedCheck_4306_ == 0)
{
v___x_4301_ = v___x_4290_;
v_isShared_4302_ = v_isSharedCheck_4306_;
goto v_resetjp_4300_;
}
else
{
lean_inc(v_a_4299_);
lean_dec(v___x_4290_);
v___x_4301_ = lean_box(0);
v_isShared_4302_ = v_isSharedCheck_4306_;
goto v_resetjp_4300_;
}
v_resetjp_4300_:
{
lean_object* v___x_4304_; 
if (v_isShared_4302_ == 0)
{
v___x_4304_ = v___x_4301_;
goto v_reusejp_4303_;
}
else
{
lean_object* v_reuseFailAlloc_4305_; 
v_reuseFailAlloc_4305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4305_, 0, v_a_4299_);
v___x_4304_ = v_reuseFailAlloc_4305_;
goto v_reusejp_4303_;
}
v_reusejp_4303_:
{
return v___x_4304_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg___boxed(lean_object* v_type_4307_, lean_object* v_maxFVars_x3f_4308_, lean_object* v_k_4309_, lean_object* v_cleanupAnnotations_4310_, lean_object* v_whnfType_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_, lean_object* v___y_4315_, lean_object* v___y_4316_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_4317_; uint8_t v_whnfType_boxed_4318_; lean_object* v_res_4319_; 
v_cleanupAnnotations_boxed_4317_ = lean_unbox(v_cleanupAnnotations_4310_);
v_whnfType_boxed_4318_ = lean_unbox(v_whnfType_4311_);
v_res_4319_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(v_type_4307_, v_maxFVars_x3f_4308_, v_k_4309_, v_cleanupAnnotations_boxed_4317_, v_whnfType_boxed_4318_, v___y_4312_, v___y_4313_, v___y_4314_, v___y_4315_);
lean_dec(v___y_4315_);
lean_dec_ref(v___y_4314_);
lean_dec(v___y_4313_);
lean_dec_ref(v___y_4312_);
return v_res_4319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1(lean_object* v_00_u03b1_4320_, lean_object* v_type_4321_, lean_object* v_maxFVars_x3f_4322_, lean_object* v_k_4323_, uint8_t v_cleanupAnnotations_4324_, uint8_t v_whnfType_4325_, lean_object* v___y_4326_, lean_object* v___y_4327_, lean_object* v___y_4328_, lean_object* v___y_4329_){
_start:
{
lean_object* v___x_4331_; 
v___x_4331_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(v_type_4321_, v_maxFVars_x3f_4322_, v_k_4323_, v_cleanupAnnotations_4324_, v_whnfType_4325_, v___y_4326_, v___y_4327_, v___y_4328_, v___y_4329_);
return v___x_4331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___boxed(lean_object* v_00_u03b1_4332_, lean_object* v_type_4333_, lean_object* v_maxFVars_x3f_4334_, lean_object* v_k_4335_, lean_object* v_cleanupAnnotations_4336_, lean_object* v_whnfType_4337_, lean_object* v___y_4338_, lean_object* v___y_4339_, lean_object* v___y_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_4343_; uint8_t v_whnfType_boxed_4344_; lean_object* v_res_4345_; 
v_cleanupAnnotations_boxed_4343_ = lean_unbox(v_cleanupAnnotations_4336_);
v_whnfType_boxed_4344_ = lean_unbox(v_whnfType_4337_);
v_res_4345_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1(v_00_u03b1_4332_, v_type_4333_, v_maxFVars_x3f_4334_, v_k_4335_, v_cleanupAnnotations_boxed_4343_, v_whnfType_boxed_4344_, v___y_4338_, v___y_4339_, v___y_4340_, v___y_4341_);
lean_dec(v___y_4341_);
lean_dec_ref(v___y_4340_);
lean_dec(v___y_4339_);
lean_dec_ref(v___y_4338_);
return v_res_4345_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__2(void){
_start:
{
lean_object* v___x_4348_; lean_object* v___x_4349_; lean_object* v___x_4350_; lean_object* v___x_4351_; lean_object* v___x_4352_; lean_object* v___x_4353_; 
v___x_4348_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__1));
v___x_4349_ = lean_unsigned_to_nat(6u);
v___x_4350_ = lean_unsigned_to_nat(329u);
v___x_4351_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__0));
v___x_4352_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4353_ = l_mkPanicMessageWithDecl(v___x_4352_, v___x_4351_, v___x_4350_, v___x_4349_, v___x_4348_);
return v___x_4353_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4357_; lean_object* v___x_4358_; lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; lean_object* v___x_4362_; 
v___x_4357_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__0));
v___x_4358_ = lean_unsigned_to_nat(8u);
v___x_4359_ = lean_unsigned_to_nat(322u);
v___x_4360_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__0));
v___x_4361_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4362_ = l_mkPanicMessageWithDecl(v___x_4361_, v___x_4360_, v___x_4359_, v___x_4358_, v___x_4357_);
return v___x_4362_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4364_; lean_object* v___x_4365_; lean_object* v___x_4366_; lean_object* v___x_4367_; lean_object* v___x_4368_; lean_object* v___x_4369_; 
v___x_4364_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__2));
v___x_4365_ = lean_unsigned_to_nat(8u);
v___x_4366_ = lean_unsigned_to_nat(325u);
v___x_4367_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__0));
v___x_4368_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4369_ = l_mkPanicMessageWithDecl(v___x_4368_, v___x_4367_, v___x_4366_, v___x_4365_, v___x_4364_);
return v___x_4369_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__5(void){
_start:
{
lean_object* v___x_4371_; lean_object* v___x_4372_; lean_object* v___x_4373_; lean_object* v___x_4374_; lean_object* v___x_4375_; lean_object* v___x_4376_; 
v___x_4371_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__4));
v___x_4372_ = lean_unsigned_to_nat(8u);
v___x_4373_ = lean_unsigned_to_nat(324u);
v___x_4374_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__0));
v___x_4375_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4376_ = l_mkPanicMessageWithDecl(v___x_4375_, v___x_4374_, v___x_4373_, v___x_4372_, v___x_4371_);
return v___x_4376_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0(lean_object* v___x_4377_, lean_object* v___x_4378_, lean_object* v_xs_4379_, lean_object* v_val_4380_, lean_object* v_i_4381_, lean_object* v_perm_4382_, lean_object* v_k_4383_, lean_object* v_xs_x27_4384_, lean_object* v_type_4385_, lean_object* v___y_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_){
_start:
{
lean_object* v___x_4391_; uint8_t v___x_4392_; 
v___x_4391_ = lean_array_get_size(v_xs_x27_4384_);
v___x_4392_ = lean_nat_dec_eq(v___x_4391_, v___x_4377_);
if (v___x_4392_ == 0)
{
lean_object* v___x_4393_; lean_object* v___x_4394_; 
lean_dec_ref(v_type_4385_);
lean_dec_ref(v_k_4383_);
lean_dec_ref(v_perm_4382_);
lean_dec_ref(v_xs_4379_);
v___x_4393_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__1, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__1);
v___x_4394_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v___x_4393_, v___y_4386_, v___y_4387_, v___y_4388_, v___y_4389_);
return v___x_4394_;
}
else
{
lean_object* v___x_4395_; lean_object* v_x_4396_; lean_object* v___x_4397_; 
v___x_4395_ = lean_unsigned_to_nat(0u);
v_x_4396_ = lean_array_get_borrowed(v___x_4378_, v_xs_x27_4384_, v___x_4395_);
lean_inc(v_x_4396_);
v___x_4397_ = lean_infer_type(v_x_4396_, v___y_4386_, v___y_4387_, v___y_4388_, v___y_4389_);
if (lean_ptr_tag(v___x_4397_) == 0)
{
lean_object* v_a_4398_; uint8_t v___x_4399_; 
v_a_4398_ = lean_ctor_get(v___x_4397_, 0);
lean_inc(v_a_4398_);
lean_dec_ref_known(v___x_4397_, 1);
v___x_4399_ = l_Lean_Expr_hasLooseBVars(v_a_4398_);
lean_dec(v_a_4398_);
if (v___x_4399_ == 0)
{
lean_object* v___x_4400_; uint8_t v___x_4401_; 
v___x_4400_ = lean_array_get_size(v_xs_4379_);
v___x_4401_ = lean_nat_dec_lt(v_val_4380_, v___x_4400_);
if (v___x_4401_ == 0)
{
lean_object* v___x_4402_; lean_object* v___x_4403_; 
lean_dec_ref(v_type_4385_);
lean_dec_ref(v_k_4383_);
lean_dec_ref(v_perm_4382_);
lean_dec_ref(v_xs_4379_);
v___x_4402_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__3, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__3);
v___x_4403_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v___x_4402_, v___y_4386_, v___y_4387_, v___y_4388_, v___y_4389_);
return v___x_4403_;
}
else
{
lean_object* v___x_4404_; lean_object* v___x_4405_; lean_object* v___x_4406_; 
v___x_4404_ = lean_nat_add(v_i_4381_, v___x_4377_);
lean_inc(v_x_4396_);
v___x_4405_ = lean_array_set(v_xs_4379_, v_val_4380_, v_x_4396_);
v___x_4406_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(v_perm_4382_, v_k_4383_, v___x_4404_, v_type_4385_, v___x_4405_, v___y_4386_, v___y_4387_, v___y_4388_, v___y_4389_);
return v___x_4406_;
}
}
else
{
lean_object* v___x_4407_; lean_object* v___x_4408_; 
lean_dec_ref(v_type_4385_);
lean_dec_ref(v_k_4383_);
lean_dec_ref(v_perm_4382_);
lean_dec_ref(v_xs_4379_);
v___x_4407_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__5, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__5);
v___x_4408_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v___x_4407_, v___y_4386_, v___y_4387_, v___y_4388_, v___y_4389_);
return v___x_4408_;
}
}
else
{
lean_object* v_a_4409_; lean_object* v___x_4411_; uint8_t v_isShared_4412_; uint8_t v_isSharedCheck_4416_; 
lean_dec_ref(v_type_4385_);
lean_dec_ref(v_k_4383_);
lean_dec_ref(v_perm_4382_);
lean_dec_ref(v_xs_4379_);
v_a_4409_ = lean_ctor_get(v___x_4397_, 0);
v_isSharedCheck_4416_ = !lean_is_exclusive(v___x_4397_);
if (v_isSharedCheck_4416_ == 0)
{
v___x_4411_ = v___x_4397_;
v_isShared_4412_ = v_isSharedCheck_4416_;
goto v_resetjp_4410_;
}
else
{
lean_inc(v_a_4409_);
lean_dec(v___x_4397_);
v___x_4411_ = lean_box(0);
v_isShared_4412_ = v_isSharedCheck_4416_;
goto v_resetjp_4410_;
}
v_resetjp_4410_:
{
lean_object* v___x_4414_; 
if (v_isShared_4412_ == 0)
{
v___x_4414_ = v___x_4411_;
goto v_reusejp_4413_;
}
else
{
lean_object* v_reuseFailAlloc_4415_; 
v_reuseFailAlloc_4415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4415_, 0, v_a_4409_);
v___x_4414_ = v_reuseFailAlloc_4415_;
goto v_reusejp_4413_;
}
v_reusejp_4413_:
{
return v___x_4414_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___boxed(lean_object* v___x_4417_, lean_object* v___x_4418_, lean_object* v_xs_4419_, lean_object* v_val_4420_, lean_object* v_i_4421_, lean_object* v_perm_4422_, lean_object* v_k_4423_, lean_object* v_xs_x27_4424_, lean_object* v_type_4425_, lean_object* v___y_4426_, lean_object* v___y_4427_, lean_object* v___y_4428_, lean_object* v___y_4429_, lean_object* v___y_4430_){
_start:
{
lean_object* v_res_4431_; 
v_res_4431_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0(v___x_4417_, v___x_4418_, v_xs_4419_, v_val_4420_, v_i_4421_, v_perm_4422_, v_k_4423_, v_xs_x27_4424_, v_type_4425_, v___y_4426_, v___y_4427_, v___y_4428_, v___y_4429_);
lean_dec(v___y_4429_);
lean_dec_ref(v___y_4428_);
lean_dec(v___y_4427_);
lean_dec_ref(v___y_4426_);
lean_dec_ref(v_xs_x27_4424_);
lean_dec(v_i_4421_);
lean_dec(v_val_4420_);
lean_dec_ref(v___x_4418_);
lean_dec(v___x_4417_);
return v_res_4431_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(lean_object* v_perm_4432_, lean_object* v_k_4433_, lean_object* v_i_4434_, lean_object* v_type_4435_, lean_object* v_xs_4436_, lean_object* v_a_4437_, lean_object* v_a_4438_, lean_object* v_a_4439_, lean_object* v_a_4440_){
_start:
{
lean_object* v___x_4442_; uint8_t v___x_4443_; 
v___x_4442_ = lean_array_get_size(v_perm_4432_);
v___x_4443_ = lean_nat_dec_lt(v_i_4434_, v___x_4442_);
if (v___x_4443_ == 0)
{
lean_object* v___x_4444_; 
lean_dec_ref(v_type_4435_);
lean_dec(v_i_4434_);
lean_dec_ref(v_perm_4432_);
lean_inc(v_a_4440_);
lean_inc_ref(v_a_4439_);
lean_inc(v_a_4438_);
lean_inc_ref(v_a_4437_);
v___x_4444_ = lean_apply_6(v_k_4433_, v_xs_4436_, v_a_4437_, v_a_4438_, v_a_4439_, v_a_4440_, lean_box(0));
return v___x_4444_;
}
else
{
lean_object* v___x_4445_; 
v___x_4445_ = lean_array_fget_borrowed(v_perm_4432_, v_i_4434_);
if (!lean_is_scalar(v___x_4445_))
{
lean_object* v_val_4463_; lean_object* v___x_4464_; lean_object* v___x_4465_; lean_object* v___f_4466_; lean_object* v___x_4467_; uint8_t v___x_4468_; lean_object* v___x_4469_; 
v_val_4463_ = lean_ctor_get(v___x_4445_, 0);
lean_inc(v_val_4463_);
v___x_4464_ = l_Lean_instInhabitedExpr;
v___x_4465_ = lean_unsigned_to_nat(1u);
v___f_4466_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___boxed), 14, 7);
lean_closure_set(v___f_4466_, 0, v___x_4465_);
lean_closure_set(v___f_4466_, 1, v___x_4464_);
lean_closure_set(v___f_4466_, 2, v_xs_4436_);
lean_closure_set(v___f_4466_, 3, v_val_4463_);
lean_closure_set(v___f_4466_, 4, v_i_4434_);
lean_closure_set(v___f_4466_, 5, v_perm_4432_);
lean_closure_set(v___f_4466_, 6, v_k_4433_);
v___x_4467_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__3));
v___x_4468_ = 0;
v___x_4469_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(v_type_4435_, v___x_4467_, v___f_4466_, v___x_4443_, v___x_4468_, v_a_4437_, v_a_4438_, v_a_4439_, v_a_4440_);
return v___x_4469_;
}
else
{
lean_object* v___x_4446_; 
v___x_4446_ = lean_whnf(v_type_4435_, v_a_4437_, v_a_4438_, v_a_4439_, v_a_4440_);
if (lean_ptr_tag(v___x_4446_) == 0)
{
lean_object* v_a_4447_; uint8_t v___x_4448_; 
v_a_4447_ = lean_ctor_get(v___x_4446_, 0);
lean_inc(v_a_4447_);
lean_dec_ref_known(v___x_4446_, 1);
v___x_4448_ = l_Lean_Expr_isForall(v_a_4447_);
if (v___x_4448_ == 0)
{
lean_object* v___x_4449_; lean_object* v___x_4450_; 
lean_dec(v_a_4447_);
lean_dec_ref(v_xs_4436_);
lean_dec(v_i_4434_);
lean_dec_ref(v_k_4433_);
lean_dec_ref(v_perm_4432_);
v___x_4449_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__2, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__2);
v___x_4450_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v___x_4449_, v_a_4437_, v_a_4438_, v_a_4439_, v_a_4440_);
return v___x_4450_;
}
else
{
lean_object* v___x_4451_; lean_object* v___x_4452_; lean_object* v___x_4453_; 
v___x_4451_ = lean_unsigned_to_nat(1u);
v___x_4452_ = lean_nat_add(v_i_4434_, v___x_4451_);
lean_dec(v_i_4434_);
v___x_4453_ = l_Lean_Expr_bindingBody_x21(v_a_4447_);
lean_dec(v_a_4447_);
v_i_4434_ = v___x_4452_;
v_type_4435_ = v___x_4453_;
goto _start;
}
}
else
{
lean_object* v_a_4455_; lean_object* v___x_4457_; uint8_t v_isShared_4458_; uint8_t v_isSharedCheck_4462_; 
lean_dec_ref(v_xs_4436_);
lean_dec(v_i_4434_);
lean_dec_ref(v_k_4433_);
lean_dec_ref(v_perm_4432_);
v_a_4455_ = lean_ctor_get(v___x_4446_, 0);
v_isSharedCheck_4462_ = !lean_is_exclusive(v___x_4446_);
if (v_isSharedCheck_4462_ == 0)
{
v___x_4457_ = v___x_4446_;
v_isShared_4458_ = v_isSharedCheck_4462_;
goto v_resetjp_4456_;
}
else
{
lean_inc(v_a_4455_);
lean_dec(v___x_4446_);
v___x_4457_ = lean_box(0);
v_isShared_4458_ = v_isSharedCheck_4462_;
goto v_resetjp_4456_;
}
v_resetjp_4456_:
{
lean_object* v___x_4460_; 
if (v_isShared_4458_ == 0)
{
v___x_4460_ = v___x_4457_;
goto v_reusejp_4459_;
}
else
{
lean_object* v_reuseFailAlloc_4461_; 
v_reuseFailAlloc_4461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4461_, 0, v_a_4455_);
v___x_4460_ = v_reuseFailAlloc_4461_;
goto v_reusejp_4459_;
}
v_reusejp_4459_:
{
return v___x_4460_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___boxed(lean_object* v_perm_4470_, lean_object* v_k_4471_, lean_object* v_i_4472_, lean_object* v_type_4473_, lean_object* v_xs_4474_, lean_object* v_a_4475_, lean_object* v_a_4476_, lean_object* v_a_4477_, lean_object* v_a_4478_, lean_object* v_a_4479_){
_start:
{
lean_object* v_res_4480_; 
v_res_4480_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(v_perm_4470_, v_k_4471_, v_i_4472_, v_type_4473_, v_xs_4474_, v_a_4475_, v_a_4476_, v_a_4477_, v_a_4478_);
lean_dec(v_a_4478_);
lean_dec_ref(v_a_4477_);
lean_dec(v_a_4476_);
lean_dec_ref(v_a_4475_);
return v_res_4480_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go(lean_object* v_00_u03b1_4481_, lean_object* v_perm_4482_, lean_object* v_k_4483_, lean_object* v_i_4484_, lean_object* v_type_4485_, lean_object* v_xs_4486_, lean_object* v_a_4487_, lean_object* v_a_4488_, lean_object* v_a_4489_, lean_object* v_a_4490_){
_start:
{
lean_object* v___x_4492_; 
v___x_4492_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(v_perm_4482_, v_k_4483_, v_i_4484_, v_type_4485_, v_xs_4486_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_);
return v___x_4492_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___boxed(lean_object* v_00_u03b1_4493_, lean_object* v_perm_4494_, lean_object* v_k_4495_, lean_object* v_i_4496_, lean_object* v_type_4497_, lean_object* v_xs_4498_, lean_object* v_a_4499_, lean_object* v_a_4500_, lean_object* v_a_4501_, lean_object* v_a_4502_, lean_object* v_a_4503_){
_start:
{
lean_object* v_res_4504_; 
v_res_4504_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go(v_00_u03b1_4493_, v_perm_4494_, v_k_4495_, v_i_4496_, v_type_4497_, v_xs_4498_, v_a_4499_, v_a_4500_, v_a_4501_, v_a_4502_);
lean_dec(v_a_4502_);
lean_dec_ref(v_a_4501_);
lean_dec(v_a_4500_);
lean_dec_ref(v_a_4499_);
return v_res_4504_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__0(void){
_start:
{
lean_object* v___x_4505_; lean_object* v___x_4506_; 
v___x_4505_ = lean_unsigned_to_nat(0u);
v___x_4506_ = l_Lean_Level_ofNat(v___x_4505_);
return v___x_4506_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__1(void){
_start:
{
lean_object* v___x_4507_; lean_object* v___x_4508_; 
v___x_4507_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__0, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__0_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__0);
v___x_4508_ = l_Lean_mkSort(v___x_4507_);
return v___x_4508_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg(lean_object* v_perm_4509_, lean_object* v_type_4510_, lean_object* v_k_4511_, lean_object* v_a_4512_, lean_object* v_a_4513_, lean_object* v_a_4514_, lean_object* v_a_4515_){
_start:
{
lean_object* v___x_4517_; lean_object* v___x_4518_; lean_object* v___x_4519_; lean_object* v___x_4520_; lean_object* v___x_4521_; 
v___x_4517_ = lean_unsigned_to_nat(0u);
v___x_4518_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_4509_);
v___x_4519_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__1, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__1);
v___x_4520_ = lean_mk_array(v___x_4518_, v___x_4519_);
v___x_4521_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(v_perm_4509_, v_k_4511_, v___x_4517_, v_type_4510_, v___x_4520_, v_a_4512_, v_a_4513_, v_a_4514_, v_a_4515_);
return v___x_4521_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___boxed(lean_object* v_perm_4522_, lean_object* v_type_4523_, lean_object* v_k_4524_, lean_object* v_a_4525_, lean_object* v_a_4526_, lean_object* v_a_4527_, lean_object* v_a_4528_, lean_object* v_a_4529_){
_start:
{
lean_object* v_res_4530_; 
v_res_4530_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg(v_perm_4522_, v_type_4523_, v_k_4524_, v_a_4525_, v_a_4526_, v_a_4527_, v_a_4528_);
lean_dec(v_a_4528_);
lean_dec_ref(v_a_4527_);
lean_dec(v_a_4526_);
lean_dec_ref(v_a_4525_);
return v_res_4530_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl(lean_object* v_00_u03b1_4531_, lean_object* v_perm_4532_, lean_object* v_type_4533_, lean_object* v_k_4534_, lean_object* v_a_4535_, lean_object* v_a_4536_, lean_object* v_a_4537_, lean_object* v_a_4538_){
_start:
{
lean_object* v___x_4540_; 
v___x_4540_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg(v_perm_4532_, v_type_4533_, v_k_4534_, v_a_4535_, v_a_4536_, v_a_4537_, v_a_4538_);
return v___x_4540_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___boxed(lean_object* v_00_u03b1_4541_, lean_object* v_perm_4542_, lean_object* v_type_4543_, lean_object* v_k_4544_, lean_object* v_a_4545_, lean_object* v_a_4546_, lean_object* v_a_4547_, lean_object* v_a_4548_, lean_object* v_a_4549_){
_start:
{
lean_object* v_res_4550_; 
v_res_4550_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl(v_00_u03b1_4541_, v_perm_4542_, v_type_4543_, v_k_4544_, v_a_4545_, v_a_4546_, v_a_4547_, v_a_4548_);
lean_dec(v_a_4548_);
lean_dec_ref(v_a_4547_);
lean_dec(v_a_4546_);
lean_dec_ref(v_a_4545_);
return v_res_4550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__0(lean_object* v_k_4551_, lean_object* v_runInBase_4552_, lean_object* v_b_4553_, lean_object* v___y_4554_, lean_object* v___y_4555_, lean_object* v___y_4556_, lean_object* v___y_4557_){
_start:
{
lean_object* v___x_4559_; lean_object* v___x_4560_; 
v___x_4559_ = lean_apply_1(v_k_4551_, v_b_4553_);
lean_inc(v___y_4557_);
lean_inc_ref(v___y_4556_);
lean_inc(v___y_4555_);
lean_inc_ref(v___y_4554_);
v___x_4560_ = lean_apply_7(v_runInBase_4552_, lean_box(0), v___x_4559_, v___y_4554_, v___y_4555_, v___y_4556_, v___y_4557_, lean_box(0));
return v___x_4560_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__0___boxed(lean_object* v_k_4561_, lean_object* v_runInBase_4562_, lean_object* v_b_4563_, lean_object* v___y_4564_, lean_object* v___y_4565_, lean_object* v___y_4566_, lean_object* v___y_4567_, lean_object* v___y_4568_){
_start:
{
lean_object* v_res_4569_; 
v_res_4569_ = l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__0(v_k_4561_, v_runInBase_4562_, v_b_4563_, v___y_4564_, v___y_4565_, v___y_4566_, v___y_4567_);
lean_dec(v___y_4567_);
lean_dec_ref(v___y_4566_);
lean_dec(v___y_4565_);
lean_dec_ref(v___y_4564_);
return v_res_4569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__1(lean_object* v_k_4570_, lean_object* v_perm_4571_, lean_object* v_type_4572_, lean_object* v_runInBase_4573_, lean_object* v___y_4574_, lean_object* v___y_4575_, lean_object* v___y_4576_, lean_object* v___y_4577_){
_start:
{
lean_object* v___f_4579_; lean_object* v___x_4580_; 
v___f_4579_ = lean_alloc_closure((void*)(l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_4579_, 0, v_k_4570_);
lean_closure_set(v___f_4579_, 1, v_runInBase_4573_);
v___x_4580_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg(v_perm_4571_, v_type_4572_, v___f_4579_, v___y_4574_, v___y_4575_, v___y_4576_, v___y_4577_);
return v___x_4580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__1___boxed(lean_object* v_k_4581_, lean_object* v_perm_4582_, lean_object* v_type_4583_, lean_object* v_runInBase_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_, lean_object* v___y_4587_, lean_object* v___y_4588_, lean_object* v___y_4589_){
_start:
{
lean_object* v_res_4590_; 
v_res_4590_ = l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__1(v_k_4581_, v_perm_4582_, v_type_4583_, v_runInBase_4584_, v___y_4585_, v___y_4586_, v___y_4587_, v___y_4588_);
lean_dec(v___y_4588_);
lean_dec_ref(v___y_4587_);
lean_dec(v___y_4586_);
lean_dec_ref(v___y_4585_);
return v_res_4590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg(lean_object* v_inst_4591_, lean_object* v_inst_4592_, lean_object* v_perm_4593_, lean_object* v_type_4594_, lean_object* v_k_4595_){
_start:
{
lean_object* v_toBind_4596_; lean_object* v_liftWith_4597_; lean_object* v_restoreM_4598_; lean_object* v___f_4599_; lean_object* v___x_4600_; lean_object* v___x_4601_; lean_object* v___x_4602_; 
v_toBind_4596_ = lean_ctor_get(v_inst_4592_, 1);
lean_inc(v_toBind_4596_);
lean_dec_ref(v_inst_4592_);
v_liftWith_4597_ = lean_ctor_get(v_inst_4591_, 0);
lean_inc(v_liftWith_4597_);
v_restoreM_4598_ = lean_ctor_get(v_inst_4591_, 1);
lean_inc(v_restoreM_4598_);
lean_dec_ref(v_inst_4591_);
v___f_4599_ = lean_alloc_closure((void*)(l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__1___boxed), 9, 3);
lean_closure_set(v___f_4599_, 0, v_k_4595_);
lean_closure_set(v___f_4599_, 1, v_perm_4593_);
lean_closure_set(v___f_4599_, 2, v_type_4594_);
v___x_4600_ = lean_apply_2(v_liftWith_4597_, lean_box(0), v___f_4599_);
v___x_4601_ = lean_apply_1(v_restoreM_4598_, lean_box(0));
v___x_4602_ = lean_apply_4(v_toBind_4596_, lean_box(0), lean_box(0), v___x_4600_, v___x_4601_);
return v___x_4602_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope(lean_object* v_n_4603_, lean_object* v_00_u03b1_4604_, lean_object* v_inst_4605_, lean_object* v_inst_4606_, lean_object* v_perm_4607_, lean_object* v_type_4608_, lean_object* v_k_4609_){
_start:
{
lean_object* v___x_4610_; 
v___x_4610_ = l_Lean_Elab_FixedParamPerm_forallTelescope___redArg(v_inst_4605_, v_inst_4606_, v_perm_4607_, v_type_4608_, v_k_4609_);
return v___x_4610_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(lean_object* v_msg_4611_, lean_object* v___y_4612_, lean_object* v___y_4613_, lean_object* v___y_4614_, lean_object* v___y_4615_){
_start:
{
lean_object* v___f_4617_; lean_object* v___x_396__overap_4618_; lean_object* v___x_4619_; 
v___f_4617_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_396__overap_4618_ = lean_panic_fn_borrowed(v___f_4617_, v_msg_4611_);
lean_inc(v___y_4615_);
lean_inc_ref(v___y_4614_);
lean_inc(v___y_4613_);
lean_inc_ref(v___y_4612_);
v___x_4619_ = lean_apply_5(v___x_396__overap_4618_, v___y_4612_, v___y_4613_, v___y_4614_, v___y_4615_, lean_box(0));
return v___x_4619_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0___boxed(lean_object* v_msg_4620_, lean_object* v___y_4621_, lean_object* v___y_4622_, lean_object* v___y_4623_, lean_object* v___y_4624_, lean_object* v___y_4625_){
_start:
{
lean_object* v_res_4626_; 
v_res_4626_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v_msg_4620_, v___y_4621_, v___y_4622_, v___y_4623_, v___y_4624_);
lean_dec(v___y_4624_);
lean_dec_ref(v___y_4623_);
lean_dec(v___y_4622_);
lean_dec_ref(v___y_4621_);
return v_res_4626_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4629_; lean_object* v___x_4630_; lean_object* v___x_4631_; lean_object* v___x_4632_; lean_object* v___x_4633_; lean_object* v___x_4634_; 
v___x_4629_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__1));
v___x_4630_ = lean_unsigned_to_nat(10u);
v___x_4631_ = lean_unsigned_to_nat(353u);
v___x_4632_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__0));
v___x_4633_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4634_ = l_mkPanicMessageWithDecl(v___x_4633_, v___x_4632_, v___x_4631_, v___x_4630_, v___x_4629_);
return v___x_4634_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___boxed(lean_object* v___x_4635_, lean_object* v_xs_4636_, lean_object* v_tail_4637_, lean_object* v_ys_4638_, lean_object* v_type_4639_, lean_object* v___y_4640_, lean_object* v___y_4641_, lean_object* v___y_4642_, lean_object* v___y_4643_, lean_object* v___y_4644_){
_start:
{
lean_object* v_res_4645_; 
v_res_4645_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0(v___x_4635_, v_xs_4636_, v_tail_4637_, v_ys_4638_, v_type_4639_, v___y_4640_, v___y_4641_, v___y_4642_, v___y_4643_);
lean_dec(v___y_4643_);
lean_dec_ref(v___y_4642_);
lean_dec(v___y_4641_);
lean_dec_ref(v___y_4640_);
lean_dec_ref(v_ys_4638_);
lean_dec(v___x_4635_);
return v_res_4645_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___closed__0(void){
_start:
{
lean_object* v___x_4646_; lean_object* v___x_4647_; lean_object* v___x_4648_; lean_object* v___x_4649_; lean_object* v___x_4650_; lean_object* v___x_4651_; 
v___x_4646_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__2));
v___x_4647_ = lean_unsigned_to_nat(8u);
v___x_4648_ = lean_unsigned_to_nat(349u);
v___x_4649_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__0));
v___x_4650_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4651_ = l_mkPanicMessageWithDecl(v___x_4650_, v___x_4649_, v___x_4648_, v___x_4647_, v___x_4646_);
return v___x_4651_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go(lean_object* v_xs_4652_, lean_object* v_x_4653_, lean_object* v_x_4654_, lean_object* v_a_4655_, lean_object* v_a_4656_, lean_object* v_a_4657_, lean_object* v_a_4658_){
_start:
{
if (!lean_is_scalar(v_x_4653_))
{
lean_object* v_head_4661_; 
v_head_4661_ = lean_ctor_get(v_x_4653_, 0);
if (!lean_is_scalar(v_head_4661_))
{
lean_object* v_tail_4668_; lean_object* v_val_4669_; lean_object* v___x_4670_; uint8_t v___x_4671_; 
lean_inc_ref(v_head_4661_);
v_tail_4668_ = lean_ctor_get(v_x_4653_, 1);
lean_inc(v_tail_4668_);
lean_dec_ref_known(v_x_4653_, 2);
v_val_4669_ = lean_ctor_get(v_head_4661_, 0);
lean_inc(v_val_4669_);
lean_dec_ref_known(v_head_4661_, 1);
v___x_4670_ = lean_array_get_size(v_xs_4652_);
v___x_4671_ = lean_nat_dec_lt(v_val_4669_, v___x_4670_);
if (v___x_4671_ == 0)
{
lean_object* v___x_4672_; lean_object* v___x_4673_; 
lean_dec(v_val_4669_);
lean_dec(v_tail_4668_);
lean_dec_ref(v_x_4654_);
lean_dec_ref(v_xs_4652_);
v___x_4672_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___closed__0, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___closed__0_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___closed__0);
v___x_4673_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4672_, v_a_4655_, v_a_4656_, v_a_4657_, v_a_4658_);
return v___x_4673_;
}
else
{
lean_object* v___x_4674_; lean_object* v___x_4675_; lean_object* v___x_4676_; lean_object* v___x_4677_; lean_object* v___x_4678_; lean_object* v___x_4679_; 
v___x_4674_ = l_Lean_instInhabitedExpr;
v___x_4675_ = lean_array_get_borrowed(v___x_4674_, v_xs_4652_, v_val_4669_);
lean_dec(v_val_4669_);
v___x_4676_ = lean_unsigned_to_nat(1u);
v___x_4677_ = lean_mk_empty_array_with_capacity(v___x_4676_);
lean_inc(v___x_4675_);
v___x_4678_ = lean_array_push(v___x_4677_, v___x_4675_);
v___x_4679_ = l_Lean_Meta_instantiateForall(v_x_4654_, v___x_4678_, v_a_4655_, v_a_4656_, v_a_4657_, v_a_4658_);
lean_dec_ref(v___x_4678_);
if (lean_ptr_tag(v___x_4679_) == 0)
{
lean_object* v_a_4680_; 
v_a_4680_ = lean_ctor_get(v___x_4679_, 0);
lean_inc(v_a_4680_);
lean_dec_ref_known(v___x_4679_, 1);
v_x_4653_ = v_tail_4668_;
v_x_4654_ = v_a_4680_;
goto _start;
}
else
{
lean_dec(v_tail_4668_);
lean_dec_ref(v_xs_4652_);
return v___x_4679_;
}
}
}
else
{
lean_object* v_tail_4662_; lean_object* v___x_4663_; lean_object* v___f_4664_; lean_object* v___x_4665_; uint8_t v___x_4666_; lean_object* v___x_4667_; 
v_tail_4662_ = lean_ctor_get(v_x_4653_, 1);
lean_inc(v_tail_4662_);
lean_dec_ref_known(v_x_4653_, 2);
v___x_4663_ = lean_unsigned_to_nat(1u);
v___f_4664_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___boxed), 10, 3);
lean_closure_set(v___f_4664_, 0, v___x_4663_);
lean_closure_set(v___f_4664_, 1, v_xs_4652_);
lean_closure_set(v___f_4664_, 2, v_tail_4662_);
v___x_4665_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__3));
v___x_4666_ = 0;
v___x_4667_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(v_x_4654_, v___x_4665_, v___f_4664_, v___x_4666_, v___x_4666_, v_a_4655_, v_a_4656_, v_a_4657_, v_a_4658_);
return v___x_4667_;
}
}
else
{
lean_object* v___x_4660_; 
lean_dec_ref(v_xs_4652_);
v___x_4660_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4660_, 0, v_x_4654_);
return v___x_4660_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0(lean_object* v___x_4682_, lean_object* v_xs_4683_, lean_object* v_tail_4684_, lean_object* v_ys_4685_, lean_object* v_type_4686_, lean_object* v___y_4687_, lean_object* v___y_4688_, lean_object* v___y_4689_, lean_object* v___y_4690_){
_start:
{
lean_object* v___x_4692_; uint8_t v___x_4693_; 
v___x_4692_ = lean_array_get_size(v_ys_4685_);
v___x_4693_ = lean_nat_dec_eq(v___x_4692_, v___x_4682_);
if (v___x_4693_ == 0)
{
lean_object* v___x_4694_; lean_object* v___x_4695_; 
lean_dec_ref(v_type_4686_);
lean_dec(v_tail_4684_);
lean_dec_ref(v_xs_4683_);
v___x_4694_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__2, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__2);
v___x_4695_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4694_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_);
return v___x_4695_;
}
else
{
lean_object* v___x_4696_; 
v___x_4696_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go(v_xs_4683_, v_tail_4684_, v_type_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_);
if (lean_ptr_tag(v___x_4696_) == 0)
{
lean_object* v_a_4697_; uint8_t v___x_4698_; uint8_t v___x_4699_; lean_object* v___x_4700_; 
v_a_4697_ = lean_ctor_get(v___x_4696_, 0);
lean_inc(v_a_4697_);
lean_dec_ref_known(v___x_4696_, 1);
v___x_4698_ = 0;
v___x_4699_ = 1;
v___x_4700_ = l_Lean_Meta_mkForallFVars(v_ys_4685_, v_a_4697_, v___x_4698_, v___x_4693_, v___x_4693_, v___x_4699_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_);
return v___x_4700_;
}
else
{
return v___x_4696_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___boxed(lean_object* v_xs_4701_, lean_object* v_x_4702_, lean_object* v_x_4703_, lean_object* v_a_4704_, lean_object* v_a_4705_, lean_object* v_a_4706_, lean_object* v_a_4707_, lean_object* v_a_4708_){
_start:
{
lean_object* v_res_4709_; 
v_res_4709_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go(v_xs_4701_, v_x_4702_, v_x_4703_, v_a_4704_, v_a_4705_, v_a_4706_, v_a_4707_);
lean_dec(v_a_4707_);
lean_dec_ref(v_a_4706_);
lean_dec(v_a_4705_);
lean_dec_ref(v_a_4704_);
return v_res_4709_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerm_instantiateForall___closed__2(void){
_start:
{
lean_object* v___x_4712_; lean_object* v___x_4713_; lean_object* v___x_4714_; lean_object* v___x_4715_; lean_object* v___x_4716_; lean_object* v___x_4717_; 
v___x_4712_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_instantiateForall___closed__1));
v___x_4713_ = lean_unsigned_to_nat(2u);
v___x_4714_ = lean_unsigned_to_nat(343u);
v___x_4715_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_instantiateForall___closed__0));
v___x_4716_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4717_ = l_mkPanicMessageWithDecl(v___x_4716_, v___x_4715_, v___x_4714_, v___x_4713_, v___x_4712_);
return v___x_4717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_instantiateForall(lean_object* v_perm_4718_, lean_object* v_type_u2080_4719_, lean_object* v_xs_4720_, lean_object* v_a_4721_, lean_object* v_a_4722_, lean_object* v_a_4723_, lean_object* v_a_4724_){
_start:
{
lean_object* v___x_4726_; lean_object* v___x_4727_; uint8_t v___x_4728_; 
v___x_4726_ = lean_array_get_size(v_xs_4720_);
v___x_4727_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_4718_);
v___x_4728_ = lean_nat_dec_eq(v___x_4726_, v___x_4727_);
lean_dec(v___x_4727_);
if (v___x_4728_ == 0)
{
lean_object* v___x_4729_; lean_object* v___x_4730_; 
lean_dec_ref(v_xs_4720_);
lean_dec_ref(v_type_u2080_4719_);
lean_dec_ref(v_perm_4718_);
v___x_4729_ = lean_obj_once(&l_Lean_Elab_FixedParamPerm_instantiateForall___closed__2, &l_Lean_Elab_FixedParamPerm_instantiateForall___closed__2_once, _init_l_Lean_Elab_FixedParamPerm_instantiateForall___closed__2);
v___x_4730_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4729_, v_a_4721_, v_a_4722_, v_a_4723_, v_a_4724_);
return v___x_4730_;
}
else
{
lean_object* v_mask_4731_; lean_object* v___x_4732_; 
v_mask_4731_ = lean_array_to_list(v_perm_4718_);
v___x_4732_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go(v_xs_4720_, v_mask_4731_, v_type_u2080_4719_, v_a_4721_, v_a_4722_, v_a_4723_, v_a_4724_);
return v___x_4732_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_instantiateForall___boxed(lean_object* v_perm_4733_, lean_object* v_type_u2080_4734_, lean_object* v_xs_4735_, lean_object* v_a_4736_, lean_object* v_a_4737_, lean_object* v_a_4738_, lean_object* v_a_4739_, lean_object* v_a_4740_){
_start:
{
lean_object* v_res_4741_; 
v_res_4741_ = l_Lean_Elab_FixedParamPerm_instantiateForall(v_perm_4733_, v_type_u2080_4734_, v_xs_4735_, v_a_4736_, v_a_4737_, v_a_4738_, v_a_4739_);
lean_dec(v_a_4739_);
lean_dec_ref(v_a_4738_);
lean_dec(v_a_4737_);
lean_dec_ref(v_a_4736_);
return v_res_4741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg(lean_object* v_e_4742_, lean_object* v_maxFVars_4743_, lean_object* v_k_4744_, uint8_t v_cleanupAnnotations_4745_, lean_object* v___y_4746_, lean_object* v___y_4747_, lean_object* v___y_4748_, lean_object* v___y_4749_){
_start:
{
lean_object* v___f_4751_; uint8_t v___x_4752_; uint8_t v___x_4753_; lean_object* v___x_4754_; lean_object* v___x_4755_; 
v___f_4751_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_4751_, 0, v_k_4744_);
v___x_4752_ = 1;
v___x_4753_ = 0;
v___x_4754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4754_, 0, v_maxFVars_4743_);
v___x_4755_ = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_4742_, v___x_4752_, v___x_4753_, v___x_4752_, v___x_4753_, v___x_4754_, v___f_4751_, v_cleanupAnnotations_4745_, v___y_4746_, v___y_4747_, v___y_4748_, v___y_4749_);
lean_dec_ref_known(v___x_4754_, 1);
if (lean_ptr_tag(v___x_4755_) == 0)
{
lean_object* v_a_4756_; lean_object* v___x_4758_; uint8_t v_isShared_4759_; uint8_t v_isSharedCheck_4763_; 
v_a_4756_ = lean_ctor_get(v___x_4755_, 0);
v_isSharedCheck_4763_ = !lean_is_exclusive(v___x_4755_);
if (v_isSharedCheck_4763_ == 0)
{
v___x_4758_ = v___x_4755_;
v_isShared_4759_ = v_isSharedCheck_4763_;
goto v_resetjp_4757_;
}
else
{
lean_inc(v_a_4756_);
lean_dec(v___x_4755_);
v___x_4758_ = lean_box(0);
v_isShared_4759_ = v_isSharedCheck_4763_;
goto v_resetjp_4757_;
}
v_resetjp_4757_:
{
lean_object* v___x_4761_; 
if (v_isShared_4759_ == 0)
{
v___x_4761_ = v___x_4758_;
goto v_reusejp_4760_;
}
else
{
lean_object* v_reuseFailAlloc_4762_; 
v_reuseFailAlloc_4762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4762_, 0, v_a_4756_);
v___x_4761_ = v_reuseFailAlloc_4762_;
goto v_reusejp_4760_;
}
v_reusejp_4760_:
{
return v___x_4761_;
}
}
}
else
{
lean_object* v_a_4764_; lean_object* v___x_4766_; uint8_t v_isShared_4767_; uint8_t v_isSharedCheck_4771_; 
v_a_4764_ = lean_ctor_get(v___x_4755_, 0);
v_isSharedCheck_4771_ = !lean_is_exclusive(v___x_4755_);
if (v_isSharedCheck_4771_ == 0)
{
v___x_4766_ = v___x_4755_;
v_isShared_4767_ = v_isSharedCheck_4771_;
goto v_resetjp_4765_;
}
else
{
lean_inc(v_a_4764_);
lean_dec(v___x_4755_);
v___x_4766_ = lean_box(0);
v_isShared_4767_ = v_isSharedCheck_4771_;
goto v_resetjp_4765_;
}
v_resetjp_4765_:
{
lean_object* v___x_4769_; 
if (v_isShared_4767_ == 0)
{
v___x_4769_ = v___x_4766_;
goto v_reusejp_4768_;
}
else
{
lean_object* v_reuseFailAlloc_4770_; 
v_reuseFailAlloc_4770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4770_, 0, v_a_4764_);
v___x_4769_ = v_reuseFailAlloc_4770_;
goto v_reusejp_4768_;
}
v_reusejp_4768_:
{
return v___x_4769_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg___boxed(lean_object* v_e_4772_, lean_object* v_maxFVars_4773_, lean_object* v_k_4774_, lean_object* v_cleanupAnnotations_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_, lean_object* v___y_4779_, lean_object* v___y_4780_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_4781_; lean_object* v_res_4782_; 
v_cleanupAnnotations_boxed_4781_ = lean_unbox(v_cleanupAnnotations_4775_);
v_res_4782_ = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg(v_e_4772_, v_maxFVars_4773_, v_k_4774_, v_cleanupAnnotations_boxed_4781_, v___y_4776_, v___y_4777_, v___y_4778_, v___y_4779_);
lean_dec(v___y_4779_);
lean_dec_ref(v___y_4778_);
lean_dec(v___y_4777_);
lean_dec_ref(v___y_4776_);
return v_res_4782_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1(lean_object* v_00_u03b1_4783_, lean_object* v_e_4784_, lean_object* v_maxFVars_4785_, lean_object* v_k_4786_, uint8_t v_cleanupAnnotations_4787_, lean_object* v___y_4788_, lean_object* v___y_4789_, lean_object* v___y_4790_, lean_object* v___y_4791_){
_start:
{
lean_object* v___x_4793_; 
v___x_4793_ = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg(v_e_4784_, v_maxFVars_4785_, v_k_4786_, v_cleanupAnnotations_4787_, v___y_4788_, v___y_4789_, v___y_4790_, v___y_4791_);
return v___x_4793_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___boxed(lean_object* v_00_u03b1_4794_, lean_object* v_e_4795_, lean_object* v_maxFVars_4796_, lean_object* v_k_4797_, lean_object* v_cleanupAnnotations_4798_, lean_object* v___y_4799_, lean_object* v___y_4800_, lean_object* v___y_4801_, lean_object* v___y_4802_, lean_object* v___y_4803_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_4804_; lean_object* v_res_4805_; 
v_cleanupAnnotations_boxed_4804_ = lean_unbox(v_cleanupAnnotations_4798_);
v_res_4805_ = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1(v_00_u03b1_4794_, v_e_4795_, v_maxFVars_4796_, v_k_4797_, v_cleanupAnnotations_boxed_4804_, v___y_4799_, v___y_4800_, v___y_4801_, v___y_4802_);
lean_dec(v___y_4802_);
lean_dec_ref(v___y_4801_);
lean_dec(v___y_4800_);
lean_dec_ref(v___y_4799_);
return v_res_4805_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__0(lean_object* v_x_4806_){
_start:
{
if (!lean_is_scalar(v_x_4806_))
{
lean_object* v_head_4808_; 
v_head_4808_ = lean_ctor_get(v_x_4806_, 0);
if (!lean_is_scalar(v_head_4808_))
{
uint8_t v___x_4811_; 
v___x_4811_ = 0;
return v___x_4811_;
}
else
{
lean_object* v_tail_4809_; 
v_tail_4809_ = lean_ctor_get(v_x_4806_, 1);
v_x_4806_ = v_tail_4809_;
goto _start;
}
}
else
{
uint8_t v___x_4807_; 
v___x_4807_ = 1;
return v___x_4807_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__0___boxed(lean_object* v_x_4812_){
_start:
{
uint8_t v_res_4813_; lean_object* v_r_4814_; 
v_res_4813_ = l_List_all___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__0(v_x_4812_);
lean_dec(v_x_4812_);
v_r_4814_ = lean_box(v_res_4813_);
return v_r_4814_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4817_; lean_object* v___x_4818_; lean_object* v___x_4819_; lean_object* v___x_4820_; lean_object* v___x_4821_; lean_object* v___x_4822_; 
v___x_4817_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__1));
v___x_4818_ = lean_unsigned_to_nat(12u);
v___x_4819_ = lean_unsigned_to_nat(376u);
v___x_4820_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__0));
v___x_4821_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4822_ = l_mkPanicMessageWithDecl(v___x_4821_, v___x_4820_, v___x_4819_, v___x_4818_, v___x_4817_);
return v___x_4822_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___boxed(lean_object* v___x_4823_, lean_object* v_xs_4824_, lean_object* v_tail_4825_, lean_object* v___x_4826_, lean_object* v___x_4827_, lean_object* v_ys_4828_, lean_object* v_value_4829_, lean_object* v___y_4830_, lean_object* v___y_4831_, lean_object* v___y_4832_, lean_object* v___y_4833_, lean_object* v___y_4834_){
_start:
{
uint8_t v___x_840__boxed_4835_; uint8_t v___x_841__boxed_4836_; lean_object* v_res_4837_; 
v___x_840__boxed_4835_ = lean_unbox(v___x_4826_);
v___x_841__boxed_4836_ = lean_unbox(v___x_4827_);
v_res_4837_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0(v___x_4823_, v_xs_4824_, v_tail_4825_, v___x_840__boxed_4835_, v___x_841__boxed_4836_, v_ys_4828_, v_value_4829_, v___y_4830_, v___y_4831_, v___y_4832_, v___y_4833_);
lean_dec(v___y_4833_);
lean_dec_ref(v___y_4832_);
lean_dec(v___y_4831_);
lean_dec_ref(v___y_4830_);
lean_dec_ref(v_ys_4828_);
lean_dec(v___x_4823_);
return v_res_4837_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___closed__0(void){
_start:
{
lean_object* v___x_4838_; lean_object* v___x_4839_; lean_object* v___x_4840_; lean_object* v___x_4841_; lean_object* v___x_4842_; lean_object* v___x_4843_; 
v___x_4838_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__2));
v___x_4839_ = lean_unsigned_to_nat(8u);
v___x_4840_ = lean_unsigned_to_nat(368u);
v___x_4841_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__0));
v___x_4842_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4843_ = l_mkPanicMessageWithDecl(v___x_4842_, v___x_4841_, v___x_4840_, v___x_4839_, v___x_4838_);
return v___x_4843_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go(lean_object* v_xs_4844_, lean_object* v_x_4845_, lean_object* v_x_4846_, lean_object* v_a_4847_, lean_object* v_a_4848_, lean_object* v_a_4849_, lean_object* v_a_4850_){
_start:
{
if (!lean_is_scalar(v_x_4845_))
{
lean_object* v_head_4853_; 
v_head_4853_ = lean_ctor_get(v_x_4845_, 0);
if (!lean_is_scalar(v_head_4853_))
{
lean_object* v_tail_4863_; lean_object* v_val_4864_; lean_object* v___x_4865_; uint8_t v___x_4866_; 
lean_inc_ref(v_head_4853_);
v_tail_4863_ = lean_ctor_get(v_x_4845_, 1);
lean_inc(v_tail_4863_);
lean_dec_ref_known(v_x_4845_, 2);
v_val_4864_ = lean_ctor_get(v_head_4853_, 0);
lean_inc(v_val_4864_);
lean_dec_ref_known(v_head_4853_, 1);
v___x_4865_ = lean_array_get_size(v_xs_4844_);
v___x_4866_ = lean_nat_dec_lt(v_val_4864_, v___x_4865_);
if (v___x_4866_ == 0)
{
lean_object* v___x_4867_; lean_object* v___x_4868_; 
lean_dec(v_val_4864_);
lean_dec(v_tail_4863_);
lean_dec_ref(v_x_4846_);
lean_dec_ref(v_xs_4844_);
v___x_4867_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___closed__0, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___closed__0_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___closed__0);
v___x_4868_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4867_, v_a_4847_, v_a_4848_, v_a_4849_, v_a_4850_);
return v___x_4868_;
}
else
{
lean_object* v___x_4869_; lean_object* v___x_4870_; lean_object* v___x_4871_; lean_object* v___x_4872_; lean_object* v___x_4873_; lean_object* v___x_4874_; 
v___x_4869_ = l_Lean_instInhabitedExpr;
v___x_4870_ = lean_array_get_borrowed(v___x_4869_, v_xs_4844_, v_val_4864_);
lean_dec(v_val_4864_);
v___x_4871_ = lean_unsigned_to_nat(1u);
v___x_4872_ = lean_mk_empty_array_with_capacity(v___x_4871_);
lean_inc(v___x_4870_);
v___x_4873_ = lean_array_push(v___x_4872_, v___x_4870_);
v___x_4874_ = l_Lean_Meta_instantiateLambda(v_x_4846_, v___x_4873_, v_a_4847_, v_a_4848_, v_a_4849_, v_a_4850_);
lean_dec_ref(v___x_4873_);
if (lean_ptr_tag(v___x_4874_) == 0)
{
lean_object* v_a_4875_; 
v_a_4875_ = lean_ctor_get(v___x_4874_, 0);
lean_inc(v_a_4875_);
lean_dec_ref_known(v___x_4874_, 1);
v_x_4845_ = v_tail_4863_;
v_x_4846_ = v_a_4875_;
goto _start;
}
else
{
lean_dec(v_tail_4863_);
lean_dec_ref(v_xs_4844_);
return v___x_4874_;
}
}
}
else
{
lean_object* v_tail_4854_; uint8_t v___x_4855_; 
v_tail_4854_ = lean_ctor_get(v_x_4845_, 1);
lean_inc(v_tail_4854_);
lean_dec_ref_known(v_x_4845_, 2);
v___x_4855_ = l_List_all___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__0(v_tail_4854_);
if (v___x_4855_ == 0)
{
uint8_t v___x_4856_; lean_object* v___x_4857_; lean_object* v___x_4858_; lean_object* v___x_4859_; lean_object* v___f_4860_; lean_object* v___x_4861_; 
v___x_4856_ = 1;
v___x_4857_ = lean_unsigned_to_nat(1u);
v___x_4858_ = lean_box(v___x_4855_);
v___x_4859_ = lean_box(v___x_4856_);
v___f_4860_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___boxed), 12, 5);
lean_closure_set(v___f_4860_, 0, v___x_4857_);
lean_closure_set(v___f_4860_, 1, v_xs_4844_);
lean_closure_set(v___f_4860_, 2, v_tail_4854_);
lean_closure_set(v___f_4860_, 3, v___x_4858_);
lean_closure_set(v___f_4860_, 4, v___x_4859_);
v___x_4861_ = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg(v_x_4846_, v___x_4857_, v___f_4860_, v___x_4855_, v_a_4847_, v_a_4848_, v_a_4849_, v_a_4850_);
return v___x_4861_;
}
else
{
lean_object* v___x_4862_; 
lean_dec(v_tail_4854_);
lean_dec_ref(v_xs_4844_);
v___x_4862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4862_, 0, v_x_4846_);
return v___x_4862_;
}
}
}
else
{
lean_object* v___x_4852_; 
lean_dec_ref(v_xs_4844_);
v___x_4852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4852_, 0, v_x_4846_);
return v___x_4852_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0(lean_object* v___x_4877_, lean_object* v_xs_4878_, lean_object* v_tail_4879_, uint8_t v___x_4880_, uint8_t v___x_4881_, lean_object* v_ys_4882_, lean_object* v_value_4883_, lean_object* v___y_4884_, lean_object* v___y_4885_, lean_object* v___y_4886_, lean_object* v___y_4887_){
_start:
{
lean_object* v___x_4889_; uint8_t v___x_4890_; 
v___x_4889_ = lean_array_get_size(v_ys_4882_);
v___x_4890_ = lean_nat_dec_eq(v___x_4889_, v___x_4877_);
if (v___x_4890_ == 0)
{
lean_object* v___x_4891_; lean_object* v___x_4892_; 
lean_dec_ref(v_value_4883_);
lean_dec(v_tail_4879_);
lean_dec_ref(v_xs_4878_);
v___x_4891_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__2, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__2);
v___x_4892_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4891_, v___y_4884_, v___y_4885_, v___y_4886_, v___y_4887_);
return v___x_4892_;
}
else
{
lean_object* v___x_4893_; 
v___x_4893_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go(v_xs_4878_, v_tail_4879_, v_value_4883_, v___y_4884_, v___y_4885_, v___y_4886_, v___y_4887_);
if (lean_ptr_tag(v___x_4893_) == 0)
{
lean_object* v_a_4894_; uint8_t v___x_4895_; lean_object* v___x_4896_; 
v_a_4894_ = lean_ctor_get(v___x_4893_, 0);
lean_inc(v_a_4894_);
lean_dec_ref_known(v___x_4893_, 1);
v___x_4895_ = 1;
v___x_4896_ = l_Lean_Meta_mkLambdaFVars(v_ys_4882_, v_a_4894_, v___x_4880_, v___x_4881_, v___x_4880_, v___x_4881_, v___x_4895_, v___y_4884_, v___y_4885_, v___y_4886_, v___y_4887_);
return v___x_4896_;
}
else
{
return v___x_4893_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___boxed(lean_object* v_xs_4897_, lean_object* v_x_4898_, lean_object* v_x_4899_, lean_object* v_a_4900_, lean_object* v_a_4901_, lean_object* v_a_4902_, lean_object* v_a_4903_, lean_object* v_a_4904_){
_start:
{
lean_object* v_res_4905_; 
v_res_4905_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go(v_xs_4897_, v_x_4898_, v_x_4899_, v_a_4900_, v_a_4901_, v_a_4902_, v_a_4903_);
lean_dec(v_a_4903_);
lean_dec_ref(v_a_4902_);
lean_dec(v_a_4901_);
lean_dec_ref(v_a_4900_);
return v_res_4905_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__1(void){
_start:
{
lean_object* v___x_4907_; lean_object* v___x_4908_; lean_object* v___x_4909_; lean_object* v___x_4910_; lean_object* v___x_4911_; lean_object* v___x_4912_; 
v___x_4907_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_instantiateForall___closed__1));
v___x_4908_ = lean_unsigned_to_nat(2u);
v___x_4909_ = lean_unsigned_to_nat(362u);
v___x_4910_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__0));
v___x_4911_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4912_ = l_mkPanicMessageWithDecl(v___x_4911_, v___x_4910_, v___x_4909_, v___x_4908_, v___x_4907_);
return v___x_4912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_instantiateLambda(lean_object* v_perm_4913_, lean_object* v_value_u2080_4914_, lean_object* v_xs_4915_, lean_object* v_a_4916_, lean_object* v_a_4917_, lean_object* v_a_4918_, lean_object* v_a_4919_){
_start:
{
lean_object* v___x_4921_; lean_object* v___x_4922_; uint8_t v___x_4923_; 
v___x_4921_ = lean_array_get_size(v_xs_4915_);
v___x_4922_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_4913_);
v___x_4923_ = lean_nat_dec_eq(v___x_4921_, v___x_4922_);
lean_dec(v___x_4922_);
if (v___x_4923_ == 0)
{
lean_object* v___x_4924_; lean_object* v___x_4925_; 
lean_dec_ref(v_xs_4915_);
lean_dec_ref(v_value_u2080_4914_);
lean_dec_ref(v_perm_4913_);
v___x_4924_ = lean_obj_once(&l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__1, &l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__1_once, _init_l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__1);
v___x_4925_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4924_, v_a_4916_, v_a_4917_, v_a_4918_, v_a_4919_);
return v___x_4925_;
}
else
{
lean_object* v_mask_4926_; lean_object* v___x_4927_; 
v_mask_4926_ = lean_array_to_list(v_perm_4913_);
v___x_4927_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go(v_xs_4915_, v_mask_4926_, v_value_u2080_4914_, v_a_4916_, v_a_4917_, v_a_4918_, v_a_4919_);
return v___x_4927_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_instantiateLambda___boxed(lean_object* v_perm_4928_, lean_object* v_value_u2080_4929_, lean_object* v_xs_4930_, lean_object* v_a_4931_, lean_object* v_a_4932_, lean_object* v_a_4933_, lean_object* v_a_4934_, lean_object* v_a_4935_){
_start:
{
lean_object* v_res_4936_; 
v_res_4936_ = l_Lean_Elab_FixedParamPerm_instantiateLambda(v_perm_4928_, v_value_u2080_4929_, v_xs_4930_, v_a_4931_, v_a_4932_, v_a_4933_, v_a_4934_);
lean_dec(v_a_4934_);
lean_dec_ref(v_a_4933_);
lean_dec(v_a_4932_);
lean_dec_ref(v_a_4931_);
return v_res_4936_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg(lean_object* v_msg_4944_){
_start:
{
lean_object* v___f_4945_; lean_object* v___f_4946_; lean_object* v___f_4947_; lean_object* v___f_4948_; lean_object* v___f_4949_; lean_object* v___f_4950_; lean_object* v___f_4951_; lean_object* v___x_4952_; lean_object* v___x_4953_; lean_object* v___x_4954_; lean_object* v___x_4955_; lean_object* v___x_4956_; lean_object* v___x_4957_; 
v___f_4945_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__0));
v___f_4946_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__1));
v___f_4947_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__2));
v___f_4948_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__3));
v___f_4949_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__4));
v___f_4950_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__5));
v___f_4951_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__6));
v___x_4952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4952_, 0, v___f_4945_);
lean_ctor_set(v___x_4952_, 1, v___f_4946_);
v___x_4953_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4953_, 0, v___x_4952_);
lean_ctor_set(v___x_4953_, 1, v___f_4947_);
lean_ctor_set(v___x_4953_, 2, v___f_4948_);
lean_ctor_set(v___x_4953_, 3, v___f_4949_);
lean_ctor_set(v___x_4953_, 4, v___f_4950_);
v___x_4954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4954_, 0, v___x_4953_);
lean_ctor_set(v___x_4954_, 1, v___f_4951_);
v___x_4955_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_4956_ = l_instInhabitedOfMonad___redArg(v___x_4954_, v___x_4955_);
v___x_4957_ = lean_panic_fn_borrowed(v___x_4956_, v_msg_4944_);
lean_dec(v___x_4956_);
return v___x_4957_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0(lean_object* v_00_u03b1_4958_, lean_object* v_msg_4959_){
_start:
{
lean_object* v___x_4960_; 
v___x_4960_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg(v_msg_4959_);
return v___x_4960_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__2(void){
_start:
{
lean_object* v___x_4963_; lean_object* v___x_4964_; lean_object* v___x_4965_; lean_object* v___x_4966_; lean_object* v___x_4967_; lean_object* v___x_4968_; 
v___x_4963_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__1));
v___x_4964_ = lean_unsigned_to_nat(8u);
v___x_4965_ = lean_unsigned_to_nat(394u);
v___x_4966_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__0));
v___x_4967_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4968_ = l_mkPanicMessageWithDecl(v___x_4967_, v___x_4966_, v___x_4965_, v___x_4964_, v___x_4963_);
return v___x_4968_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg(lean_object* v_x_4969_, lean_object* v_x_4970_){
_start:
{
if (!lean_is_scalar(v_x_4969_))
{
lean_object* v_head_4971_; lean_object* v_fst_4972_; 
v_head_4971_ = lean_ctor_get(v_x_4969_, 0);
v_fst_4972_ = lean_ctor_get(v_head_4971_, 0);
if (!lean_is_scalar(v_fst_4972_))
{
lean_object* v_tail_4975_; lean_object* v_snd_4976_; lean_object* v_val_4977_; lean_object* v___x_4978_; uint8_t v___x_4979_; 
lean_inc_ref(v_fst_4972_);
lean_inc(v_head_4971_);
v_tail_4975_ = lean_ctor_get(v_x_4969_, 1);
lean_inc(v_tail_4975_);
lean_dec_ref_known(v_x_4969_, 2);
v_snd_4976_ = lean_ctor_get(v_head_4971_, 1);
lean_inc(v_snd_4976_);
lean_dec(v_head_4971_);
v_val_4977_ = lean_ctor_get(v_fst_4972_, 0);
lean_inc(v_val_4977_);
lean_dec_ref_known(v_fst_4972_, 1);
v___x_4978_ = lean_array_get_size(v_x_4970_);
v___x_4979_ = lean_nat_dec_lt(v_val_4977_, v___x_4978_);
if (v___x_4979_ == 0)
{
lean_object* v___x_4980_; lean_object* v___x_4981_; 
lean_dec(v_val_4977_);
lean_dec(v_snd_4976_);
lean_dec(v_tail_4975_);
lean_dec_ref(v_x_4970_);
v___x_4980_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__2, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__2);
v___x_4981_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg(v___x_4980_);
return v___x_4981_;
}
else
{
lean_object* v___x_4982_; 
v___x_4982_ = lean_array_set(v_x_4970_, v_val_4977_, v_snd_4976_);
lean_dec(v_val_4977_);
v_x_4969_ = v_tail_4975_;
v_x_4970_ = v___x_4982_;
goto _start;
}
}
else
{
lean_object* v_tail_4973_; 
v_tail_4973_ = lean_ctor_get(v_x_4969_, 1);
lean_inc(v_tail_4973_);
lean_dec_ref_known(v_x_4969_, 2);
v_x_4969_ = v_tail_4973_;
goto _start;
}
}
else
{
return v_x_4970_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go(lean_object* v_00_u03b1_4984_, lean_object* v_x_4985_, lean_object* v_x_4986_){
_start:
{
lean_object* v___x_4987_; 
v___x_4987_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg(v_x_4985_, v_x_4986_);
return v___x_4987_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__2(void){
_start:
{
lean_object* v___x_4990_; lean_object* v___x_4991_; lean_object* v___x_4992_; lean_object* v___x_4993_; lean_object* v___x_4994_; lean_object* v___x_4995_; 
v___x_4990_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__1));
v___x_4991_ = lean_unsigned_to_nat(2u);
v___x_4992_ = lean_unsigned_to_nat(384u);
v___x_4993_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__0));
v___x_4994_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4995_ = l_mkPanicMessageWithDecl(v___x_4994_, v___x_4993_, v___x_4992_, v___x_4991_, v___x_4990_);
return v___x_4995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___redArg(lean_object* v_perm_4998_, lean_object* v_xs_4999_){
_start:
{
lean_object* v___x_5000_; lean_object* v___x_5001_; uint8_t v___x_5002_; 
v___x_5000_ = lean_array_get_size(v_xs_4999_);
v___x_5001_ = lean_array_get_size(v_perm_4998_);
v___x_5002_ = lean_nat_dec_eq(v___x_5000_, v___x_5001_);
if (v___x_5002_ == 0)
{
lean_object* v___x_5003_; lean_object* v___x_5004_; 
v___x_5003_ = lean_obj_once(&l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__2, &l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__2_once, _init_l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__2);
v___x_5004_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg(v___x_5003_);
return v___x_5004_;
}
else
{
lean_object* v___x_5005_; uint8_t v___x_5006_; 
v___x_5005_ = lean_unsigned_to_nat(0u);
v___x_5006_ = lean_nat_dec_eq(v___x_5000_, v___x_5005_);
if (v___x_5006_ == 0)
{
lean_object* v_dummy_5007_; lean_object* v___x_5008_; lean_object* v_ys_5009_; lean_object* v___x_5010_; lean_object* v___x_5011_; lean_object* v___x_5012_; 
v_dummy_5007_ = lean_array_fget_borrowed(v_xs_4999_, v___x_5005_);
v___x_5008_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_4998_);
lean_inc(v_dummy_5007_);
v_ys_5009_ = lean_mk_array(v___x_5008_, v_dummy_5007_);
v___x_5010_ = l_Array_zip___redArg(v_perm_4998_, v_xs_4999_);
v___x_5011_ = lean_array_to_list(v___x_5010_);
v___x_5012_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg(v___x_5011_, v_ys_5009_);
return v___x_5012_;
}
else
{
lean_object* v___x_5013_; 
v___x_5013_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__3));
return v___x_5013_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___redArg___boxed(lean_object* v_perm_5014_, lean_object* v_xs_5015_){
_start:
{
lean_object* v_res_5016_; 
v_res_5016_ = l_Lean_Elab_FixedParamPerm_pickFixed___redArg(v_perm_5014_, v_xs_5015_);
lean_dec_ref(v_xs_5015_);
lean_dec_ref(v_perm_5014_);
return v_res_5016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickFixed(lean_object* v_00_u03b1_5017_, lean_object* v_perm_5018_, lean_object* v_xs_5019_){
_start:
{
lean_object* v___x_5020_; 
v___x_5020_ = l_Lean_Elab_FixedParamPerm_pickFixed___redArg(v_perm_5018_, v_xs_5019_);
return v___x_5020_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___boxed(lean_object* v_00_u03b1_5021_, lean_object* v_perm_5022_, lean_object* v_xs_5023_){
_start:
{
lean_object* v_res_5024_; 
v_res_5024_ = l_Lean_Elab_FixedParamPerm_pickFixed(v_00_u03b1_5021_, v_perm_5022_, v_xs_5023_);
lean_dec_ref(v_xs_5023_);
lean_dec_ref(v_perm_5022_);
return v_res_5024_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg(lean_object* v_xs_5025_, lean_object* v_upperBound_5026_, lean_object* v_perm_5027_, lean_object* v_a_5028_, lean_object* v_b_5029_){
_start:
{
lean_object* v_a_5031_; uint8_t v___x_5038_; 
v___x_5038_ = lean_nat_dec_lt(v_a_5028_, v_upperBound_5026_);
if (v___x_5038_ == 0)
{
lean_dec(v_a_5028_);
return v_b_5029_;
}
else
{
lean_object* v___x_5039_; uint8_t v___x_5040_; 
v___x_5039_ = lean_array_get_size(v_perm_5027_);
v___x_5040_ = lean_nat_dec_lt(v_a_5028_, v___x_5039_);
if (v___x_5040_ == 0)
{
goto v___jp_5035_;
}
else
{
lean_object* v___x_5041_; 
v___x_5041_ = lean_array_fget_borrowed(v_perm_5027_, v_a_5028_);
if (!lean_is_scalar(v___x_5041_))
{
v_a_5031_ = v_b_5029_;
goto v___jp_5030_;
}
else
{
goto v___jp_5035_;
}
}
}
v___jp_5030_:
{
lean_object* v___x_5032_; lean_object* v___x_5033_; 
v___x_5032_ = lean_unsigned_to_nat(1u);
v___x_5033_ = lean_nat_add(v_a_5028_, v___x_5032_);
lean_dec(v_a_5028_);
v_a_5028_ = v___x_5033_;
v_b_5029_ = v_a_5031_;
goto _start;
}
v___jp_5035_:
{
lean_object* v___x_5036_; lean_object* v___x_5037_; 
v___x_5036_ = lean_array_fget_borrowed(v_xs_5025_, v_a_5028_);
lean_inc(v___x_5036_);
v___x_5037_ = lean_array_push(v_b_5029_, v___x_5036_);
v_a_5031_ = v___x_5037_;
goto v___jp_5030_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg___boxed(lean_object* v_xs_5042_, lean_object* v_upperBound_5043_, lean_object* v_perm_5044_, lean_object* v_a_5045_, lean_object* v_b_5046_){
_start:
{
lean_object* v_res_5047_; 
v_res_5047_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg(v_xs_5042_, v_upperBound_5043_, v_perm_5044_, v_a_5045_, v_b_5046_);
lean_dec_ref(v_perm_5044_);
lean_dec(v_upperBound_5043_);
lean_dec_ref(v_xs_5042_);
return v_res_5047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickVarying___redArg(lean_object* v_perm_5048_, lean_object* v_xs_5049_){
_start:
{
lean_object* v___x_5050_; lean_object* v___x_5051_; lean_object* v_ys_5052_; lean_object* v___x_5053_; 
v___x_5050_ = lean_array_get_size(v_xs_5049_);
v___x_5051_ = lean_unsigned_to_nat(0u);
v_ys_5052_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__3));
v___x_5053_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg(v_xs_5049_, v___x_5050_, v_perm_5048_, v___x_5051_, v_ys_5052_);
return v___x_5053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickVarying___redArg___boxed(lean_object* v_perm_5054_, lean_object* v_xs_5055_){
_start:
{
lean_object* v_res_5056_; 
v_res_5056_ = l_Lean_Elab_FixedParamPerm_pickVarying___redArg(v_perm_5054_, v_xs_5055_);
lean_dec_ref(v_xs_5055_);
lean_dec_ref(v_perm_5054_);
return v_res_5056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickVarying(lean_object* v_00_u03b1_5057_, lean_object* v_perm_5058_, lean_object* v_xs_5059_){
_start:
{
lean_object* v___x_5060_; 
v___x_5060_ = l_Lean_Elab_FixedParamPerm_pickVarying___redArg(v_perm_5058_, v_xs_5059_);
return v___x_5060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickVarying___boxed(lean_object* v_00_u03b1_5061_, lean_object* v_perm_5062_, lean_object* v_xs_5063_){
_start:
{
lean_object* v_res_5064_; 
v_res_5064_ = l_Lean_Elab_FixedParamPerm_pickVarying(v_00_u03b1_5061_, v_perm_5062_, v_xs_5063_);
lean_dec_ref(v_xs_5063_);
lean_dec_ref(v_perm_5062_);
return v_res_5064_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0(lean_object* v_00_u03b1_5065_, lean_object* v_xs_5066_, lean_object* v_upperBound_5067_, lean_object* v_perm_5068_, lean_object* v_inst_5069_, lean_object* v_R_5070_, lean_object* v_a_5071_, lean_object* v_b_5072_, lean_object* v_c_5073_){
_start:
{
lean_object* v___x_5074_; 
v___x_5074_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg(v_xs_5066_, v_upperBound_5067_, v_perm_5068_, v_a_5071_, v_b_5072_);
return v___x_5074_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___boxed(lean_object* v_00_u03b1_5075_, lean_object* v_xs_5076_, lean_object* v_upperBound_5077_, lean_object* v_perm_5078_, lean_object* v_inst_5079_, lean_object* v_R_5080_, lean_object* v_a_5081_, lean_object* v_b_5082_, lean_object* v_c_5083_){
_start:
{
lean_object* v_res_5084_; 
v_res_5084_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0(v_00_u03b1_5075_, v_xs_5076_, v_upperBound_5077_, v_perm_5078_, v_inst_5079_, v_R_5080_, v_a_5081_, v_b_5082_, v_c_5083_);
lean_dec_ref(v_perm_5078_);
lean_dec(v_upperBound_5077_);
lean_dec_ref(v_xs_5076_);
return v_res_5084_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0___redArg(lean_object* v_msg_5085_){
_start:
{
lean_object* v___x_5086_; lean_object* v___x_5087_; 
v___x_5086_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_5087_ = lean_panic_fn_borrowed(v___x_5086_, v_msg_5085_);
return v___x_5087_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0(lean_object* v_00_u03b1_5088_, lean_object* v_msg_5089_){
_start:
{
lean_object* v___x_5090_; 
v___x_5090_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0___redArg(v_msg_5089_);
return v___x_5090_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__1(lean_object* v_j_5091_, lean_object* v___x_5092_, lean_object* v_i_5093_, lean_object* v___x_5094_, lean_object* v_as_5095_, size_t v_i_5096_, size_t v_stop_5097_){
_start:
{
uint8_t v___x_5098_; 
v___x_5098_ = lean_usize_dec_eq(v_i_5096_, v_stop_5097_);
if (v___x_5098_ == 0)
{
uint8_t v___x_5099_; uint8_t v___y_5101_; lean_object* v___x_5105_; 
v___x_5099_ = 1;
v___x_5105_ = lean_array_uget_borrowed(v_as_5095_, v_i_5096_);
if (!lean_is_scalar(v___x_5105_))
{
uint8_t v___x_5107_; 
v___x_5107_ = lean_nat_dec_lt(v_i_5093_, v___x_5094_);
v___y_5101_ = v___x_5107_;
goto v___jp_5100_;
}
else
{
uint8_t v___x_5106_; 
v___x_5106_ = lean_nat_dec_lt(v_j_5091_, v___x_5092_);
v___y_5101_ = v___x_5106_;
goto v___jp_5100_;
}
v___jp_5100_:
{
if (v___y_5101_ == 0)
{
size_t v___x_5102_; size_t v___x_5103_; 
v___x_5102_ = ((size_t)1ULL);
v___x_5103_ = lean_usize_add(v_i_5096_, v___x_5102_);
v_i_5096_ = v___x_5103_;
goto _start;
}
else
{
return v___x_5099_;
}
}
}
else
{
uint8_t v___x_5108_; 
v___x_5108_ = 0;
return v___x_5108_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__1___boxed(lean_object* v_j_5109_, lean_object* v___x_5110_, lean_object* v_i_5111_, lean_object* v___x_5112_, lean_object* v_as_5113_, lean_object* v_i_5114_, lean_object* v_stop_5115_){
_start:
{
size_t v_i_boxed_5116_; size_t v_stop_boxed_5117_; uint8_t v_res_5118_; lean_object* v_r_5119_; 
v_i_boxed_5116_ = lean_unbox_usize(v_i_5114_);
lean_dec(v_i_5114_);
v_stop_boxed_5117_ = lean_unbox_usize(v_stop_5115_);
lean_dec(v_stop_5115_);
v_res_5118_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__1(v_j_5109_, v___x_5110_, v_i_5111_, v___x_5112_, v_as_5113_, v_i_boxed_5116_, v_stop_boxed_5117_);
lean_dec_ref(v_as_5113_);
lean_dec(v___x_5112_);
lean_dec(v_i_5111_);
lean_dec(v___x_5110_);
lean_dec(v_j_5109_);
v_r_5119_ = lean_box(v_res_5118_);
return v_r_5119_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__2(void){
_start:
{
lean_object* v___x_5122_; lean_object* v___x_5123_; lean_object* v___x_5124_; lean_object* v___x_5125_; lean_object* v___x_5126_; lean_object* v___x_5127_; 
v___x_5122_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__1));
v___x_5123_ = lean_unsigned_to_nat(10u);
v___x_5124_ = lean_unsigned_to_nat(425u);
v___x_5125_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__0));
v___x_5126_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5127_ = l_mkPanicMessageWithDecl(v___x_5126_, v___x_5125_, v___x_5124_, v___x_5123_, v___x_5122_);
return v___x_5127_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__4(void){
_start:
{
lean_object* v___x_5129_; lean_object* v___x_5130_; lean_object* v___x_5131_; lean_object* v___x_5132_; lean_object* v___x_5133_; lean_object* v___x_5134_; 
v___x_5129_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__3));
v___x_5130_ = lean_unsigned_to_nat(12u);
v___x_5131_ = lean_unsigned_to_nat(433u);
v___x_5132_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__0));
v___x_5133_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5134_ = l_mkPanicMessageWithDecl(v___x_5133_, v___x_5132_, v___x_5131_, v___x_5130_, v___x_5129_);
return v___x_5134_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg(lean_object* v_perm_5135_, lean_object* v_fixedArgs_5136_, lean_object* v_varyingArgs_5137_, lean_object* v_i_5138_, lean_object* v_j_5139_, lean_object* v_xs_5140_){
_start:
{
lean_object* v_lower_5142_; lean_object* v_upper_5143_; lean_object* v___x_5147_; uint8_t v___x_5148_; 
v___x_5147_ = lean_array_get_size(v_perm_5135_);
v___x_5148_ = lean_nat_dec_lt(v_i_5138_, v___x_5147_);
if (v___x_5148_ == 0)
{
lean_object* v___x_5149_; lean_object* v___x_5150_; uint8_t v___x_5151_; 
lean_dec(v_i_5138_);
lean_dec_ref(v_perm_5135_);
v___x_5149_ = lean_unsigned_to_nat(0u);
v___x_5150_ = lean_array_get_size(v_varyingArgs_5137_);
v___x_5151_ = lean_nat_dec_le(v_j_5139_, v___x_5149_);
if (v___x_5151_ == 0)
{
v_lower_5142_ = v_j_5139_;
v_upper_5143_ = v___x_5150_;
goto v___jp_5141_;
}
else
{
lean_dec(v_j_5139_);
v_lower_5142_ = v___x_5149_;
v_upper_5143_ = v___x_5150_;
goto v___jp_5141_;
}
}
else
{
lean_object* v___x_5152_; 
v___x_5152_ = lean_array_fget_borrowed(v_perm_5135_, v_i_5138_);
if (lean_obj_tag(v___x_5152_) == 1)
{
lean_object* v_val_5153_; lean_object* v___x_5154_; uint8_t v___x_5155_; 
v_val_5153_ = lean_ctor_get(v___x_5152_, 0);
v___x_5154_ = lean_array_get_size(v_fixedArgs_5136_);
v___x_5155_ = lean_nat_dec_lt(v_val_5153_, v___x_5154_);
if (v___x_5155_ == 0)
{
lean_object* v___x_5156_; lean_object* v___x_5157_; 
lean_dec_ref(v_xs_5140_);
lean_dec(v_j_5139_);
lean_dec(v_i_5138_);
lean_dec_ref(v_varyingArgs_5137_);
lean_dec_ref(v_perm_5135_);
v___x_5156_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__2, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__2);
v___x_5157_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0___redArg(v___x_5156_);
return v___x_5157_;
}
else
{
lean_object* v___x_5158_; lean_object* v___x_5159_; lean_object* v___x_5160_; lean_object* v___x_5161_; 
v___x_5158_ = lean_unsigned_to_nat(1u);
v___x_5159_ = lean_nat_add(v_i_5138_, v___x_5158_);
lean_dec(v_i_5138_);
v___x_5160_ = lean_array_fget_borrowed(v_fixedArgs_5136_, v_val_5153_);
lean_inc(v___x_5160_);
v___x_5161_ = lean_array_push(v_xs_5140_, v___x_5160_);
v_i_5138_ = v___x_5159_;
v_xs_5140_ = v___x_5161_;
goto _start;
}
}
else
{
lean_object* v___x_5163_; lean_object* v___y_5165_; lean_object* v___y_5166_; lean_object* v___y_5167_; lean_object* v_lower_5175_; lean_object* v_upper_5176_; uint8_t v___x_5184_; 
v___x_5163_ = lean_array_get_size(v_varyingArgs_5137_);
v___x_5184_ = lean_nat_dec_lt(v_j_5139_, v___x_5163_);
if (v___x_5184_ == 0)
{
lean_object* v___x_5185_; uint8_t v___x_5186_; 
lean_dec_ref(v_varyingArgs_5137_);
v___x_5185_ = lean_unsigned_to_nat(0u);
v___x_5186_ = lean_nat_dec_le(v_i_5138_, v___x_5185_);
if (v___x_5186_ == 0)
{
lean_inc(v_i_5138_);
v_lower_5175_ = v_i_5138_;
v_upper_5176_ = v___x_5147_;
goto v___jp_5174_;
}
else
{
v_lower_5175_ = v___x_5185_;
v_upper_5176_ = v___x_5147_;
goto v___jp_5174_;
}
}
else
{
lean_object* v___x_5187_; lean_object* v___x_5188_; lean_object* v___x_5189_; lean_object* v___x_5190_; lean_object* v___x_5191_; 
v___x_5187_ = lean_unsigned_to_nat(1u);
v___x_5188_ = lean_nat_add(v_i_5138_, v___x_5187_);
lean_dec(v_i_5138_);
v___x_5189_ = lean_nat_add(v_j_5139_, v___x_5187_);
v___x_5190_ = lean_array_fget_borrowed(v_varyingArgs_5137_, v_j_5139_);
lean_dec(v_j_5139_);
lean_inc(v___x_5190_);
v___x_5191_ = lean_array_push(v_xs_5140_, v___x_5190_);
v_i_5138_ = v___x_5188_;
v_j_5139_ = v___x_5189_;
v_xs_5140_ = v___x_5191_;
goto _start;
}
v___jp_5164_:
{
uint8_t v___x_5168_; 
v___x_5168_ = lean_nat_dec_lt(v___y_5166_, v___y_5167_);
if (v___x_5168_ == 0)
{
lean_dec(v___y_5167_);
lean_dec(v___y_5166_);
lean_dec_ref(v___y_5165_);
lean_dec(v_j_5139_);
lean_dec(v_i_5138_);
return v_xs_5140_;
}
else
{
size_t v___x_5169_; size_t v___x_5170_; uint8_t v___x_5171_; 
v___x_5169_ = lean_usize_of_nat(v___y_5166_);
lean_dec(v___y_5166_);
v___x_5170_ = lean_usize_of_nat(v___y_5167_);
lean_dec(v___y_5167_);
v___x_5171_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__1(v_j_5139_, v___x_5163_, v_i_5138_, v___x_5147_, v___y_5165_, v___x_5169_, v___x_5170_);
lean_dec_ref(v___y_5165_);
lean_dec(v_i_5138_);
lean_dec(v_j_5139_);
if (v___x_5171_ == 0)
{
return v_xs_5140_;
}
else
{
lean_object* v___x_5172_; lean_object* v___x_5173_; 
lean_dec_ref(v_xs_5140_);
v___x_5172_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__4, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__4);
v___x_5173_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0___redArg(v___x_5172_);
return v___x_5173_;
}
}
}
v___jp_5174_:
{
lean_object* v___x_5177_; lean_object* v_array_5178_; lean_object* v_start_5179_; lean_object* v_stop_5180_; uint8_t v___x_5181_; 
v___x_5177_ = l_Array_toSubarray___redArg(v_perm_5135_, v_lower_5175_, v_upper_5176_);
v_array_5178_ = lean_ctor_get(v___x_5177_, 0);
lean_inc_ref(v_array_5178_);
v_start_5179_ = lean_ctor_get(v___x_5177_, 1);
lean_inc(v_start_5179_);
v_stop_5180_ = lean_ctor_get(v___x_5177_, 2);
lean_inc(v_stop_5180_);
lean_dec_ref(v___x_5177_);
v___x_5181_ = lean_nat_dec_lt(v_start_5179_, v_stop_5180_);
if (v___x_5181_ == 0)
{
lean_dec(v_stop_5180_);
lean_dec(v_start_5179_);
lean_dec_ref(v_array_5178_);
lean_dec(v_j_5139_);
lean_dec(v_i_5138_);
return v_xs_5140_;
}
else
{
lean_object* v___x_5182_; uint8_t v___x_5183_; 
v___x_5182_ = lean_array_get_size(v_array_5178_);
v___x_5183_ = lean_nat_dec_le(v_stop_5180_, v___x_5182_);
if (v___x_5183_ == 0)
{
lean_dec(v_stop_5180_);
v___y_5165_ = v_array_5178_;
v___y_5166_ = v_start_5179_;
v___y_5167_ = v___x_5182_;
goto v___jp_5164_;
}
else
{
v___y_5165_ = v_array_5178_;
v___y_5166_ = v_start_5179_;
v___y_5167_ = v_stop_5180_;
goto v___jp_5164_;
}
}
}
}
}
v___jp_5141_:
{
lean_object* v___x_5144_; lean_object* v___x_5145_; lean_object* v___x_5146_; 
v___x_5144_ = l_Array_toSubarray___redArg(v_varyingArgs_5137_, v_lower_5142_, v_upper_5143_);
v___x_5145_ = l_Subarray_copy___redArg(v___x_5144_);
v___x_5146_ = l_Array_append___redArg(v_xs_5140_, v___x_5145_);
lean_dec_ref(v___x_5145_);
return v___x_5146_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___boxed(lean_object* v_perm_5193_, lean_object* v_fixedArgs_5194_, lean_object* v_varyingArgs_5195_, lean_object* v_i_5196_, lean_object* v_j_5197_, lean_object* v_xs_5198_){
_start:
{
lean_object* v_res_5199_; 
v_res_5199_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg(v_perm_5193_, v_fixedArgs_5194_, v_varyingArgs_5195_, v_i_5196_, v_j_5197_, v_xs_5198_);
lean_dec_ref(v_fixedArgs_5194_);
return v_res_5199_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go(lean_object* v_00_u03b1_5200_, lean_object* v_perm_5201_, lean_object* v_fixedArgs_5202_, lean_object* v_varyingArgs_5203_, lean_object* v_i_5204_, lean_object* v_j_5205_, lean_object* v_xs_5206_){
_start:
{
lean_object* v___x_5207_; 
v___x_5207_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg(v_perm_5201_, v_fixedArgs_5202_, v_varyingArgs_5203_, v_i_5204_, v_j_5205_, v_xs_5206_);
return v___x_5207_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___boxed(lean_object* v_00_u03b1_5208_, lean_object* v_perm_5209_, lean_object* v_fixedArgs_5210_, lean_object* v_varyingArgs_5211_, lean_object* v_i_5212_, lean_object* v_j_5213_, lean_object* v_xs_5214_){
_start:
{
lean_object* v_res_5215_; 
v_res_5215_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go(v_00_u03b1_5208_, v_perm_5209_, v_fixedArgs_5210_, v_varyingArgs_5211_, v_i_5212_, v_j_5213_, v_xs_5214_);
lean_dec_ref(v_fixedArgs_5210_);
return v_res_5215_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__2(void){
_start:
{
lean_object* v___x_5218_; lean_object* v___x_5219_; lean_object* v___x_5220_; lean_object* v___x_5221_; lean_object* v___x_5222_; lean_object* v___x_5223_; 
v___x_5218_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__1));
v___x_5219_ = lean_unsigned_to_nat(2u);
v___x_5220_ = lean_unsigned_to_nat(416u);
v___x_5221_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__0));
v___x_5222_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5223_ = l_mkPanicMessageWithDecl(v___x_5222_, v___x_5221_, v___x_5220_, v___x_5219_, v___x_5218_);
return v___x_5223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___redArg(lean_object* v_perm_5224_, lean_object* v_fixedArgs_5225_, lean_object* v_varyingArgs_5226_){
_start:
{
lean_object* v___x_5227_; lean_object* v___x_5228_; uint8_t v___x_5229_; 
v___x_5227_ = lean_array_get_size(v_fixedArgs_5225_);
v___x_5228_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_5224_);
v___x_5229_ = lean_nat_dec_eq(v___x_5227_, v___x_5228_);
lean_dec(v___x_5228_);
if (v___x_5229_ == 0)
{
lean_object* v___x_5230_; lean_object* v___x_5231_; 
lean_dec_ref(v_varyingArgs_5226_);
lean_dec_ref(v_perm_5224_);
v___x_5230_ = lean_obj_once(&l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__2, &l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__2_once, _init_l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__2);
v___x_5231_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0___redArg(v___x_5230_);
return v___x_5231_;
}
else
{
lean_object* v___x_5232_; lean_object* v___x_5233_; lean_object* v___x_5234_; 
v___x_5232_ = lean_unsigned_to_nat(0u);
v___x_5233_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__3));
v___x_5234_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg(v_perm_5224_, v_fixedArgs_5225_, v_varyingArgs_5226_, v___x_5232_, v___x_5232_, v___x_5233_);
return v___x_5234_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___redArg___boxed(lean_object* v_perm_5235_, lean_object* v_fixedArgs_5236_, lean_object* v_varyingArgs_5237_){
_start:
{
lean_object* v_res_5238_; 
v_res_5238_ = l_Lean_Elab_FixedParamPerm_buildArgs___redArg(v_perm_5235_, v_fixedArgs_5236_, v_varyingArgs_5237_);
lean_dec_ref(v_fixedArgs_5236_);
return v_res_5238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_buildArgs(lean_object* v_00_u03b1_5239_, lean_object* v_perm_5240_, lean_object* v_fixedArgs_5241_, lean_object* v_varyingArgs_5242_){
_start:
{
lean_object* v___x_5243_; 
v___x_5243_ = l_Lean_Elab_FixedParamPerm_buildArgs___redArg(v_perm_5240_, v_fixedArgs_5241_, v_varyingArgs_5242_);
return v___x_5243_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___boxed(lean_object* v_00_u03b1_5244_, lean_object* v_perm_5245_, lean_object* v_fixedArgs_5246_, lean_object* v_varyingArgs_5247_){
_start:
{
lean_object* v_res_5248_; 
v_res_5248_ = l_Lean_Elab_FixedParamPerm_buildArgs(v_00_u03b1_5244_, v_perm_5245_, v_fixedArgs_5246_, v_varyingArgs_5247_);
lean_dec_ref(v_fixedArgs_5246_);
return v_res_5248_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__1(lean_object* v_x_5249_, lean_object* v_x_5250_){
_start:
{
if (!lean_is_scalar(v_x_5249_))
{
if (!lean_is_scalar(v_x_5250_))
{
lean_object* v_val_5254_; lean_object* v_val_5255_; uint8_t v___x_5256_; 
v_val_5254_ = lean_ctor_get(v_x_5249_, 0);
v_val_5255_ = lean_ctor_get(v_x_5250_, 0);
v___x_5256_ = lean_nat_dec_eq(v_val_5254_, v_val_5255_);
return v___x_5256_;
}
else
{
uint8_t v___x_5253_; 
v___x_5253_ = 0;
return v___x_5253_;
}
}
else
{
if (!lean_is_scalar(v_x_5250_))
{
uint8_t v___x_5252_; 
v___x_5252_ = 0;
return v___x_5252_;
}
else
{
uint8_t v___x_5251_; 
v___x_5251_ = 1;
return v___x_5251_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__1___boxed(lean_object* v_x_5257_, lean_object* v_x_5258_){
_start:
{
uint8_t v_res_5259_; lean_object* v_r_5260_; 
v_res_5259_ = l_instBEqOption_beq___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__1(v_x_5257_, v_x_5258_);
lean_dec(v_x_5258_);
lean_dec(v_x_5257_);
v_r_5260_ = lean_box(v_res_5259_);
return v_r_5260_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg(lean_object* v_xs_5261_, lean_object* v_ys_5262_, lean_object* v_x_5263_){
_start:
{
lean_object* v_zero_5264_; uint8_t v_isZero_5265_; 
v_zero_5264_ = lean_unsigned_to_nat(0u);
v_isZero_5265_ = lean_nat_dec_eq(v_x_5263_, v_zero_5264_);
if (v_isZero_5265_ == 1)
{
lean_dec(v_x_5263_);
return v_isZero_5265_;
}
else
{
lean_object* v_one_5266_; lean_object* v_n_5267_; lean_object* v___x_5268_; lean_object* v___x_5269_; uint8_t v___x_5270_; 
v_one_5266_ = lean_unsigned_to_nat(1u);
v_n_5267_ = lean_nat_sub(v_x_5263_, v_one_5266_);
lean_dec(v_x_5263_);
v___x_5268_ = lean_array_fget_borrowed(v_xs_5261_, v_n_5267_);
v___x_5269_ = lean_array_fget_borrowed(v_ys_5262_, v_n_5267_);
v___x_5270_ = l_instBEqOption_beq___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__1(v___x_5268_, v___x_5269_);
if (v___x_5270_ == 0)
{
lean_dec(v_n_5267_);
return v___x_5270_;
}
else
{
v_x_5263_ = v_n_5267_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg___boxed(lean_object* v_xs_5272_, lean_object* v_ys_5273_, lean_object* v_x_5274_){
_start:
{
uint8_t v_res_5275_; lean_object* v_r_5276_; 
v_res_5275_ = l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg(v_xs_5272_, v_ys_5273_, v_x_5274_);
lean_dec_ref(v_ys_5273_);
lean_dec_ref(v_xs_5272_);
v_r_5276_ = lean_box(v_res_5275_);
return v_r_5276_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__0(size_t v_sz_5277_, size_t v_i_5278_, lean_object* v_bs_5279_){
_start:
{
uint8_t v___x_5280_; 
v___x_5280_ = lean_usize_dec_lt(v_i_5278_, v_sz_5277_);
if (v___x_5280_ == 0)
{
return v_bs_5279_;
}
else
{
lean_object* v_v_5281_; lean_object* v___x_5282_; lean_object* v_bs_x27_5283_; lean_object* v___x_5284_; size_t v___x_5285_; size_t v___x_5286_; lean_object* v___x_5287_; 
v_v_5281_ = lean_array_uget(v_bs_5279_, v_i_5278_);
v___x_5282_ = lean_unsigned_to_nat(0u);
v_bs_x27_5283_ = lean_array_uset(v_bs_5279_, v_i_5278_, v___x_5282_);
v___x_5284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5284_, 0, v_v_5281_);
v___x_5285_ = ((size_t)1ULL);
v___x_5286_ = lean_usize_add(v_i_5278_, v___x_5285_);
v___x_5287_ = lean_array_uset(v_bs_x27_5283_, v_i_5278_, v___x_5284_);
v_i_5278_ = v___x_5286_;
v_bs_5279_ = v___x_5287_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__0___boxed(lean_object* v_sz_5289_, lean_object* v_i_5290_, lean_object* v_bs_5291_){
_start:
{
size_t v_sz_boxed_5292_; size_t v_i_boxed_5293_; lean_object* v_res_5294_; 
v_sz_boxed_5292_ = lean_unbox_usize(v_sz_5289_);
lean_dec(v_sz_5289_);
v_i_boxed_5293_ = lean_unbox_usize(v_i_5290_);
lean_dec(v_i_5290_);
v_res_5294_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__0(v_sz_boxed_5292_, v_i_boxed_5293_, v_bs_5291_);
return v_res_5294_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__3(lean_object* v_fixedParamPerms_5295_, lean_object* v_as_5296_, size_t v_i_5297_, size_t v_stop_5298_){
_start:
{
uint8_t v___x_5299_; 
v___x_5299_ = lean_usize_dec_eq(v_i_5297_, v_stop_5298_);
if (v___x_5299_ == 0)
{
lean_object* v_numFixed_5300_; uint8_t v___x_5301_; lean_object* v___x_5302_; lean_object* v___x_5303_; size_t v_sz_5304_; size_t v___x_5305_; lean_object* v___x_5306_; lean_object* v___x_5307_; lean_object* v___x_5308_; lean_object* v___x_5309_; lean_object* v___x_5310_; lean_object* v___x_5311_; lean_object* v___x_5312_; uint8_t v___x_5313_; 
v_numFixed_5300_ = lean_ctor_get(v_fixedParamPerms_5295_, 0);
v___x_5301_ = 1;
v___x_5302_ = lean_array_uget_borrowed(v_as_5296_, v_i_5297_);
lean_inc(v_numFixed_5300_);
v___x_5303_ = l_Array_range(v_numFixed_5300_);
v_sz_5304_ = lean_array_size(v___x_5303_);
v___x_5305_ = ((size_t)0ULL);
v___x_5306_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__0(v_sz_5304_, v___x_5305_, v___x_5303_);
v___x_5307_ = lean_array_get_size(v___x_5302_);
v___x_5308_ = lean_nat_sub(v___x_5307_, v_numFixed_5300_);
v___x_5309_ = lean_box(0);
v___x_5310_ = lean_mk_array(v___x_5308_, v___x_5309_);
v___x_5311_ = l_Array_append___redArg(v___x_5306_, v___x_5310_);
lean_dec_ref(v___x_5310_);
v___x_5312_ = lean_array_get_size(v___x_5311_);
v___x_5313_ = lean_nat_dec_eq(v___x_5307_, v___x_5312_);
if (v___x_5313_ == 0)
{
lean_dec_ref(v___x_5311_);
lean_dec_ref(v_fixedParamPerms_5295_);
return v___x_5301_;
}
else
{
uint8_t v___x_5314_; 
v___x_5314_ = l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg(v___x_5302_, v___x_5311_, v___x_5307_);
lean_dec_ref(v___x_5311_);
if (v___x_5314_ == 0)
{
lean_dec_ref(v_fixedParamPerms_5295_);
return v___x_5301_;
}
else
{
size_t v___x_5315_; size_t v___x_5316_; 
v___x_5315_ = ((size_t)1ULL);
v___x_5316_ = lean_usize_add(v_i_5297_, v___x_5315_);
v_i_5297_ = v___x_5316_;
goto _start;
}
}
}
else
{
uint8_t v___x_5318_; 
lean_dec_ref(v_fixedParamPerms_5295_);
v___x_5318_ = 0;
return v___x_5318_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__3___boxed(lean_object* v_fixedParamPerms_5319_, lean_object* v_as_5320_, lean_object* v_i_5321_, lean_object* v_stop_5322_){
_start:
{
size_t v_i_boxed_5323_; size_t v_stop_boxed_5324_; uint8_t v_res_5325_; lean_object* v_r_5326_; 
v_i_boxed_5323_ = lean_unbox_usize(v_i_5321_);
lean_dec(v_i_5321_);
v_stop_boxed_5324_ = lean_unbox_usize(v_stop_5322_);
lean_dec(v_stop_5322_);
v_res_5325_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__3(v_fixedParamPerms_5319_, v_as_5320_, v_i_boxed_5323_, v_stop_boxed_5324_);
lean_dec_ref(v_as_5320_);
v_r_5326_ = lean_box(v_res_5325_);
return v_r_5326_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_FixedParamPerms_fixedArePrefix(lean_object* v_fixedParamPerms_5327_){
_start:
{
lean_object* v_perms_5328_; lean_object* v___x_5329_; lean_object* v___x_5330_; uint8_t v___x_5331_; 
v_perms_5328_ = lean_ctor_get(v_fixedParamPerms_5327_, 1);
lean_inc_ref(v_perms_5328_);
v___x_5329_ = lean_unsigned_to_nat(0u);
v___x_5330_ = lean_array_get_size(v_perms_5328_);
v___x_5331_ = lean_nat_dec_lt(v___x_5329_, v___x_5330_);
if (v___x_5331_ == 0)
{
uint8_t v___x_5332_; 
lean_dec_ref(v_perms_5328_);
lean_dec_ref(v_fixedParamPerms_5327_);
v___x_5332_ = 1;
return v___x_5332_;
}
else
{
if (v___x_5331_ == 0)
{
lean_dec_ref(v_perms_5328_);
lean_dec_ref(v_fixedParamPerms_5327_);
return v___x_5331_;
}
else
{
size_t v___x_5333_; size_t v___x_5334_; uint8_t v___x_5335_; 
v___x_5333_ = ((size_t)0ULL);
v___x_5334_ = lean_usize_of_nat(v___x_5330_);
v___x_5335_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__3(v_fixedParamPerms_5327_, v_perms_5328_, v___x_5333_, v___x_5334_);
lean_dec_ref(v_perms_5328_);
if (v___x_5335_ == 0)
{
return v___x_5331_;
}
else
{
uint8_t v___x_5336_; 
v___x_5336_ = 0;
return v___x_5336_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerms_fixedArePrefix___boxed(lean_object* v_fixedParamPerms_5337_){
_start:
{
uint8_t v_res_5338_; lean_object* v_r_5339_; 
v_res_5338_ = l_Lean_Elab_FixedParamPerms_fixedArePrefix(v_fixedParamPerms_5337_);
v_r_5339_ = lean_box(v_res_5338_);
return v_r_5339_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2(lean_object* v_xs_5340_, lean_object* v_ys_5341_, lean_object* v_hsz_5342_, lean_object* v_x_5343_, lean_object* v_x_5344_){
_start:
{
uint8_t v___x_5345_; 
v___x_5345_ = l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg(v_xs_5340_, v_ys_5341_, v_x_5343_);
return v___x_5345_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___boxed(lean_object* v_xs_5346_, lean_object* v_ys_5347_, lean_object* v_hsz_5348_, lean_object* v_x_5349_, lean_object* v_x_5350_){
_start:
{
uint8_t v_res_5351_; lean_object* v_r_5352_; 
v_res_5351_ = l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2(v_xs_5346_, v_ys_5347_, v_hsz_5348_, v_x_5349_, v_x_5350_);
lean_dec_ref(v_ys_5347_);
lean_dec_ref(v_xs_5346_);
v_r_5352_ = lean_box(v_res_5351_);
return v_r_5352_;
}
}
static lean_object* _init_l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0___closed__0(void){
_start:
{
lean_object* v___x_5353_; lean_object* v___x_5354_; 
v___x_5353_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_5354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5354_, 0, v___x_5353_);
lean_ctor_set(v___x_5354_, 1, v___x_5353_);
return v___x_5354_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0(lean_object* v_msg_5355_){
_start:
{
lean_object* v___f_5356_; lean_object* v___f_5357_; lean_object* v___f_5358_; lean_object* v___f_5359_; lean_object* v___f_5360_; lean_object* v___f_5361_; lean_object* v___f_5362_; lean_object* v___x_5363_; lean_object* v___x_5364_; lean_object* v___x_5365_; lean_object* v___x_5366_; lean_object* v___x_5367_; lean_object* v___x_5368_; lean_object* v___x_5369_; lean_object* v___x_5370_; 
v___f_5356_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__0));
v___f_5357_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__1));
v___f_5358_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__2));
v___f_5359_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__3));
v___f_5360_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__4));
v___f_5361_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__5));
v___f_5362_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__6));
v___x_5363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5363_, 0, v___f_5356_);
lean_ctor_set(v___x_5363_, 1, v___f_5357_);
v___x_5364_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5364_, 0, v___x_5363_);
lean_ctor_set(v___x_5364_, 1, v___f_5358_);
lean_ctor_set(v___x_5364_, 2, v___f_5359_);
lean_ctor_set(v___x_5364_, 3, v___f_5360_);
lean_ctor_set(v___x_5364_, 4, v___f_5361_);
v___x_5365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5365_, 0, v___x_5364_);
lean_ctor_set(v___x_5365_, 1, v___f_5362_);
v___x_5366_ = ((lean_object*)(l_Lean_Elab_instInhabitedFixedParamPerms_default));
v___x_5367_ = lean_obj_once(&l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0___closed__0, &l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0___closed__0_once, _init_l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0___closed__0);
v___x_5368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5368_, 0, v___x_5366_);
lean_ctor_set(v___x_5368_, 1, v___x_5367_);
v___x_5369_ = l_instInhabitedOfMonad___redArg(v___x_5365_, v___x_5368_);
v___x_5370_ = lean_panic_fn_borrowed(v___x_5369_, v_msg_5355_);
lean_dec(v___x_5369_);
return v___x_5370_;
}
}
static lean_object* _init_l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3___closed__0(void){
_start:
{
lean_object* v___x_5371_; lean_object* v___x_5372_; 
v___x_5371_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_5372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5372_, 0, v___x_5371_);
return v___x_5372_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3(lean_object* v_msg_5373_){
_start:
{
lean_object* v___f_5374_; lean_object* v___f_5375_; lean_object* v___f_5376_; lean_object* v___f_5377_; lean_object* v___f_5378_; lean_object* v___f_5379_; lean_object* v___f_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; lean_object* v___x_5386_; 
v___f_5374_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__0));
v___f_5375_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__1));
v___f_5376_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__2));
v___f_5377_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__3));
v___f_5378_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__4));
v___f_5379_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__5));
v___f_5380_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__6));
v___x_5381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5381_, 0, v___f_5374_);
lean_ctor_set(v___x_5381_, 1, v___f_5375_);
v___x_5382_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5382_, 0, v___x_5381_);
lean_ctor_set(v___x_5382_, 1, v___f_5376_);
lean_ctor_set(v___x_5382_, 2, v___f_5377_);
lean_ctor_set(v___x_5382_, 3, v___f_5378_);
lean_ctor_set(v___x_5382_, 4, v___f_5379_);
v___x_5383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5383_, 0, v___x_5382_);
lean_ctor_set(v___x_5383_, 1, v___f_5380_);
v___x_5384_ = lean_obj_once(&l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3___closed__0, &l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3___closed__0_once, _init_l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3___closed__0);
v___x_5385_ = l_instInhabitedOfMonad___redArg(v___x_5383_, v___x_5384_);
v___x_5386_ = lean_panic_fn_borrowed(v___x_5385_, v_msg_5373_);
lean_dec(v___x_5385_);
return v___x_5386_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__5(lean_object* v___x_5387_, lean_object* v___x_5388_, lean_object* v___x_5389_, lean_object* v_as_5390_, size_t v_sz_5391_, size_t v_i_5392_, lean_object* v_b_5393_){
_start:
{
lean_object* v_a_5395_; uint8_t v___x_5399_; 
v___x_5399_ = lean_usize_dec_lt(v_i_5392_, v_sz_5391_);
if (v___x_5399_ == 0)
{
return v_b_5393_;
}
else
{
lean_object* v_fst_5400_; lean_object* v_snd_5401_; lean_object* v___x_5403_; uint8_t v_isShared_5404_; uint8_t v_isSharedCheck_5426_; 
v_fst_5400_ = lean_ctor_get(v_b_5393_, 0);
v_snd_5401_ = lean_ctor_get(v_b_5393_, 1);
v_isSharedCheck_5426_ = !lean_is_exclusive(v_b_5393_);
if (v_isSharedCheck_5426_ == 0)
{
v___x_5403_ = v_b_5393_;
v_isShared_5404_ = v_isSharedCheck_5426_;
goto v_resetjp_5402_;
}
else
{
lean_inc(v_snd_5401_);
lean_inc(v_fst_5400_);
lean_dec(v_b_5393_);
v___x_5403_ = lean_box(0);
v_isShared_5404_ = v_isSharedCheck_5426_;
goto v_resetjp_5402_;
}
v_resetjp_5402_:
{
lean_object* v___x_5405_; lean_object* v_a_5406_; lean_object* v___x_5407_; 
v___x_5405_ = lean_box(0);
v_a_5406_ = lean_array_uget_borrowed(v_as_5390_, v_i_5392_);
v___x_5407_ = lean_array_get_borrowed(v___x_5405_, v___x_5387_, v_a_5406_);
if (lean_obj_tag(v___x_5407_) == 1)
{
lean_object* v_val_5408_; uint8_t v___x_5409_; lean_object* v___x_5410_; lean_object* v___x_5411_; uint8_t v___x_5412_; 
v_val_5408_ = lean_ctor_get(v___x_5407_, 0);
v___x_5409_ = 0;
v___x_5410_ = lean_box(v___x_5409_);
v___x_5411_ = lean_array_get(v___x_5410_, v_fst_5400_, v_val_5408_);
lean_dec(v___x_5410_);
v___x_5412_ = lean_unbox(v___x_5411_);
lean_dec(v___x_5411_);
if (v___x_5412_ == 0)
{
uint8_t v_changed_5413_; lean_object* v___x_5414_; lean_object* v___x_5415_; lean_object* v___x_5416_; lean_object* v___x_5418_; 
lean_dec(v_snd_5401_);
v_changed_5413_ = lean_nat_dec_eq(v___x_5388_, v___x_5389_);
v___x_5414_ = lean_box(v_changed_5413_);
v___x_5415_ = lean_array_set(v_fst_5400_, v_val_5408_, v___x_5414_);
v___x_5416_ = lean_box(v_changed_5413_);
if (v_isShared_5404_ == 0)
{
lean_ctor_set(v___x_5403_, 1, v___x_5416_);
lean_ctor_set(v___x_5403_, 0, v___x_5415_);
v___x_5418_ = v___x_5403_;
goto v_reusejp_5417_;
}
else
{
lean_object* v_reuseFailAlloc_5419_; 
v_reuseFailAlloc_5419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5419_, 0, v___x_5415_);
lean_ctor_set(v_reuseFailAlloc_5419_, 1, v___x_5416_);
v___x_5418_ = v_reuseFailAlloc_5419_;
goto v_reusejp_5417_;
}
v_reusejp_5417_:
{
v_a_5395_ = v___x_5418_;
goto v___jp_5394_;
}
}
else
{
lean_object* v___x_5421_; 
if (v_isShared_5404_ == 0)
{
v___x_5421_ = v___x_5403_;
goto v_reusejp_5420_;
}
else
{
lean_object* v_reuseFailAlloc_5422_; 
v_reuseFailAlloc_5422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5422_, 0, v_fst_5400_);
lean_ctor_set(v_reuseFailAlloc_5422_, 1, v_snd_5401_);
v___x_5421_ = v_reuseFailAlloc_5422_;
goto v_reusejp_5420_;
}
v_reusejp_5420_:
{
v_a_5395_ = v___x_5421_;
goto v___jp_5394_;
}
}
}
else
{
lean_object* v___x_5424_; 
if (v_isShared_5404_ == 0)
{
v___x_5424_ = v___x_5403_;
goto v_reusejp_5423_;
}
else
{
lean_object* v_reuseFailAlloc_5425_; 
v_reuseFailAlloc_5425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5425_, 0, v_fst_5400_);
lean_ctor_set(v_reuseFailAlloc_5425_, 1, v_snd_5401_);
v___x_5424_ = v_reuseFailAlloc_5425_;
goto v_reusejp_5423_;
}
v_reusejp_5423_:
{
v_a_5395_ = v___x_5424_;
goto v___jp_5394_;
}
}
}
}
v___jp_5394_:
{
size_t v___x_5396_; size_t v___x_5397_; 
v___x_5396_ = ((size_t)1ULL);
v___x_5397_ = lean_usize_add(v_i_5392_, v___x_5396_);
v_i_5392_ = v___x_5397_;
v_b_5393_ = v_a_5395_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__5___boxed(lean_object* v___x_5427_, lean_object* v___x_5428_, lean_object* v___x_5429_, lean_object* v_as_5430_, lean_object* v_sz_5431_, lean_object* v_i_5432_, lean_object* v_b_5433_){
_start:
{
size_t v_sz_boxed_5434_; size_t v_i_boxed_5435_; lean_object* v_res_5436_; 
v_sz_boxed_5434_ = lean_unbox_usize(v_sz_5431_);
lean_dec(v_sz_5431_);
v_i_boxed_5435_ = lean_unbox_usize(v_i_5432_);
lean_dec(v_i_5432_);
v_res_5436_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__5(v___x_5427_, v___x_5428_, v___x_5429_, v_as_5430_, v_sz_boxed_5434_, v_i_boxed_5435_, v_b_5433_);
lean_dec_ref(v_as_5430_);
lean_dec(v___x_5429_);
lean_dec(v___x_5428_);
lean_dec_ref(v___x_5427_);
return v_res_5436_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg(lean_object* v_upperBound_5437_, lean_object* v___x_5438_, lean_object* v_fixedParamPerms_5439_, lean_object* v_next_5440_, lean_object* v___x_5441_, lean_object* v___x_5442_, lean_object* v_a_5443_, lean_object* v_b_5444_){
_start:
{
lean_object* v_a_5446_; uint8_t v___x_5450_; 
v___x_5450_ = lean_nat_dec_lt(v_a_5443_, v_upperBound_5437_);
if (v___x_5450_ == 0)
{
lean_dec(v_a_5443_);
return v_b_5444_;
}
else
{
lean_object* v_fst_5451_; lean_object* v_snd_5452_; lean_object* v___x_5454_; uint8_t v_isShared_5455_; uint8_t v_isSharedCheck_5487_; 
v_fst_5451_ = lean_ctor_get(v_b_5444_, 0);
v_snd_5452_ = lean_ctor_get(v_b_5444_, 1);
v_isSharedCheck_5487_ = !lean_is_exclusive(v_b_5444_);
if (v_isSharedCheck_5487_ == 0)
{
v___x_5454_ = v_b_5444_;
v_isShared_5455_ = v_isSharedCheck_5487_;
goto v_resetjp_5453_;
}
else
{
lean_inc(v_snd_5452_);
lean_inc(v_fst_5451_);
lean_dec(v_b_5444_);
v___x_5454_ = lean_box(0);
v_isShared_5455_ = v_isSharedCheck_5487_;
goto v_resetjp_5453_;
}
v_resetjp_5453_:
{
lean_object* v___x_5456_; 
v___x_5456_ = lean_array_fget_borrowed(v___x_5438_, v_a_5443_);
if (lean_obj_tag(v___x_5456_) == 1)
{
lean_object* v_val_5457_; uint8_t v___x_5458_; lean_object* v___x_5459_; lean_object* v___x_5460_; uint8_t v___x_5461_; 
v_val_5457_ = lean_ctor_get(v___x_5456_, 0);
v___x_5458_ = 0;
v___x_5459_ = lean_box(v___x_5458_);
v___x_5460_ = lean_array_get(v___x_5459_, v_fst_5451_, v_val_5457_);
lean_dec(v___x_5459_);
v___x_5461_ = lean_unbox(v___x_5460_);
lean_dec(v___x_5460_);
if (v___x_5461_ == 0)
{
lean_object* v___x_5463_; 
if (v_isShared_5455_ == 0)
{
v___x_5463_ = v___x_5454_;
goto v_reusejp_5462_;
}
else
{
lean_object* v_reuseFailAlloc_5464_; 
v_reuseFailAlloc_5464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5464_, 0, v_fst_5451_);
lean_ctor_set(v_reuseFailAlloc_5464_, 1, v_snd_5452_);
v___x_5463_ = v_reuseFailAlloc_5464_;
goto v_reusejp_5462_;
}
v_reusejp_5462_:
{
v_a_5446_ = v___x_5463_;
goto v___jp_5445_;
}
}
else
{
lean_object* v_revDeps_5465_; lean_object* v___x_5466_; lean_object* v___x_5467_; lean_object* v___x_5468_; lean_object* v___x_5470_; 
v_revDeps_5465_ = lean_ctor_get(v_fixedParamPerms_5439_, 2);
v___x_5466_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_5467_ = lean_array_get_borrowed(v___x_5466_, v_revDeps_5465_, v_next_5440_);
v___x_5468_ = lean_array_get_borrowed(v___x_5466_, v___x_5467_, v_a_5443_);
if (v_isShared_5455_ == 0)
{
v___x_5470_ = v___x_5454_;
goto v_reusejp_5469_;
}
else
{
lean_object* v_reuseFailAlloc_5483_; 
v_reuseFailAlloc_5483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5483_, 0, v_fst_5451_);
lean_ctor_set(v_reuseFailAlloc_5483_, 1, v_snd_5452_);
v___x_5470_ = v_reuseFailAlloc_5483_;
goto v_reusejp_5469_;
}
v_reusejp_5469_:
{
size_t v_sz_5471_; size_t v___x_5472_; lean_object* v___x_5473_; lean_object* v_fst_5474_; lean_object* v_snd_5475_; lean_object* v___x_5477_; uint8_t v_isShared_5478_; uint8_t v_isSharedCheck_5482_; 
v_sz_5471_ = lean_array_size(v___x_5468_);
v___x_5472_ = ((size_t)0ULL);
v___x_5473_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__5(v___x_5438_, v___x_5441_, v___x_5442_, v___x_5468_, v_sz_5471_, v___x_5472_, v___x_5470_);
v_fst_5474_ = lean_ctor_get(v___x_5473_, 0);
v_snd_5475_ = lean_ctor_get(v___x_5473_, 1);
v_isSharedCheck_5482_ = !lean_is_exclusive(v___x_5473_);
if (v_isSharedCheck_5482_ == 0)
{
v___x_5477_ = v___x_5473_;
v_isShared_5478_ = v_isSharedCheck_5482_;
goto v_resetjp_5476_;
}
else
{
lean_inc(v_snd_5475_);
lean_inc(v_fst_5474_);
lean_dec(v___x_5473_);
v___x_5477_ = lean_box(0);
v_isShared_5478_ = v_isSharedCheck_5482_;
goto v_resetjp_5476_;
}
v_resetjp_5476_:
{
lean_object* v___x_5480_; 
if (v_isShared_5478_ == 0)
{
v___x_5480_ = v___x_5477_;
goto v_reusejp_5479_;
}
else
{
lean_object* v_reuseFailAlloc_5481_; 
v_reuseFailAlloc_5481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5481_, 0, v_fst_5474_);
lean_ctor_set(v_reuseFailAlloc_5481_, 1, v_snd_5475_);
v___x_5480_ = v_reuseFailAlloc_5481_;
goto v_reusejp_5479_;
}
v_reusejp_5479_:
{
v_a_5446_ = v___x_5480_;
goto v___jp_5445_;
}
}
}
}
}
else
{
lean_object* v___x_5485_; 
if (v_isShared_5455_ == 0)
{
v___x_5485_ = v___x_5454_;
goto v_reusejp_5484_;
}
else
{
lean_object* v_reuseFailAlloc_5486_; 
v_reuseFailAlloc_5486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5486_, 0, v_fst_5451_);
lean_ctor_set(v_reuseFailAlloc_5486_, 1, v_snd_5452_);
v___x_5485_ = v_reuseFailAlloc_5486_;
goto v_reusejp_5484_;
}
v_reusejp_5484_:
{
v_a_5446_ = v___x_5485_;
goto v___jp_5445_;
}
}
}
}
v___jp_5445_:
{
lean_object* v___x_5447_; lean_object* v___x_5448_; 
v___x_5447_ = lean_unsigned_to_nat(1u);
v___x_5448_ = lean_nat_add(v_a_5443_, v___x_5447_);
lean_dec(v_a_5443_);
v_a_5443_ = v___x_5448_;
v_b_5444_ = v_a_5446_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg___boxed(lean_object* v_upperBound_5488_, lean_object* v___x_5489_, lean_object* v_fixedParamPerms_5490_, lean_object* v_next_5491_, lean_object* v___x_5492_, lean_object* v___x_5493_, lean_object* v_a_5494_, lean_object* v_b_5495_){
_start:
{
lean_object* v_res_5496_; 
v_res_5496_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg(v_upperBound_5488_, v___x_5489_, v_fixedParamPerms_5490_, v_next_5491_, v___x_5492_, v___x_5493_, v_a_5494_, v_b_5495_);
lean_dec(v___x_5493_);
lean_dec(v___x_5492_);
lean_dec(v_next_5491_);
lean_dec_ref(v_fixedParamPerms_5490_);
lean_dec_ref(v___x_5489_);
lean_dec(v_upperBound_5488_);
return v_res_5496_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg(lean_object* v_upperBound_5497_, lean_object* v___x_5498_, lean_object* v_fixedParamPerms_5499_, lean_object* v___x_5500_, lean_object* v___x_5501_, lean_object* v_a_5502_, lean_object* v_b_5503_){
_start:
{
uint8_t v___x_5504_; 
v___x_5504_ = lean_nat_dec_lt(v_a_5502_, v_upperBound_5497_);
if (v___x_5504_ == 0)
{
lean_dec(v_a_5502_);
return v_b_5503_;
}
else
{
lean_object* v_fst_5505_; lean_object* v_snd_5506_; lean_object* v___x_5508_; uint8_t v_isShared_5509_; uint8_t v_isSharedCheck_5529_; 
v_fst_5505_ = lean_ctor_get(v_b_5503_, 0);
v_snd_5506_ = lean_ctor_get(v_b_5503_, 1);
v_isSharedCheck_5529_ = !lean_is_exclusive(v_b_5503_);
if (v_isSharedCheck_5529_ == 0)
{
v___x_5508_ = v_b_5503_;
v_isShared_5509_ = v_isSharedCheck_5529_;
goto v_resetjp_5507_;
}
else
{
lean_inc(v_snd_5506_);
lean_inc(v_fst_5505_);
lean_dec(v_b_5503_);
v___x_5508_ = lean_box(0);
v_isShared_5509_ = v_isSharedCheck_5529_;
goto v_resetjp_5507_;
}
v_resetjp_5507_:
{
lean_object* v___x_5510_; lean_object* v___x_5511_; lean_object* v___x_5512_; lean_object* v___x_5514_; 
v___x_5510_ = lean_array_fget_borrowed(v___x_5498_, v_a_5502_);
v___x_5511_ = lean_array_get_size(v___x_5510_);
v___x_5512_ = lean_unsigned_to_nat(0u);
if (v_isShared_5509_ == 0)
{
v___x_5514_ = v___x_5508_;
goto v_reusejp_5513_;
}
else
{
lean_object* v_reuseFailAlloc_5528_; 
v_reuseFailAlloc_5528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5528_, 0, v_fst_5505_);
lean_ctor_set(v_reuseFailAlloc_5528_, 1, v_snd_5506_);
v___x_5514_ = v_reuseFailAlloc_5528_;
goto v_reusejp_5513_;
}
v_reusejp_5513_:
{
lean_object* v___x_5515_; lean_object* v_fst_5516_; lean_object* v_snd_5517_; lean_object* v___x_5519_; uint8_t v_isShared_5520_; uint8_t v_isSharedCheck_5527_; 
v___x_5515_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg(v___x_5511_, v___x_5510_, v_fixedParamPerms_5499_, v_a_5502_, v___x_5500_, v___x_5501_, v___x_5512_, v___x_5514_);
v_fst_5516_ = lean_ctor_get(v___x_5515_, 0);
v_snd_5517_ = lean_ctor_get(v___x_5515_, 1);
v_isSharedCheck_5527_ = !lean_is_exclusive(v___x_5515_);
if (v_isSharedCheck_5527_ == 0)
{
v___x_5519_ = v___x_5515_;
v_isShared_5520_ = v_isSharedCheck_5527_;
goto v_resetjp_5518_;
}
else
{
lean_inc(v_snd_5517_);
lean_inc(v_fst_5516_);
lean_dec(v___x_5515_);
v___x_5519_ = lean_box(0);
v_isShared_5520_ = v_isSharedCheck_5527_;
goto v_resetjp_5518_;
}
v_resetjp_5518_:
{
lean_object* v___x_5522_; 
if (v_isShared_5520_ == 0)
{
v___x_5522_ = v___x_5519_;
goto v_reusejp_5521_;
}
else
{
lean_object* v_reuseFailAlloc_5526_; 
v_reuseFailAlloc_5526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5526_, 0, v_fst_5516_);
lean_ctor_set(v_reuseFailAlloc_5526_, 1, v_snd_5517_);
v___x_5522_ = v_reuseFailAlloc_5526_;
goto v_reusejp_5521_;
}
v_reusejp_5521_:
{
lean_object* v___x_5523_; lean_object* v___x_5524_; 
v___x_5523_ = lean_unsigned_to_nat(1u);
v___x_5524_ = lean_nat_add(v_a_5502_, v___x_5523_);
lean_dec(v_a_5502_);
v_a_5502_ = v___x_5524_;
v_b_5503_ = v___x_5522_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg___boxed(lean_object* v_upperBound_5530_, lean_object* v___x_5531_, lean_object* v_fixedParamPerms_5532_, lean_object* v___x_5533_, lean_object* v___x_5534_, lean_object* v_a_5535_, lean_object* v_b_5536_){
_start:
{
lean_object* v_res_5537_; 
v_res_5537_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg(v_upperBound_5530_, v___x_5531_, v_fixedParamPerms_5532_, v___x_5533_, v___x_5534_, v_a_5535_, v_b_5536_);
lean_dec(v___x_5534_);
lean_dec(v___x_5533_);
lean_dec_ref(v_fixedParamPerms_5532_);
lean_dec_ref(v___x_5531_);
lean_dec(v_upperBound_5530_);
return v_res_5537_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg(lean_object* v_upperBound_5538_, lean_object* v___x_5539_, lean_object* v___x_5540_, lean_object* v___x_5541_, lean_object* v_fixedParamPerms_5542_, lean_object* v_a_5543_, lean_object* v_b_5544_){
_start:
{
uint8_t v___x_5545_; 
v___x_5545_ = lean_nat_dec_lt(v_a_5543_, v_upperBound_5538_);
if (v___x_5545_ == 0)
{
return v_b_5544_;
}
else
{
lean_object* v_fst_5546_; lean_object* v_snd_5547_; lean_object* v___x_5549_; uint8_t v_isShared_5550_; uint8_t v_isSharedCheck_5570_; 
v_fst_5546_ = lean_ctor_get(v_b_5544_, 0);
v_snd_5547_ = lean_ctor_get(v_b_5544_, 1);
v_isSharedCheck_5570_ = !lean_is_exclusive(v_b_5544_);
if (v_isSharedCheck_5570_ == 0)
{
v___x_5549_ = v_b_5544_;
v_isShared_5550_ = v_isSharedCheck_5570_;
goto v_resetjp_5548_;
}
else
{
lean_inc(v_snd_5547_);
lean_inc(v_fst_5546_);
lean_dec(v_b_5544_);
v___x_5549_ = lean_box(0);
v_isShared_5550_ = v_isSharedCheck_5570_;
goto v_resetjp_5548_;
}
v_resetjp_5548_:
{
lean_object* v___x_5551_; lean_object* v___x_5552_; lean_object* v___x_5553_; lean_object* v___x_5555_; 
v___x_5551_ = lean_array_fget_borrowed(v___x_5539_, v_a_5543_);
v___x_5552_ = lean_array_get_size(v___x_5551_);
v___x_5553_ = lean_unsigned_to_nat(0u);
if (v_isShared_5550_ == 0)
{
v___x_5555_ = v___x_5549_;
goto v_reusejp_5554_;
}
else
{
lean_object* v_reuseFailAlloc_5569_; 
v_reuseFailAlloc_5569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5569_, 0, v_fst_5546_);
lean_ctor_set(v_reuseFailAlloc_5569_, 1, v_snd_5547_);
v___x_5555_ = v_reuseFailAlloc_5569_;
goto v_reusejp_5554_;
}
v_reusejp_5554_:
{
lean_object* v___x_5556_; lean_object* v_fst_5557_; lean_object* v_snd_5558_; lean_object* v___x_5560_; uint8_t v_isShared_5561_; uint8_t v_isSharedCheck_5568_; 
v___x_5556_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg(v___x_5552_, v___x_5551_, v_fixedParamPerms_5542_, v_a_5543_, v___x_5540_, v___x_5541_, v___x_5553_, v___x_5555_);
v_fst_5557_ = lean_ctor_get(v___x_5556_, 0);
v_snd_5558_ = lean_ctor_get(v___x_5556_, 1);
v_isSharedCheck_5568_ = !lean_is_exclusive(v___x_5556_);
if (v_isSharedCheck_5568_ == 0)
{
v___x_5560_ = v___x_5556_;
v_isShared_5561_ = v_isSharedCheck_5568_;
goto v_resetjp_5559_;
}
else
{
lean_inc(v_snd_5558_);
lean_inc(v_fst_5557_);
lean_dec(v___x_5556_);
v___x_5560_ = lean_box(0);
v_isShared_5561_ = v_isSharedCheck_5568_;
goto v_resetjp_5559_;
}
v_resetjp_5559_:
{
lean_object* v___x_5563_; 
if (v_isShared_5561_ == 0)
{
v___x_5563_ = v___x_5560_;
goto v_reusejp_5562_;
}
else
{
lean_object* v_reuseFailAlloc_5567_; 
v_reuseFailAlloc_5567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5567_, 0, v_fst_5557_);
lean_ctor_set(v_reuseFailAlloc_5567_, 1, v_snd_5558_);
v___x_5563_ = v_reuseFailAlloc_5567_;
goto v_reusejp_5562_;
}
v_reusejp_5562_:
{
lean_object* v___x_5564_; lean_object* v___x_5565_; lean_object* v___x_5566_; 
v___x_5564_ = lean_unsigned_to_nat(1u);
v___x_5565_ = lean_nat_add(v_a_5543_, v___x_5564_);
v___x_5566_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg(v_upperBound_5538_, v___x_5539_, v_fixedParamPerms_5542_, v___x_5540_, v___x_5541_, v___x_5565_, v___x_5563_);
return v___x_5566_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg___boxed(lean_object* v_upperBound_5571_, lean_object* v___x_5572_, lean_object* v___x_5573_, lean_object* v___x_5574_, lean_object* v_fixedParamPerms_5575_, lean_object* v_a_5576_, lean_object* v_b_5577_){
_start:
{
lean_object* v_res_5578_; 
v_res_5578_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg(v_upperBound_5571_, v___x_5572_, v___x_5573_, v___x_5574_, v_fixedParamPerms_5575_, v_a_5576_, v_b_5577_);
lean_dec(v_a_5576_);
lean_dec_ref(v_fixedParamPerms_5575_);
lean_dec(v___x_5574_);
lean_dec(v___x_5573_);
lean_dec_ref(v___x_5572_);
lean_dec(v_upperBound_5571_);
return v_res_5578_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg(lean_object* v___x_5579_, lean_object* v___x_5580_, lean_object* v___x_5581_, lean_object* v_fixedParamPerms_5582_, lean_object* v_a_5583_){
_start:
{
lean_object* v_snd_5584_; uint8_t v___x_5585_; 
v_snd_5584_ = lean_ctor_get(v_a_5583_, 1);
v___x_5585_ = lean_unbox(v_snd_5584_);
if (v___x_5585_ == 0)
{
lean_object* v_fst_5586_; lean_object* v___x_5588_; uint8_t v_isShared_5589_; uint8_t v_isSharedCheck_5593_; 
lean_inc(v_snd_5584_);
v_fst_5586_ = lean_ctor_get(v_a_5583_, 0);
v_isSharedCheck_5593_ = !lean_is_exclusive(v_a_5583_);
if (v_isSharedCheck_5593_ == 0)
{
lean_object* v_unused_5594_; 
v_unused_5594_ = lean_ctor_get(v_a_5583_, 1);
lean_dec(v_unused_5594_);
v___x_5588_ = v_a_5583_;
v_isShared_5589_ = v_isSharedCheck_5593_;
goto v_resetjp_5587_;
}
else
{
lean_inc(v_fst_5586_);
lean_dec(v_a_5583_);
v___x_5588_ = lean_box(0);
v_isShared_5589_ = v_isSharedCheck_5593_;
goto v_resetjp_5587_;
}
v_resetjp_5587_:
{
lean_object* v___x_5591_; 
if (v_isShared_5589_ == 0)
{
v___x_5591_ = v___x_5588_;
goto v_reusejp_5590_;
}
else
{
lean_object* v_reuseFailAlloc_5592_; 
v_reuseFailAlloc_5592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5592_, 0, v_fst_5586_);
lean_ctor_set(v_reuseFailAlloc_5592_, 1, v_snd_5584_);
v___x_5591_ = v_reuseFailAlloc_5592_;
goto v_reusejp_5590_;
}
v_reusejp_5590_:
{
return v___x_5591_;
}
}
}
else
{
lean_object* v_fst_5595_; lean_object* v___x_5597_; uint8_t v_isShared_5598_; uint8_t v_isSharedCheck_5616_; 
v_fst_5595_ = lean_ctor_get(v_a_5583_, 0);
v_isSharedCheck_5616_ = !lean_is_exclusive(v_a_5583_);
if (v_isSharedCheck_5616_ == 0)
{
lean_object* v_unused_5617_; 
v_unused_5617_ = lean_ctor_get(v_a_5583_, 1);
lean_dec(v_unused_5617_);
v___x_5597_ = v_a_5583_;
v_isShared_5598_ = v_isSharedCheck_5616_;
goto v_resetjp_5596_;
}
else
{
lean_inc(v_fst_5595_);
lean_dec(v_a_5583_);
v___x_5597_ = lean_box(0);
v_isShared_5598_ = v_isSharedCheck_5616_;
goto v_resetjp_5596_;
}
v_resetjp_5596_:
{
uint8_t v_changed_5599_; lean_object* v___x_5600_; lean_object* v___x_5601_; lean_object* v___x_5603_; 
v_changed_5599_ = 0;
v___x_5600_ = lean_unsigned_to_nat(0u);
v___x_5601_ = lean_box(v_changed_5599_);
if (v_isShared_5598_ == 0)
{
lean_ctor_set(v___x_5597_, 1, v___x_5601_);
v___x_5603_ = v___x_5597_;
goto v_reusejp_5602_;
}
else
{
lean_object* v_reuseFailAlloc_5615_; 
v_reuseFailAlloc_5615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5615_, 0, v_fst_5595_);
lean_ctor_set(v_reuseFailAlloc_5615_, 1, v___x_5601_);
v___x_5603_ = v_reuseFailAlloc_5615_;
goto v_reusejp_5602_;
}
v_reusejp_5602_:
{
lean_object* v___x_5604_; lean_object* v_fst_5605_; lean_object* v_snd_5606_; lean_object* v___x_5608_; uint8_t v_isShared_5609_; uint8_t v_isSharedCheck_5614_; 
v___x_5604_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg(v___x_5579_, v___x_5580_, v___x_5581_, v___x_5579_, v_fixedParamPerms_5582_, v___x_5600_, v___x_5603_);
v_fst_5605_ = lean_ctor_get(v___x_5604_, 0);
v_snd_5606_ = lean_ctor_get(v___x_5604_, 1);
v_isSharedCheck_5614_ = !lean_is_exclusive(v___x_5604_);
if (v_isSharedCheck_5614_ == 0)
{
v___x_5608_ = v___x_5604_;
v_isShared_5609_ = v_isSharedCheck_5614_;
goto v_resetjp_5607_;
}
else
{
lean_inc(v_snd_5606_);
lean_inc(v_fst_5605_);
lean_dec(v___x_5604_);
v___x_5608_ = lean_box(0);
v_isShared_5609_ = v_isSharedCheck_5614_;
goto v_resetjp_5607_;
}
v_resetjp_5607_:
{
lean_object* v___x_5611_; 
if (v_isShared_5609_ == 0)
{
v___x_5611_ = v___x_5608_;
goto v_reusejp_5610_;
}
else
{
lean_object* v_reuseFailAlloc_5613_; 
v_reuseFailAlloc_5613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5613_, 0, v_fst_5605_);
lean_ctor_set(v_reuseFailAlloc_5613_, 1, v_snd_5606_);
v___x_5611_ = v_reuseFailAlloc_5613_;
goto v_reusejp_5610_;
}
v_reusejp_5610_:
{
v_a_5583_ = v___x_5611_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg___boxed(lean_object* v___x_5618_, lean_object* v___x_5619_, lean_object* v___x_5620_, lean_object* v_fixedParamPerms_5621_, lean_object* v_a_5622_){
_start:
{
lean_object* v_res_5623_; 
v_res_5623_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg(v___x_5618_, v___x_5619_, v___x_5620_, v_fixedParamPerms_5621_, v_a_5622_);
lean_dec_ref(v_fixedParamPerms_5621_);
lean_dec(v___x_5620_);
lean_dec_ref(v___x_5619_);
lean_dec(v___x_5618_);
return v_res_5623_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg(lean_object* v_upperBound_5624_, lean_object* v_a_5625_, lean_object* v_b_5626_){
_start:
{
lean_object* v_a_5628_; uint8_t v___x_5632_; 
v___x_5632_ = lean_nat_dec_lt(v_a_5625_, v_upperBound_5624_);
if (v___x_5632_ == 0)
{
lean_dec(v_a_5625_);
return v_b_5626_;
}
else
{
lean_object* v_snd_5633_; lean_object* v_snd_5634_; lean_object* v_snd_5635_; lean_object* v_snd_5636_; lean_object* v_fst_5637_; lean_object* v___x_5639_; uint8_t v_isShared_5640_; uint8_t v_isSharedCheck_5749_; 
v_snd_5633_ = lean_ctor_get(v_b_5626_, 1);
lean_inc(v_snd_5633_);
v_snd_5634_ = lean_ctor_get(v_snd_5633_, 1);
lean_inc(v_snd_5634_);
v_snd_5635_ = lean_ctor_get(v_snd_5634_, 1);
lean_inc(v_snd_5635_);
v_snd_5636_ = lean_ctor_get(v_snd_5635_, 1);
lean_inc(v_snd_5636_);
v_fst_5637_ = lean_ctor_get(v_b_5626_, 0);
v_isSharedCheck_5749_ = !lean_is_exclusive(v_b_5626_);
if (v_isSharedCheck_5749_ == 0)
{
lean_object* v_unused_5750_; 
v_unused_5750_ = lean_ctor_get(v_b_5626_, 1);
lean_dec(v_unused_5750_);
v___x_5639_ = v_b_5626_;
v_isShared_5640_ = v_isSharedCheck_5749_;
goto v_resetjp_5638_;
}
else
{
lean_inc(v_fst_5637_);
lean_dec(v_b_5626_);
v___x_5639_ = lean_box(0);
v_isShared_5640_ = v_isSharedCheck_5749_;
goto v_resetjp_5638_;
}
v_resetjp_5638_:
{
lean_object* v_fst_5641_; lean_object* v___x_5643_; uint8_t v_isShared_5644_; uint8_t v_isSharedCheck_5747_; 
v_fst_5641_ = lean_ctor_get(v_snd_5633_, 0);
v_isSharedCheck_5747_ = !lean_is_exclusive(v_snd_5633_);
if (v_isSharedCheck_5747_ == 0)
{
lean_object* v_unused_5748_; 
v_unused_5748_ = lean_ctor_get(v_snd_5633_, 1);
lean_dec(v_unused_5748_);
v___x_5643_ = v_snd_5633_;
v_isShared_5644_ = v_isSharedCheck_5747_;
goto v_resetjp_5642_;
}
else
{
lean_inc(v_fst_5641_);
lean_dec(v_snd_5633_);
v___x_5643_ = lean_box(0);
v_isShared_5644_ = v_isSharedCheck_5747_;
goto v_resetjp_5642_;
}
v_resetjp_5642_:
{
lean_object* v_fst_5645_; lean_object* v___x_5647_; uint8_t v_isShared_5648_; uint8_t v_isSharedCheck_5745_; 
v_fst_5645_ = lean_ctor_get(v_snd_5634_, 0);
v_isSharedCheck_5745_ = !lean_is_exclusive(v_snd_5634_);
if (v_isSharedCheck_5745_ == 0)
{
lean_object* v_unused_5746_; 
v_unused_5746_ = lean_ctor_get(v_snd_5634_, 1);
lean_dec(v_unused_5746_);
v___x_5647_ = v_snd_5634_;
v_isShared_5648_ = v_isSharedCheck_5745_;
goto v_resetjp_5646_;
}
else
{
lean_inc(v_fst_5645_);
lean_dec(v_snd_5634_);
v___x_5647_ = lean_box(0);
v_isShared_5648_ = v_isSharedCheck_5745_;
goto v_resetjp_5646_;
}
v_resetjp_5646_:
{
lean_object* v_fst_5649_; lean_object* v___x_5651_; uint8_t v_isShared_5652_; uint8_t v_isSharedCheck_5743_; 
v_fst_5649_ = lean_ctor_get(v_snd_5635_, 0);
v_isSharedCheck_5743_ = !lean_is_exclusive(v_snd_5635_);
if (v_isSharedCheck_5743_ == 0)
{
lean_object* v_unused_5744_; 
v_unused_5744_ = lean_ctor_get(v_snd_5635_, 1);
lean_dec(v_unused_5744_);
v___x_5651_ = v_snd_5635_;
v_isShared_5652_ = v_isSharedCheck_5743_;
goto v_resetjp_5650_;
}
else
{
lean_inc(v_fst_5649_);
lean_dec(v_snd_5635_);
v___x_5651_ = lean_box(0);
v_isShared_5652_ = v_isSharedCheck_5743_;
goto v_resetjp_5650_;
}
v_resetjp_5650_:
{
lean_object* v_array_5653_; lean_object* v_start_5654_; lean_object* v_stop_5655_; uint8_t v___x_5656_; 
v_array_5653_ = lean_ctor_get(v_snd_5636_, 0);
v_start_5654_ = lean_ctor_get(v_snd_5636_, 1);
v_stop_5655_ = lean_ctor_get(v_snd_5636_, 2);
v___x_5656_ = lean_nat_dec_lt(v_start_5654_, v_stop_5655_);
if (v___x_5656_ == 0)
{
lean_object* v___x_5658_; 
lean_dec(v_a_5625_);
if (v_isShared_5652_ == 0)
{
v___x_5658_ = v___x_5651_;
goto v_reusejp_5657_;
}
else
{
lean_object* v_reuseFailAlloc_5668_; 
v_reuseFailAlloc_5668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5668_, 0, v_fst_5649_);
lean_ctor_set(v_reuseFailAlloc_5668_, 1, v_snd_5636_);
v___x_5658_ = v_reuseFailAlloc_5668_;
goto v_reusejp_5657_;
}
v_reusejp_5657_:
{
lean_object* v___x_5660_; 
if (v_isShared_5648_ == 0)
{
lean_ctor_set(v___x_5647_, 1, v___x_5658_);
v___x_5660_ = v___x_5647_;
goto v_reusejp_5659_;
}
else
{
lean_object* v_reuseFailAlloc_5667_; 
v_reuseFailAlloc_5667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5667_, 0, v_fst_5645_);
lean_ctor_set(v_reuseFailAlloc_5667_, 1, v___x_5658_);
v___x_5660_ = v_reuseFailAlloc_5667_;
goto v_reusejp_5659_;
}
v_reusejp_5659_:
{
lean_object* v___x_5662_; 
if (v_isShared_5644_ == 0)
{
lean_ctor_set(v___x_5643_, 1, v___x_5660_);
v___x_5662_ = v___x_5643_;
goto v_reusejp_5661_;
}
else
{
lean_object* v_reuseFailAlloc_5666_; 
v_reuseFailAlloc_5666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5666_, 0, v_fst_5641_);
lean_ctor_set(v_reuseFailAlloc_5666_, 1, v___x_5660_);
v___x_5662_ = v_reuseFailAlloc_5666_;
goto v_reusejp_5661_;
}
v_reusejp_5661_:
{
lean_object* v___x_5664_; 
if (v_isShared_5640_ == 0)
{
lean_ctor_set(v___x_5639_, 1, v___x_5662_);
v___x_5664_ = v___x_5639_;
goto v_reusejp_5663_;
}
else
{
lean_object* v_reuseFailAlloc_5665_; 
v_reuseFailAlloc_5665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5665_, 0, v_fst_5637_);
lean_ctor_set(v_reuseFailAlloc_5665_, 1, v___x_5662_);
v___x_5664_ = v_reuseFailAlloc_5665_;
goto v_reusejp_5663_;
}
v_reusejp_5663_:
{
return v___x_5664_;
}
}
}
}
}
else
{
lean_object* v___x_5670_; uint8_t v_isShared_5671_; uint8_t v_isSharedCheck_5739_; 
lean_inc(v_stop_5655_);
lean_inc(v_start_5654_);
lean_inc_ref(v_array_5653_);
v_isSharedCheck_5739_ = !lean_is_exclusive(v_snd_5636_);
if (v_isSharedCheck_5739_ == 0)
{
lean_object* v_unused_5740_; lean_object* v_unused_5741_; lean_object* v_unused_5742_; 
v_unused_5740_ = lean_ctor_get(v_snd_5636_, 2);
lean_dec(v_unused_5740_);
v_unused_5741_ = lean_ctor_get(v_snd_5636_, 1);
lean_dec(v_unused_5741_);
v_unused_5742_ = lean_ctor_get(v_snd_5636_, 0);
lean_dec(v_unused_5742_);
v___x_5670_ = v_snd_5636_;
v_isShared_5671_ = v_isSharedCheck_5739_;
goto v_resetjp_5669_;
}
else
{
lean_dec(v_snd_5636_);
v___x_5670_ = lean_box(0);
v_isShared_5671_ = v_isSharedCheck_5739_;
goto v_resetjp_5669_;
}
v_resetjp_5669_:
{
lean_object* v_array_5672_; lean_object* v_start_5673_; lean_object* v_stop_5674_; lean_object* v___x_5675_; lean_object* v___x_5676_; lean_object* v___x_5677_; lean_object* v___x_5679_; 
v_array_5672_ = lean_ctor_get(v_fst_5649_, 0);
v_start_5673_ = lean_ctor_get(v_fst_5649_, 1);
v_stop_5674_ = lean_ctor_get(v_fst_5649_, 2);
v___x_5675_ = lean_array_fget(v_array_5653_, v_start_5654_);
v___x_5676_ = lean_unsigned_to_nat(1u);
v___x_5677_ = lean_nat_add(v_start_5654_, v___x_5676_);
lean_dec(v_start_5654_);
if (v_isShared_5671_ == 0)
{
lean_ctor_set(v___x_5670_, 1, v___x_5677_);
v___x_5679_ = v___x_5670_;
goto v_reusejp_5678_;
}
else
{
lean_object* v_reuseFailAlloc_5738_; 
v_reuseFailAlloc_5738_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5738_, 0, v_array_5653_);
lean_ctor_set(v_reuseFailAlloc_5738_, 1, v___x_5677_);
lean_ctor_set(v_reuseFailAlloc_5738_, 2, v_stop_5655_);
v___x_5679_ = v_reuseFailAlloc_5738_;
goto v_reusejp_5678_;
}
v_reusejp_5678_:
{
uint8_t v___x_5680_; 
v___x_5680_ = lean_nat_dec_lt(v_start_5673_, v_stop_5674_);
if (v___x_5680_ == 0)
{
lean_object* v___x_5682_; 
lean_dec(v___x_5675_);
lean_dec(v_a_5625_);
if (v_isShared_5652_ == 0)
{
lean_ctor_set(v___x_5651_, 1, v___x_5679_);
v___x_5682_ = v___x_5651_;
goto v_reusejp_5681_;
}
else
{
lean_object* v_reuseFailAlloc_5692_; 
v_reuseFailAlloc_5692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5692_, 0, v_fst_5649_);
lean_ctor_set(v_reuseFailAlloc_5692_, 1, v___x_5679_);
v___x_5682_ = v_reuseFailAlloc_5692_;
goto v_reusejp_5681_;
}
v_reusejp_5681_:
{
lean_object* v___x_5684_; 
if (v_isShared_5648_ == 0)
{
lean_ctor_set(v___x_5647_, 1, v___x_5682_);
v___x_5684_ = v___x_5647_;
goto v_reusejp_5683_;
}
else
{
lean_object* v_reuseFailAlloc_5691_; 
v_reuseFailAlloc_5691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5691_, 0, v_fst_5645_);
lean_ctor_set(v_reuseFailAlloc_5691_, 1, v___x_5682_);
v___x_5684_ = v_reuseFailAlloc_5691_;
goto v_reusejp_5683_;
}
v_reusejp_5683_:
{
lean_object* v___x_5686_; 
if (v_isShared_5644_ == 0)
{
lean_ctor_set(v___x_5643_, 1, v___x_5684_);
v___x_5686_ = v___x_5643_;
goto v_reusejp_5685_;
}
else
{
lean_object* v_reuseFailAlloc_5690_; 
v_reuseFailAlloc_5690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5690_, 0, v_fst_5641_);
lean_ctor_set(v_reuseFailAlloc_5690_, 1, v___x_5684_);
v___x_5686_ = v_reuseFailAlloc_5690_;
goto v_reusejp_5685_;
}
v_reusejp_5685_:
{
lean_object* v___x_5688_; 
if (v_isShared_5640_ == 0)
{
lean_ctor_set(v___x_5639_, 1, v___x_5686_);
v___x_5688_ = v___x_5639_;
goto v_reusejp_5687_;
}
else
{
lean_object* v_reuseFailAlloc_5689_; 
v_reuseFailAlloc_5689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5689_, 0, v_fst_5637_);
lean_ctor_set(v_reuseFailAlloc_5689_, 1, v___x_5686_);
v___x_5688_ = v_reuseFailAlloc_5689_;
goto v_reusejp_5687_;
}
v_reusejp_5687_:
{
return v___x_5688_;
}
}
}
}
}
else
{
lean_object* v___x_5694_; uint8_t v_isShared_5695_; uint8_t v_isSharedCheck_5734_; 
lean_inc(v_stop_5674_);
lean_inc(v_start_5673_);
lean_inc_ref(v_array_5672_);
v_isSharedCheck_5734_ = !lean_is_exclusive(v_fst_5649_);
if (v_isSharedCheck_5734_ == 0)
{
lean_object* v_unused_5735_; lean_object* v_unused_5736_; lean_object* v_unused_5737_; 
v_unused_5735_ = lean_ctor_get(v_fst_5649_, 2);
lean_dec(v_unused_5735_);
v_unused_5736_ = lean_ctor_get(v_fst_5649_, 1);
lean_dec(v_unused_5736_);
v_unused_5737_ = lean_ctor_get(v_fst_5649_, 0);
lean_dec(v_unused_5737_);
v___x_5694_ = v_fst_5649_;
v_isShared_5695_ = v_isSharedCheck_5734_;
goto v_resetjp_5693_;
}
else
{
lean_dec(v_fst_5649_);
v___x_5694_ = lean_box(0);
v_isShared_5695_ = v_isSharedCheck_5734_;
goto v_resetjp_5693_;
}
v_resetjp_5693_:
{
lean_object* v___x_5696_; lean_object* v___x_5697_; lean_object* v___x_5699_; 
v___x_5696_ = lean_array_fget(v_array_5672_, v_start_5673_);
v___x_5697_ = lean_nat_add(v_start_5673_, v___x_5676_);
lean_dec(v_start_5673_);
if (v_isShared_5695_ == 0)
{
lean_ctor_set(v___x_5694_, 1, v___x_5697_);
v___x_5699_ = v___x_5694_;
goto v_reusejp_5698_;
}
else
{
lean_object* v_reuseFailAlloc_5733_; 
v_reuseFailAlloc_5733_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5733_, 0, v_array_5672_);
lean_ctor_set(v_reuseFailAlloc_5733_, 1, v___x_5697_);
lean_ctor_set(v_reuseFailAlloc_5733_, 2, v_stop_5674_);
v___x_5699_ = v_reuseFailAlloc_5733_;
goto v_reusejp_5698_;
}
v_reusejp_5698_:
{
uint8_t v___x_5700_; 
v___x_5700_ = lean_unbox(v___x_5696_);
lean_dec(v___x_5696_);
if (v___x_5700_ == 0)
{
lean_object* v___x_5701_; lean_object* v___x_5702_; lean_object* v___x_5703_; lean_object* v___x_5704_; lean_object* v___x_5706_; 
v___x_5701_ = lean_array_get_size(v_fst_5645_);
v___x_5702_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5702_, 0, v___x_5701_);
v___x_5703_ = lean_array_push(v_fst_5637_, v___x_5702_);
v___x_5704_ = lean_array_push(v_fst_5645_, v___x_5675_);
if (v_isShared_5652_ == 0)
{
lean_ctor_set(v___x_5651_, 1, v___x_5679_);
lean_ctor_set(v___x_5651_, 0, v___x_5699_);
v___x_5706_ = v___x_5651_;
goto v_reusejp_5705_;
}
else
{
lean_object* v_reuseFailAlloc_5716_; 
v_reuseFailAlloc_5716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5716_, 0, v___x_5699_);
lean_ctor_set(v_reuseFailAlloc_5716_, 1, v___x_5679_);
v___x_5706_ = v_reuseFailAlloc_5716_;
goto v_reusejp_5705_;
}
v_reusejp_5705_:
{
lean_object* v___x_5708_; 
if (v_isShared_5648_ == 0)
{
lean_ctor_set(v___x_5647_, 1, v___x_5706_);
lean_ctor_set(v___x_5647_, 0, v___x_5704_);
v___x_5708_ = v___x_5647_;
goto v_reusejp_5707_;
}
else
{
lean_object* v_reuseFailAlloc_5715_; 
v_reuseFailAlloc_5715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5715_, 0, v___x_5704_);
lean_ctor_set(v_reuseFailAlloc_5715_, 1, v___x_5706_);
v___x_5708_ = v_reuseFailAlloc_5715_;
goto v_reusejp_5707_;
}
v_reusejp_5707_:
{
lean_object* v___x_5710_; 
if (v_isShared_5644_ == 0)
{
lean_ctor_set(v___x_5643_, 1, v___x_5708_);
v___x_5710_ = v___x_5643_;
goto v_reusejp_5709_;
}
else
{
lean_object* v_reuseFailAlloc_5714_; 
v_reuseFailAlloc_5714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5714_, 0, v_fst_5641_);
lean_ctor_set(v_reuseFailAlloc_5714_, 1, v___x_5708_);
v___x_5710_ = v_reuseFailAlloc_5714_;
goto v_reusejp_5709_;
}
v_reusejp_5709_:
{
lean_object* v___x_5712_; 
if (v_isShared_5640_ == 0)
{
lean_ctor_set(v___x_5639_, 1, v___x_5710_);
lean_ctor_set(v___x_5639_, 0, v___x_5703_);
v___x_5712_ = v___x_5639_;
goto v_reusejp_5711_;
}
else
{
lean_object* v_reuseFailAlloc_5713_; 
v_reuseFailAlloc_5713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5713_, 0, v___x_5703_);
lean_ctor_set(v_reuseFailAlloc_5713_, 1, v___x_5710_);
v___x_5712_ = v_reuseFailAlloc_5713_;
goto v_reusejp_5711_;
}
v_reusejp_5711_:
{
v_a_5628_ = v___x_5712_;
goto v___jp_5627_;
}
}
}
}
}
else
{
lean_object* v___x_5717_; lean_object* v___x_5718_; lean_object* v___x_5719_; lean_object* v___x_5720_; lean_object* v___x_5722_; 
v___x_5717_ = lean_box(0);
v___x_5718_ = lean_array_push(v_fst_5637_, v___x_5717_);
v___x_5719_ = l_Lean_Expr_fvarId_x21(v___x_5675_);
lean_dec(v___x_5675_);
v___x_5720_ = lean_array_push(v_fst_5641_, v___x_5719_);
if (v_isShared_5652_ == 0)
{
lean_ctor_set(v___x_5651_, 1, v___x_5679_);
lean_ctor_set(v___x_5651_, 0, v___x_5699_);
v___x_5722_ = v___x_5651_;
goto v_reusejp_5721_;
}
else
{
lean_object* v_reuseFailAlloc_5732_; 
v_reuseFailAlloc_5732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5732_, 0, v___x_5699_);
lean_ctor_set(v_reuseFailAlloc_5732_, 1, v___x_5679_);
v___x_5722_ = v_reuseFailAlloc_5732_;
goto v_reusejp_5721_;
}
v_reusejp_5721_:
{
lean_object* v___x_5724_; 
if (v_isShared_5648_ == 0)
{
lean_ctor_set(v___x_5647_, 1, v___x_5722_);
v___x_5724_ = v___x_5647_;
goto v_reusejp_5723_;
}
else
{
lean_object* v_reuseFailAlloc_5731_; 
v_reuseFailAlloc_5731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5731_, 0, v_fst_5645_);
lean_ctor_set(v_reuseFailAlloc_5731_, 1, v___x_5722_);
v___x_5724_ = v_reuseFailAlloc_5731_;
goto v_reusejp_5723_;
}
v_reusejp_5723_:
{
lean_object* v___x_5726_; 
if (v_isShared_5644_ == 0)
{
lean_ctor_set(v___x_5643_, 1, v___x_5724_);
lean_ctor_set(v___x_5643_, 0, v___x_5720_);
v___x_5726_ = v___x_5643_;
goto v_reusejp_5725_;
}
else
{
lean_object* v_reuseFailAlloc_5730_; 
v_reuseFailAlloc_5730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5730_, 0, v___x_5720_);
lean_ctor_set(v_reuseFailAlloc_5730_, 1, v___x_5724_);
v___x_5726_ = v_reuseFailAlloc_5730_;
goto v_reusejp_5725_;
}
v_reusejp_5725_:
{
lean_object* v___x_5728_; 
if (v_isShared_5640_ == 0)
{
lean_ctor_set(v___x_5639_, 1, v___x_5726_);
lean_ctor_set(v___x_5639_, 0, v___x_5718_);
v___x_5728_ = v___x_5639_;
goto v_reusejp_5727_;
}
else
{
lean_object* v_reuseFailAlloc_5729_; 
v_reuseFailAlloc_5729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5729_, 0, v___x_5718_);
lean_ctor_set(v_reuseFailAlloc_5729_, 1, v___x_5726_);
v___x_5728_ = v_reuseFailAlloc_5729_;
goto v_reusejp_5727_;
}
v_reusejp_5727_:
{
v_a_5628_ = v___x_5728_;
goto v___jp_5627_;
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
v___jp_5627_:
{
lean_object* v___x_5629_; lean_object* v___x_5630_; 
v___x_5629_ = lean_unsigned_to_nat(1u);
v___x_5630_ = lean_nat_add(v_a_5625_, v___x_5629_);
lean_dec(v_a_5625_);
v_a_5625_ = v___x_5630_;
v_b_5626_ = v_a_5628_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg___boxed(lean_object* v_upperBound_5751_, lean_object* v_a_5752_, lean_object* v_b_5753_){
_start:
{
lean_object* v_res_5754_; 
v_res_5754_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg(v_upperBound_5751_, v_a_5752_, v_b_5753_);
lean_dec(v_upperBound_5751_);
return v_res_5754_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_erase_spec__11(lean_object* v_as_5755_, size_t v_i_5756_, size_t v_stop_5757_){
_start:
{
uint8_t v___x_5758_; 
v___x_5758_ = lean_usize_dec_eq(v_i_5756_, v_stop_5757_);
if (v___x_5758_ == 0)
{
lean_object* v___x_5759_; uint8_t v___x_5760_; 
v___x_5759_ = lean_array_uget_borrowed(v_as_5755_, v_i_5756_);
v___x_5760_ = l_Lean_Expr_isFVar(v___x_5759_);
if (v___x_5760_ == 0)
{
uint8_t v___x_5761_; 
v___x_5761_ = 1;
return v___x_5761_;
}
else
{
size_t v___x_5762_; size_t v___x_5763_; 
v___x_5762_ = ((size_t)1ULL);
v___x_5763_ = lean_usize_add(v_i_5756_, v___x_5762_);
v_i_5756_ = v___x_5763_;
goto _start;
}
}
else
{
uint8_t v___x_5765_; 
v___x_5765_ = 0;
return v___x_5765_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_erase_spec__11___boxed(lean_object* v_as_5766_, lean_object* v_i_5767_, lean_object* v_stop_5768_){
_start:
{
size_t v_i_boxed_5769_; size_t v_stop_boxed_5770_; uint8_t v_res_5771_; lean_object* v_r_5772_; 
v_i_boxed_5769_ = lean_unbox_usize(v_i_5767_);
lean_dec(v_i_5767_);
v_stop_boxed_5770_ = lean_unbox_usize(v_stop_5768_);
lean_dec(v_stop_5768_);
v_res_5771_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_erase_spec__11(v_as_5766_, v_i_boxed_5769_, v_stop_boxed_5770_);
lean_dec_ref(v_as_5766_);
v_r_5772_ = lean_box(v_res_5771_);
return v_r_5772_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__1(lean_object* v___x_5773_, size_t v_sz_5774_, size_t v_i_5775_, lean_object* v_bs_5776_){
_start:
{
uint8_t v___x_5777_; 
v___x_5777_ = lean_usize_dec_lt(v_i_5775_, v_sz_5774_);
if (v___x_5777_ == 0)
{
return v_bs_5776_;
}
else
{
lean_object* v_v_5778_; lean_object* v___x_5779_; lean_object* v_bs_x27_5780_; lean_object* v___y_5782_; 
v_v_5778_ = lean_array_uget(v_bs_5776_, v_i_5775_);
v___x_5779_ = lean_unsigned_to_nat(0u);
v_bs_x27_5780_ = lean_array_uset(v_bs_5776_, v_i_5775_, v___x_5779_);
if (!lean_is_scalar(v_v_5778_))
{
lean_object* v_val_5787_; lean_object* v___x_5788_; lean_object* v___x_5789_; 
v_val_5787_ = lean_ctor_get(v_v_5778_, 0);
lean_inc(v_val_5787_);
lean_dec_ref_known(v_v_5778_, 1);
v___x_5788_ = lean_box(0);
v___x_5789_ = lean_array_get_borrowed(v___x_5788_, v___x_5773_, v_val_5787_);
lean_dec(v_val_5787_);
lean_inc(v___x_5789_);
v___y_5782_ = v___x_5789_;
goto v___jp_5781_;
}
else
{
v___y_5782_ = v_v_5778_;
goto v___jp_5781_;
}
v___jp_5781_:
{
size_t v___x_5783_; size_t v___x_5784_; lean_object* v___x_5785_; 
v___x_5783_ = ((size_t)1ULL);
v___x_5784_ = lean_usize_add(v_i_5775_, v___x_5783_);
v___x_5785_ = lean_array_uset(v_bs_x27_5780_, v_i_5775_, v___y_5782_);
v_i_5775_ = v___x_5784_;
v_bs_5776_ = v___x_5785_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__1___boxed(lean_object* v___x_5790_, lean_object* v_sz_5791_, lean_object* v_i_5792_, lean_object* v_bs_5793_){
_start:
{
size_t v_sz_boxed_5794_; size_t v_i_boxed_5795_; lean_object* v_res_5796_; 
v_sz_boxed_5794_ = lean_unbox_usize(v_sz_5791_);
lean_dec(v_sz_5791_);
v_i_boxed_5795_ = lean_unbox_usize(v_i_5792_);
lean_dec(v_i_5792_);
v_res_5796_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__1(v___x_5790_, v_sz_boxed_5794_, v_i_boxed_5795_, v_bs_5793_);
lean_dec_ref(v___x_5790_);
return v_res_5796_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__2(lean_object* v___x_5797_, size_t v_sz_5798_, size_t v_i_5799_, lean_object* v_bs_5800_){
_start:
{
uint8_t v___x_5801_; 
v___x_5801_ = lean_usize_dec_lt(v_i_5799_, v_sz_5798_);
if (v___x_5801_ == 0)
{
return v_bs_5800_;
}
else
{
lean_object* v_v_5802_; lean_object* v___x_5803_; lean_object* v_bs_x27_5804_; size_t v_sz_5805_; size_t v___x_5806_; lean_object* v___x_5807_; size_t v___x_5808_; size_t v___x_5809_; lean_object* v___x_5810_; 
v_v_5802_ = lean_array_uget(v_bs_5800_, v_i_5799_);
v___x_5803_ = lean_unsigned_to_nat(0u);
v_bs_x27_5804_ = lean_array_uset(v_bs_5800_, v_i_5799_, v___x_5803_);
v_sz_5805_ = lean_array_size(v_v_5802_);
v___x_5806_ = ((size_t)0ULL);
v___x_5807_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__1(v___x_5797_, v_sz_5805_, v___x_5806_, v_v_5802_);
v___x_5808_ = ((size_t)1ULL);
v___x_5809_ = lean_usize_add(v_i_5799_, v___x_5808_);
v___x_5810_ = lean_array_uset(v_bs_x27_5804_, v_i_5799_, v___x_5807_);
v_i_5799_ = v___x_5809_;
v_bs_5800_ = v___x_5810_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__2___boxed(lean_object* v___x_5812_, lean_object* v_sz_5813_, lean_object* v_i_5814_, lean_object* v_bs_5815_){
_start:
{
size_t v_sz_boxed_5816_; size_t v_i_boxed_5817_; lean_object* v_res_5818_; 
v_sz_boxed_5816_ = lean_unbox_usize(v_sz_5813_);
lean_dec(v_sz_5813_);
v_i_boxed_5817_ = lean_unbox_usize(v_i_5814_);
lean_dec(v_i_5814_);
v_res_5818_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__2(v___x_5812_, v_sz_boxed_5816_, v_i_boxed_5817_, v_bs_5815_);
lean_dec_ref(v___x_5812_);
return v_res_5818_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__2(void){
_start:
{
lean_object* v___x_5821_; lean_object* v___x_5822_; lean_object* v___x_5823_; lean_object* v___x_5824_; lean_object* v___x_5825_; lean_object* v___x_5826_; 
v___x_5821_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__1));
v___x_5822_ = lean_unsigned_to_nat(6u);
v___x_5823_ = lean_unsigned_to_nat(463u);
v___x_5824_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__0));
v___x_5825_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5826_ = l_mkPanicMessageWithDecl(v___x_5825_, v___x_5824_, v___x_5823_, v___x_5822_, v___x_5821_);
return v___x_5826_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4(lean_object* v___x_5827_, lean_object* v___x_5828_, lean_object* v___x_5829_, lean_object* v_as_5830_, size_t v_sz_5831_, size_t v_i_5832_, lean_object* v_b_5833_){
_start:
{
lean_object* v_a_5835_; uint8_t v___x_5839_; 
v___x_5839_ = lean_usize_dec_lt(v_i_5832_, v_sz_5831_);
if (v___x_5839_ == 0)
{
return v_b_5833_;
}
else
{
lean_object* v_a_5840_; lean_object* v___x_5841_; uint8_t v___x_5842_; 
v_a_5840_ = lean_array_uget_borrowed(v_as_5830_, v_i_5832_);
v___x_5841_ = lean_array_get_size(v___x_5827_);
v___x_5842_ = lean_nat_dec_lt(v_a_5840_, v___x_5841_);
if (v___x_5842_ == 0)
{
lean_object* v___x_5843_; lean_object* v___x_5844_; 
lean_dec_ref(v_b_5833_);
v___x_5843_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__2);
v___x_5844_ = l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3(v___x_5843_);
if (lean_ptr_tag(v___x_5844_) == 0)
{
lean_object* v_a_5845_; 
v_a_5845_ = lean_ctor_get(v___x_5844_, 0);
lean_inc(v_a_5845_);
lean_dec_ref_known(v___x_5844_, 1);
return v_a_5845_;
}
else
{
lean_object* v_a_5846_; 
v_a_5846_ = lean_ctor_get(v___x_5844_, 0);
lean_inc(v_a_5846_);
lean_dec_ref_known(v___x_5844_, 1);
v_a_5835_ = v_a_5846_;
goto v___jp_5834_;
}
}
else
{
lean_object* v___x_5847_; lean_object* v___x_5848_; 
v___x_5847_ = lean_box(0);
v___x_5848_ = lean_array_get_borrowed(v___x_5847_, v___x_5827_, v_a_5840_);
if (lean_obj_tag(v___x_5848_) == 1)
{
lean_object* v_val_5849_; uint8_t v_changed_5850_; lean_object* v___x_5851_; lean_object* v___x_5852_; 
v_val_5849_ = lean_ctor_get(v___x_5848_, 0);
v_changed_5850_ = lean_nat_dec_eq(v___x_5828_, v___x_5829_);
v___x_5851_ = lean_box(v_changed_5850_);
v___x_5852_ = lean_array_set(v_b_5833_, v_val_5849_, v___x_5851_);
v_a_5835_ = v___x_5852_;
goto v___jp_5834_;
}
else
{
v_a_5835_ = v_b_5833_;
goto v___jp_5834_;
}
}
}
v___jp_5834_:
{
size_t v___x_5836_; size_t v___x_5837_; 
v___x_5836_ = ((size_t)1ULL);
v___x_5837_ = lean_usize_add(v_i_5832_, v___x_5836_);
v_i_5832_ = v___x_5837_;
v_b_5833_ = v_a_5835_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___boxed(lean_object* v___x_5853_, lean_object* v___x_5854_, lean_object* v___x_5855_, lean_object* v_as_5856_, lean_object* v_sz_5857_, lean_object* v_i_5858_, lean_object* v_b_5859_){
_start:
{
size_t v_sz_boxed_5860_; size_t v_i_boxed_5861_; lean_object* v_res_5862_; 
v_sz_boxed_5860_ = lean_unbox_usize(v_sz_5857_);
lean_dec(v_sz_5857_);
v_i_boxed_5861_ = lean_unbox_usize(v_i_5858_);
lean_dec(v_i_5858_);
v_res_5862_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4(v___x_5853_, v___x_5854_, v___x_5855_, v_as_5856_, v_sz_boxed_5860_, v_i_boxed_5861_, v_b_5859_);
lean_dec_ref(v_as_5856_);
lean_dec(v___x_5855_);
lean_dec(v___x_5854_);
lean_dec_ref(v___x_5853_);
return v_res_5862_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg(lean_object* v_upperBound_5863_, lean_object* v___x_5864_, lean_object* v___x_5865_, lean_object* v_a_5866_, lean_object* v_b_5867_){
_start:
{
uint8_t v___x_5868_; 
v___x_5868_ = lean_nat_dec_lt(v_a_5866_, v_upperBound_5863_);
if (v___x_5868_ == 0)
{
lean_dec(v_a_5866_);
return v_b_5867_;
}
else
{
lean_object* v_snd_5869_; lean_object* v_snd_5870_; lean_object* v_fst_5871_; lean_object* v___x_5873_; uint8_t v_isShared_5874_; uint8_t v_isSharedCheck_5937_; 
v_snd_5869_ = lean_ctor_get(v_b_5867_, 1);
lean_inc(v_snd_5869_);
v_snd_5870_ = lean_ctor_get(v_snd_5869_, 1);
lean_inc(v_snd_5870_);
v_fst_5871_ = lean_ctor_get(v_b_5867_, 0);
v_isSharedCheck_5937_ = !lean_is_exclusive(v_b_5867_);
if (v_isSharedCheck_5937_ == 0)
{
lean_object* v_unused_5938_; 
v_unused_5938_ = lean_ctor_get(v_b_5867_, 1);
lean_dec(v_unused_5938_);
v___x_5873_ = v_b_5867_;
v_isShared_5874_ = v_isSharedCheck_5937_;
goto v_resetjp_5872_;
}
else
{
lean_inc(v_fst_5871_);
lean_dec(v_b_5867_);
v___x_5873_ = lean_box(0);
v_isShared_5874_ = v_isSharedCheck_5937_;
goto v_resetjp_5872_;
}
v_resetjp_5872_:
{
lean_object* v_fst_5875_; lean_object* v___x_5877_; uint8_t v_isShared_5878_; uint8_t v_isSharedCheck_5935_; 
v_fst_5875_ = lean_ctor_get(v_snd_5869_, 0);
v_isSharedCheck_5935_ = !lean_is_exclusive(v_snd_5869_);
if (v_isSharedCheck_5935_ == 0)
{
lean_object* v_unused_5936_; 
v_unused_5936_ = lean_ctor_get(v_snd_5869_, 1);
lean_dec(v_unused_5936_);
v___x_5877_ = v_snd_5869_;
v_isShared_5878_ = v_isSharedCheck_5935_;
goto v_resetjp_5876_;
}
else
{
lean_inc(v_fst_5875_);
lean_dec(v_snd_5869_);
v___x_5877_ = lean_box(0);
v_isShared_5878_ = v_isSharedCheck_5935_;
goto v_resetjp_5876_;
}
v_resetjp_5876_:
{
lean_object* v_array_5879_; lean_object* v_start_5880_; lean_object* v_stop_5881_; uint8_t v___x_5882_; 
v_array_5879_ = lean_ctor_get(v_snd_5870_, 0);
v_start_5880_ = lean_ctor_get(v_snd_5870_, 1);
v_stop_5881_ = lean_ctor_get(v_snd_5870_, 2);
v___x_5882_ = lean_nat_dec_lt(v_start_5880_, v_stop_5881_);
if (v___x_5882_ == 0)
{
lean_object* v___x_5884_; 
lean_dec(v_a_5866_);
if (v_isShared_5878_ == 0)
{
v___x_5884_ = v___x_5877_;
goto v_reusejp_5883_;
}
else
{
lean_object* v_reuseFailAlloc_5888_; 
v_reuseFailAlloc_5888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5888_, 0, v_fst_5875_);
lean_ctor_set(v_reuseFailAlloc_5888_, 1, v_snd_5870_);
v___x_5884_ = v_reuseFailAlloc_5888_;
goto v_reusejp_5883_;
}
v_reusejp_5883_:
{
lean_object* v___x_5886_; 
if (v_isShared_5874_ == 0)
{
lean_ctor_set(v___x_5873_, 1, v___x_5884_);
v___x_5886_ = v___x_5873_;
goto v_reusejp_5885_;
}
else
{
lean_object* v_reuseFailAlloc_5887_; 
v_reuseFailAlloc_5887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5887_, 0, v_fst_5871_);
lean_ctor_set(v_reuseFailAlloc_5887_, 1, v___x_5884_);
v___x_5886_ = v_reuseFailAlloc_5887_;
goto v_reusejp_5885_;
}
v_reusejp_5885_:
{
return v___x_5886_;
}
}
}
else
{
lean_object* v___x_5890_; uint8_t v_isShared_5891_; uint8_t v_isSharedCheck_5931_; 
lean_inc(v_stop_5881_);
lean_inc(v_start_5880_);
lean_inc_ref(v_array_5879_);
v_isSharedCheck_5931_ = !lean_is_exclusive(v_snd_5870_);
if (v_isSharedCheck_5931_ == 0)
{
lean_object* v_unused_5932_; lean_object* v_unused_5933_; lean_object* v_unused_5934_; 
v_unused_5932_ = lean_ctor_get(v_snd_5870_, 2);
lean_dec(v_unused_5932_);
v_unused_5933_ = lean_ctor_get(v_snd_5870_, 1);
lean_dec(v_unused_5933_);
v_unused_5934_ = lean_ctor_get(v_snd_5870_, 0);
lean_dec(v_unused_5934_);
v___x_5890_ = v_snd_5870_;
v_isShared_5891_ = v_isSharedCheck_5931_;
goto v_resetjp_5889_;
}
else
{
lean_dec(v_snd_5870_);
v___x_5890_ = lean_box(0);
v_isShared_5891_ = v_isSharedCheck_5931_;
goto v_resetjp_5889_;
}
v_resetjp_5889_:
{
lean_object* v_array_5892_; lean_object* v_start_5893_; lean_object* v_stop_5894_; lean_object* v___x_5895_; lean_object* v___x_5896_; lean_object* v___x_5897_; lean_object* v___x_5899_; 
v_array_5892_ = lean_ctor_get(v_fst_5875_, 0);
v_start_5893_ = lean_ctor_get(v_fst_5875_, 1);
v_stop_5894_ = lean_ctor_get(v_fst_5875_, 2);
v___x_5895_ = lean_array_fget(v_array_5879_, v_start_5880_);
v___x_5896_ = lean_unsigned_to_nat(1u);
v___x_5897_ = lean_nat_add(v_start_5880_, v___x_5896_);
lean_dec(v_start_5880_);
if (v_isShared_5891_ == 0)
{
lean_ctor_set(v___x_5890_, 1, v___x_5897_);
v___x_5899_ = v___x_5890_;
goto v_reusejp_5898_;
}
else
{
lean_object* v_reuseFailAlloc_5930_; 
v_reuseFailAlloc_5930_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5930_, 0, v_array_5879_);
lean_ctor_set(v_reuseFailAlloc_5930_, 1, v___x_5897_);
lean_ctor_set(v_reuseFailAlloc_5930_, 2, v_stop_5881_);
v___x_5899_ = v_reuseFailAlloc_5930_;
goto v_reusejp_5898_;
}
v_reusejp_5898_:
{
uint8_t v___x_5900_; 
v___x_5900_ = lean_nat_dec_lt(v_start_5893_, v_stop_5894_);
if (v___x_5900_ == 0)
{
lean_object* v___x_5902_; 
lean_dec(v___x_5895_);
lean_dec(v_a_5866_);
if (v_isShared_5878_ == 0)
{
lean_ctor_set(v___x_5877_, 1, v___x_5899_);
v___x_5902_ = v___x_5877_;
goto v_reusejp_5901_;
}
else
{
lean_object* v_reuseFailAlloc_5906_; 
v_reuseFailAlloc_5906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5906_, 0, v_fst_5875_);
lean_ctor_set(v_reuseFailAlloc_5906_, 1, v___x_5899_);
v___x_5902_ = v_reuseFailAlloc_5906_;
goto v_reusejp_5901_;
}
v_reusejp_5901_:
{
lean_object* v___x_5904_; 
if (v_isShared_5874_ == 0)
{
lean_ctor_set(v___x_5873_, 1, v___x_5902_);
v___x_5904_ = v___x_5873_;
goto v_reusejp_5903_;
}
else
{
lean_object* v_reuseFailAlloc_5905_; 
v_reuseFailAlloc_5905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5905_, 0, v_fst_5871_);
lean_ctor_set(v_reuseFailAlloc_5905_, 1, v___x_5902_);
v___x_5904_ = v_reuseFailAlloc_5905_;
goto v_reusejp_5903_;
}
v_reusejp_5903_:
{
return v___x_5904_;
}
}
}
else
{
lean_object* v___x_5908_; uint8_t v_isShared_5909_; uint8_t v_isSharedCheck_5926_; 
lean_inc(v_stop_5894_);
lean_inc(v_start_5893_);
lean_inc_ref(v_array_5892_);
v_isSharedCheck_5926_ = !lean_is_exclusive(v_fst_5875_);
if (v_isSharedCheck_5926_ == 0)
{
lean_object* v_unused_5927_; lean_object* v_unused_5928_; lean_object* v_unused_5929_; 
v_unused_5927_ = lean_ctor_get(v_fst_5875_, 2);
lean_dec(v_unused_5927_);
v_unused_5928_ = lean_ctor_get(v_fst_5875_, 1);
lean_dec(v_unused_5928_);
v_unused_5929_ = lean_ctor_get(v_fst_5875_, 0);
lean_dec(v_unused_5929_);
v___x_5908_ = v_fst_5875_;
v_isShared_5909_ = v_isSharedCheck_5926_;
goto v_resetjp_5907_;
}
else
{
lean_dec(v_fst_5875_);
v___x_5908_ = lean_box(0);
v_isShared_5909_ = v_isSharedCheck_5926_;
goto v_resetjp_5907_;
}
v_resetjp_5907_:
{
lean_object* v___x_5910_; lean_object* v___x_5911_; lean_object* v___x_5913_; 
v___x_5910_ = lean_array_fget(v_array_5892_, v_start_5893_);
v___x_5911_ = lean_nat_add(v_start_5893_, v___x_5896_);
lean_dec(v_start_5893_);
if (v_isShared_5909_ == 0)
{
lean_ctor_set(v___x_5908_, 1, v___x_5911_);
v___x_5913_ = v___x_5908_;
goto v_reusejp_5912_;
}
else
{
lean_object* v_reuseFailAlloc_5925_; 
v_reuseFailAlloc_5925_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5925_, 0, v_array_5892_);
lean_ctor_set(v_reuseFailAlloc_5925_, 1, v___x_5911_);
lean_ctor_set(v_reuseFailAlloc_5925_, 2, v_stop_5894_);
v___x_5913_ = v_reuseFailAlloc_5925_;
goto v_reusejp_5912_;
}
v_reusejp_5912_:
{
size_t v_sz_5914_; size_t v___x_5915_; lean_object* v___x_5916_; lean_object* v___x_5918_; 
v_sz_5914_ = lean_array_size(v___x_5910_);
v___x_5915_ = ((size_t)0ULL);
v___x_5916_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4(v___x_5895_, v___x_5864_, v___x_5865_, v___x_5910_, v_sz_5914_, v___x_5915_, v_fst_5871_);
lean_dec(v___x_5910_);
lean_dec(v___x_5895_);
if (v_isShared_5878_ == 0)
{
lean_ctor_set(v___x_5877_, 1, v___x_5899_);
lean_ctor_set(v___x_5877_, 0, v___x_5913_);
v___x_5918_ = v___x_5877_;
goto v_reusejp_5917_;
}
else
{
lean_object* v_reuseFailAlloc_5924_; 
v_reuseFailAlloc_5924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5924_, 0, v___x_5913_);
lean_ctor_set(v_reuseFailAlloc_5924_, 1, v___x_5899_);
v___x_5918_ = v_reuseFailAlloc_5924_;
goto v_reusejp_5917_;
}
v_reusejp_5917_:
{
lean_object* v___x_5920_; 
if (v_isShared_5874_ == 0)
{
lean_ctor_set(v___x_5873_, 1, v___x_5918_);
lean_ctor_set(v___x_5873_, 0, v___x_5916_);
v___x_5920_ = v___x_5873_;
goto v_reusejp_5919_;
}
else
{
lean_object* v_reuseFailAlloc_5923_; 
v_reuseFailAlloc_5923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5923_, 0, v___x_5916_);
lean_ctor_set(v_reuseFailAlloc_5923_, 1, v___x_5918_);
v___x_5920_ = v_reuseFailAlloc_5923_;
goto v_reusejp_5919_;
}
v_reusejp_5919_:
{
lean_object* v___x_5921_; 
v___x_5921_ = lean_nat_add(v_a_5866_, v___x_5896_);
lean_dec(v_a_5866_);
v_a_5866_ = v___x_5921_;
v_b_5867_ = v___x_5920_;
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg___boxed(lean_object* v_upperBound_5939_, lean_object* v___x_5940_, lean_object* v___x_5941_, lean_object* v_a_5942_, lean_object* v_b_5943_){
_start:
{
lean_object* v_res_5944_; 
v_res_5944_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg(v_upperBound_5939_, v___x_5940_, v___x_5941_, v_a_5942_, v_b_5943_);
lean_dec(v___x_5941_);
lean_dec(v___x_5940_);
lean_dec(v_upperBound_5939_);
return v_res_5944_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerms_erase___closed__1(void){
_start:
{
lean_object* v___x_5946_; lean_object* v___x_5947_; lean_object* v___x_5948_; lean_object* v___x_5949_; lean_object* v___x_5950_; lean_object* v___x_5951_; 
v___x_5946_ = ((lean_object*)(l_Lean_Elab_FixedParamPerms_erase___closed__0));
v___x_5947_ = lean_unsigned_to_nat(2u);
v___x_5948_ = lean_unsigned_to_nat(457u);
v___x_5949_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__0));
v___x_5950_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5951_ = l_mkPanicMessageWithDecl(v___x_5950_, v___x_5949_, v___x_5948_, v___x_5947_, v___x_5946_);
return v___x_5951_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerms_erase___closed__3(void){
_start:
{
lean_object* v___x_5953_; lean_object* v___x_5954_; lean_object* v___x_5955_; lean_object* v___x_5956_; lean_object* v___x_5957_; lean_object* v___x_5958_; 
v___x_5953_ = ((lean_object*)(l_Lean_Elab_FixedParamPerms_erase___closed__2));
v___x_5954_ = lean_unsigned_to_nat(2u);
v___x_5955_ = lean_unsigned_to_nat(458u);
v___x_5956_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__0));
v___x_5957_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5958_ = l_mkPanicMessageWithDecl(v___x_5957_, v___x_5956_, v___x_5955_, v___x_5954_, v___x_5953_);
return v___x_5958_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerms_erase___closed__5(void){
_start:
{
lean_object* v___x_5960_; lean_object* v___x_5961_; lean_object* v___x_5962_; lean_object* v___x_5963_; lean_object* v___x_5964_; lean_object* v___x_5965_; 
v___x_5960_ = ((lean_object*)(l_Lean_Elab_FixedParamPerms_erase___closed__4));
v___x_5961_ = lean_unsigned_to_nat(2u);
v___x_5962_ = lean_unsigned_to_nat(456u);
v___x_5963_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__0));
v___x_5964_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5965_ = l_mkPanicMessageWithDecl(v___x_5964_, v___x_5963_, v___x_5962_, v___x_5961_, v___x_5960_);
return v___x_5965_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerms_erase(lean_object* v_fixedParamPerms_5966_, lean_object* v_xs_5967_, lean_object* v_toErase_5968_){
_start:
{
lean_object* v___x_5969_; lean_object* v___x_5970_; uint8_t v___x_6054_; 
v___x_5969_ = lean_unsigned_to_nat(0u);
v___x_5970_ = lean_array_get_size(v_xs_5967_);
v___x_6054_ = lean_nat_dec_lt(v___x_5969_, v___x_5970_);
if (v___x_6054_ == 0)
{
goto v___jp_5971_;
}
else
{
if (v___x_6054_ == 0)
{
goto v___jp_5971_;
}
else
{
size_t v___x_6055_; size_t v___x_6056_; uint8_t v___x_6057_; 
v___x_6055_ = ((size_t)0ULL);
v___x_6056_ = lean_usize_of_nat(v___x_5970_);
v___x_6057_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_erase_spec__11(v_xs_5967_, v___x_6055_, v___x_6056_);
if (v___x_6057_ == 0)
{
goto v___jp_5971_;
}
else
{
lean_object* v___x_6058_; lean_object* v___x_6059_; 
lean_dec_ref(v_toErase_5968_);
lean_dec_ref(v_xs_5967_);
lean_dec_ref(v_fixedParamPerms_5966_);
v___x_6058_ = lean_obj_once(&l_Lean_Elab_FixedParamPerms_erase___closed__5, &l_Lean_Elab_FixedParamPerms_erase___closed__5_once, _init_l_Lean_Elab_FixedParamPerms_erase___closed__5);
v___x_6059_ = l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0(v___x_6058_);
return v___x_6059_;
}
}
}
v___jp_5971_:
{
lean_object* v_numFixed_5972_; lean_object* v_perms_5973_; lean_object* v_revDeps_5974_; uint8_t v___x_5975_; 
v_numFixed_5972_ = lean_ctor_get(v_fixedParamPerms_5966_, 0);
v_perms_5973_ = lean_ctor_get(v_fixedParamPerms_5966_, 1);
lean_inc_ref(v_perms_5973_);
v_revDeps_5974_ = lean_ctor_get(v_fixedParamPerms_5966_, 2);
lean_inc_ref(v_revDeps_5974_);
v___x_5975_ = lean_nat_dec_eq(v_numFixed_5972_, v___x_5970_);
if (v___x_5975_ == 0)
{
lean_object* v___x_5976_; lean_object* v___x_5977_; 
lean_dec_ref(v_revDeps_5974_);
lean_dec_ref(v_perms_5973_);
lean_dec_ref(v_toErase_5968_);
lean_dec_ref(v_xs_5967_);
lean_dec_ref(v_fixedParamPerms_5966_);
v___x_5976_ = lean_obj_once(&l_Lean_Elab_FixedParamPerms_erase___closed__1, &l_Lean_Elab_FixedParamPerms_erase___closed__1_once, _init_l_Lean_Elab_FixedParamPerms_erase___closed__1);
v___x_5977_ = l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0(v___x_5976_);
return v___x_5977_;
}
else
{
lean_object* v___x_5978_; lean_object* v___x_5979_; uint8_t v_changed_5980_; 
v___x_5978_ = lean_array_get_size(v_toErase_5968_);
v___x_5979_ = lean_array_get_size(v_perms_5973_);
v_changed_5980_ = lean_nat_dec_eq(v___x_5978_, v___x_5979_);
if (v_changed_5980_ == 0)
{
lean_object* v___x_5981_; lean_object* v___x_5982_; 
lean_dec_ref(v_revDeps_5974_);
lean_dec_ref(v_perms_5973_);
lean_dec_ref(v_toErase_5968_);
lean_dec_ref(v_xs_5967_);
lean_dec_ref(v_fixedParamPerms_5966_);
v___x_5981_ = lean_obj_once(&l_Lean_Elab_FixedParamPerms_erase___closed__3, &l_Lean_Elab_FixedParamPerms_erase___closed__3_once, _init_l_Lean_Elab_FixedParamPerms_erase___closed__3);
v___x_5982_ = l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0(v___x_5981_);
return v___x_5982_;
}
else
{
uint8_t v_changed_5983_; lean_object* v___x_5984_; lean_object* v_mask_5985_; lean_object* v___x_5986_; lean_object* v___x_5987_; lean_object* v___x_5988_; lean_object* v___x_5989_; lean_object* v___x_5990_; lean_object* v_fst_5991_; lean_object* v___x_5993_; uint8_t v_isShared_5994_; uint8_t v_isSharedCheck_6052_; 
v_changed_5983_ = 0;
v___x_5984_ = lean_box(v_changed_5983_);
lean_inc(v_numFixed_5972_);
v_mask_5985_ = lean_mk_array(v_numFixed_5972_, v___x_5984_);
v___x_5986_ = l_Array_toSubarray___redArg(v_toErase_5968_, v___x_5969_, v___x_5978_);
lean_inc_ref(v_perms_5973_);
v___x_5987_ = l_Array_toSubarray___redArg(v_perms_5973_, v___x_5969_, v___x_5979_);
v___x_5988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5988_, 0, v___x_5986_);
lean_ctor_set(v___x_5988_, 1, v___x_5987_);
v___x_5989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5989_, 0, v_mask_5985_);
lean_ctor_set(v___x_5989_, 1, v___x_5988_);
v___x_5990_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg(v___x_5978_, v___x_5978_, v___x_5979_, v___x_5969_, v___x_5989_);
v_fst_5991_ = lean_ctor_get(v___x_5990_, 0);
v_isSharedCheck_6052_ = !lean_is_exclusive(v___x_5990_);
if (v_isSharedCheck_6052_ == 0)
{
lean_object* v_unused_6053_; 
v_unused_6053_ = lean_ctor_get(v___x_5990_, 1);
lean_dec(v_unused_6053_);
v___x_5993_ = v___x_5990_;
v_isShared_5994_ = v_isSharedCheck_6052_;
goto v_resetjp_5992_;
}
else
{
lean_inc(v_fst_5991_);
lean_dec(v___x_5990_);
v___x_5993_ = lean_box(0);
v_isShared_5994_ = v_isSharedCheck_6052_;
goto v_resetjp_5992_;
}
v_resetjp_5992_:
{
lean_object* v___x_5995_; lean_object* v___x_5997_; 
v___x_5995_ = lean_box(v_changed_5980_);
if (v_isShared_5994_ == 0)
{
lean_ctor_set(v___x_5993_, 1, v___x_5995_);
v___x_5997_ = v___x_5993_;
goto v_reusejp_5996_;
}
else
{
lean_object* v_reuseFailAlloc_6051_; 
v_reuseFailAlloc_6051_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6051_, 0, v_fst_5991_);
lean_ctor_set(v_reuseFailAlloc_6051_, 1, v___x_5995_);
v___x_5997_ = v_reuseFailAlloc_6051_;
goto v_reusejp_5996_;
}
v_reusejp_5996_:
{
lean_object* v___x_5998_; lean_object* v___x_6000_; uint8_t v_isShared_6001_; uint8_t v_isSharedCheck_6047_; 
v___x_5998_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg(v___x_5979_, v_perms_5973_, v___x_5978_, v_fixedParamPerms_5966_, v___x_5997_);
v_isSharedCheck_6047_ = !lean_is_exclusive(v_fixedParamPerms_5966_);
if (v_isSharedCheck_6047_ == 0)
{
lean_object* v_unused_6048_; lean_object* v_unused_6049_; lean_object* v_unused_6050_; 
v_unused_6048_ = lean_ctor_get(v_fixedParamPerms_5966_, 2);
lean_dec(v_unused_6048_);
v_unused_6049_ = lean_ctor_get(v_fixedParamPerms_5966_, 1);
lean_dec(v_unused_6049_);
v_unused_6050_ = lean_ctor_get(v_fixedParamPerms_5966_, 0);
lean_dec(v_unused_6050_);
v___x_6000_ = v_fixedParamPerms_5966_;
v_isShared_6001_ = v_isSharedCheck_6047_;
goto v_resetjp_5999_;
}
else
{
lean_dec(v_fixedParamPerms_5966_);
v___x_6000_ = lean_box(0);
v_isShared_6001_ = v_isSharedCheck_6047_;
goto v_resetjp_5999_;
}
v_resetjp_5999_:
{
lean_object* v_fst_6002_; lean_object* v___x_6004_; uint8_t v_isShared_6005_; uint8_t v_isSharedCheck_6045_; 
v_fst_6002_ = lean_ctor_get(v___x_5998_, 0);
v_isSharedCheck_6045_ = !lean_is_exclusive(v___x_5998_);
if (v_isSharedCheck_6045_ == 0)
{
lean_object* v_unused_6046_; 
v_unused_6046_ = lean_ctor_get(v___x_5998_, 1);
lean_dec(v_unused_6046_);
v___x_6004_ = v___x_5998_;
v_isShared_6005_ = v_isSharedCheck_6045_;
goto v_resetjp_6003_;
}
else
{
lean_inc(v_fst_6002_);
lean_dec(v___x_5998_);
v___x_6004_ = lean_box(0);
v_isShared_6005_ = v_isSharedCheck_6045_;
goto v_resetjp_6003_;
}
v_resetjp_6003_:
{
lean_object* v___x_6006_; lean_object* v___x_6007_; lean_object* v___x_6008_; lean_object* v___x_6009_; lean_object* v___x_6011_; 
v___x_6006_ = lean_array_get_size(v_fst_6002_);
v___x_6007_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___closed__0));
v___x_6008_ = l_Array_toSubarray___redArg(v_fst_6002_, v___x_5969_, v___x_6006_);
v___x_6009_ = l_Array_toSubarray___redArg(v_xs_5967_, v___x_5969_, v___x_5970_);
if (v_isShared_6005_ == 0)
{
lean_ctor_set(v___x_6004_, 1, v___x_6009_);
lean_ctor_set(v___x_6004_, 0, v___x_6008_);
v___x_6011_ = v___x_6004_;
goto v_reusejp_6010_;
}
else
{
lean_object* v_reuseFailAlloc_6044_; 
v_reuseFailAlloc_6044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6044_, 0, v___x_6008_);
lean_ctor_set(v_reuseFailAlloc_6044_, 1, v___x_6009_);
v___x_6011_ = v_reuseFailAlloc_6044_;
goto v_reusejp_6010_;
}
v_reusejp_6010_:
{
lean_object* v___x_6012_; lean_object* v___x_6013_; lean_object* v___x_6014_; lean_object* v___x_6015_; lean_object* v_snd_6016_; lean_object* v_snd_6017_; lean_object* v_fst_6018_; lean_object* v_fst_6019_; lean_object* v___x_6021_; uint8_t v_isShared_6022_; uint8_t v_isSharedCheck_6042_; 
v___x_6012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6012_, 0, v___x_6007_);
lean_ctor_set(v___x_6012_, 1, v___x_6011_);
v___x_6013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6013_, 0, v___x_6007_);
lean_ctor_set(v___x_6013_, 1, v___x_6012_);
v___x_6014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6014_, 0, v___x_6007_);
lean_ctor_set(v___x_6014_, 1, v___x_6013_);
v___x_6015_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg(v___x_6006_, v___x_5969_, v___x_6014_);
v_snd_6016_ = lean_ctor_get(v___x_6015_, 1);
lean_inc(v_snd_6016_);
v_snd_6017_ = lean_ctor_get(v_snd_6016_, 1);
lean_inc(v_snd_6017_);
v_fst_6018_ = lean_ctor_get(v___x_6015_, 0);
lean_inc(v_fst_6018_);
lean_dec_ref(v___x_6015_);
v_fst_6019_ = lean_ctor_get(v_snd_6016_, 0);
v_isSharedCheck_6042_ = !lean_is_exclusive(v_snd_6016_);
if (v_isSharedCheck_6042_ == 0)
{
lean_object* v_unused_6043_; 
v_unused_6043_ = lean_ctor_get(v_snd_6016_, 1);
lean_dec(v_unused_6043_);
v___x_6021_ = v_snd_6016_;
v_isShared_6022_ = v_isSharedCheck_6042_;
goto v_resetjp_6020_;
}
else
{
lean_inc(v_fst_6019_);
lean_dec(v_snd_6016_);
v___x_6021_ = lean_box(0);
v_isShared_6022_ = v_isSharedCheck_6042_;
goto v_resetjp_6020_;
}
v_resetjp_6020_:
{
lean_object* v_fst_6023_; lean_object* v___x_6025_; uint8_t v_isShared_6026_; uint8_t v_isSharedCheck_6040_; 
v_fst_6023_ = lean_ctor_get(v_snd_6017_, 0);
v_isSharedCheck_6040_ = !lean_is_exclusive(v_snd_6017_);
if (v_isSharedCheck_6040_ == 0)
{
lean_object* v_unused_6041_; 
v_unused_6041_ = lean_ctor_get(v_snd_6017_, 1);
lean_dec(v_unused_6041_);
v___x_6025_ = v_snd_6017_;
v_isShared_6026_ = v_isSharedCheck_6040_;
goto v_resetjp_6024_;
}
else
{
lean_inc(v_fst_6023_);
lean_dec(v_snd_6017_);
v___x_6025_ = lean_box(0);
v_isShared_6026_ = v_isSharedCheck_6040_;
goto v_resetjp_6024_;
}
v_resetjp_6024_:
{
lean_object* v___x_6027_; size_t v_sz_6028_; size_t v___x_6029_; lean_object* v___x_6030_; lean_object* v___x_6032_; 
v___x_6027_ = lean_array_get_size(v_fst_6023_);
v_sz_6028_ = lean_array_size(v_perms_5973_);
v___x_6029_ = ((size_t)0ULL);
v___x_6030_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__2(v_fst_6018_, v_sz_6028_, v___x_6029_, v_perms_5973_);
lean_dec(v_fst_6018_);
if (v_isShared_6001_ == 0)
{
lean_ctor_set(v___x_6000_, 1, v___x_6030_);
lean_ctor_set(v___x_6000_, 0, v___x_6027_);
v___x_6032_ = v___x_6000_;
goto v_reusejp_6031_;
}
else
{
lean_object* v_reuseFailAlloc_6039_; 
v_reuseFailAlloc_6039_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6039_, 0, v___x_6027_);
lean_ctor_set(v_reuseFailAlloc_6039_, 1, v___x_6030_);
lean_ctor_set(v_reuseFailAlloc_6039_, 2, v_revDeps_5974_);
v___x_6032_ = v_reuseFailAlloc_6039_;
goto v_reusejp_6031_;
}
v_reusejp_6031_:
{
lean_object* v___x_6034_; 
if (v_isShared_6026_ == 0)
{
lean_ctor_set(v___x_6025_, 1, v_fst_6019_);
v___x_6034_ = v___x_6025_;
goto v_reusejp_6033_;
}
else
{
lean_object* v_reuseFailAlloc_6038_; 
v_reuseFailAlloc_6038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6038_, 0, v_fst_6023_);
lean_ctor_set(v_reuseFailAlloc_6038_, 1, v_fst_6019_);
v___x_6034_ = v_reuseFailAlloc_6038_;
goto v_reusejp_6033_;
}
v_reusejp_6033_:
{
lean_object* v___x_6036_; 
if (v_isShared_6022_ == 0)
{
lean_ctor_set(v___x_6021_, 1, v___x_6034_);
lean_ctor_set(v___x_6021_, 0, v___x_6032_);
v___x_6036_ = v___x_6021_;
goto v_reusejp_6035_;
}
else
{
lean_object* v_reuseFailAlloc_6037_; 
v_reuseFailAlloc_6037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6037_, 0, v___x_6032_);
lean_ctor_set(v_reuseFailAlloc_6037_, 1, v___x_6034_);
v___x_6036_ = v_reuseFailAlloc_6037_;
goto v_reusejp_6035_;
}
v_reusejp_6035_:
{
return v___x_6036_;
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6(lean_object* v_upperBound_6060_, lean_object* v___x_6061_, lean_object* v_fixedParamPerms_6062_, lean_object* v_next_6063_, lean_object* v___x_6064_, lean_object* v___x_6065_, lean_object* v_inst_6066_, lean_object* v_R_6067_, lean_object* v_a_6068_, lean_object* v_b_6069_, lean_object* v_c_6070_){
_start:
{
lean_object* v___x_6071_; 
v___x_6071_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg(v_upperBound_6060_, v___x_6061_, v_fixedParamPerms_6062_, v_next_6063_, v___x_6064_, v___x_6065_, v_a_6068_, v_b_6069_);
return v___x_6071_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___boxed(lean_object* v_upperBound_6072_, lean_object* v___x_6073_, lean_object* v_fixedParamPerms_6074_, lean_object* v_next_6075_, lean_object* v___x_6076_, lean_object* v___x_6077_, lean_object* v_inst_6078_, lean_object* v_R_6079_, lean_object* v_a_6080_, lean_object* v_b_6081_, lean_object* v_c_6082_){
_start:
{
lean_object* v_res_6083_; 
v_res_6083_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6(v_upperBound_6072_, v___x_6073_, v_fixedParamPerms_6074_, v_next_6075_, v___x_6076_, v___x_6077_, v_inst_6078_, v_R_6079_, v_a_6080_, v_b_6081_, v_c_6082_);
lean_dec(v___x_6077_);
lean_dec(v___x_6076_);
lean_dec(v_next_6075_);
lean_dec_ref(v_fixedParamPerms_6074_);
lean_dec_ref(v___x_6073_);
lean_dec(v_upperBound_6072_);
return v_res_6083_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7(lean_object* v_upperBound_6084_, lean_object* v___x_6085_, lean_object* v___x_6086_, lean_object* v___x_6087_, lean_object* v_fixedParamPerms_6088_, lean_object* v_inst_6089_, lean_object* v_R_6090_, lean_object* v_a_6091_, lean_object* v_b_6092_, lean_object* v_c_6093_){
_start:
{
lean_object* v___x_6094_; 
v___x_6094_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg(v_upperBound_6084_, v___x_6085_, v___x_6086_, v___x_6087_, v_fixedParamPerms_6088_, v_a_6091_, v_b_6092_);
return v___x_6094_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___boxed(lean_object* v_upperBound_6095_, lean_object* v___x_6096_, lean_object* v___x_6097_, lean_object* v___x_6098_, lean_object* v_fixedParamPerms_6099_, lean_object* v_inst_6100_, lean_object* v_R_6101_, lean_object* v_a_6102_, lean_object* v_b_6103_, lean_object* v_c_6104_){
_start:
{
lean_object* v_res_6105_; 
v_res_6105_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7(v_upperBound_6095_, v___x_6096_, v___x_6097_, v___x_6098_, v_fixedParamPerms_6099_, v_inst_6100_, v_R_6101_, v_a_6102_, v_b_6103_, v_c_6104_);
lean_dec(v_a_6102_);
lean_dec_ref(v_fixedParamPerms_6099_);
lean_dec(v___x_6098_);
lean_dec(v___x_6097_);
lean_dec_ref(v___x_6096_);
lean_dec(v_upperBound_6095_);
return v_res_6105_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8(lean_object* v___x_6106_, lean_object* v___x_6107_, lean_object* v___x_6108_, lean_object* v_fixedParamPerms_6109_, lean_object* v_inst_6110_, lean_object* v_a_6111_){
_start:
{
lean_object* v___x_6112_; 
v___x_6112_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg(v___x_6106_, v___x_6107_, v___x_6108_, v_fixedParamPerms_6109_, v_a_6111_);
return v___x_6112_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___boxed(lean_object* v___x_6113_, lean_object* v___x_6114_, lean_object* v___x_6115_, lean_object* v_fixedParamPerms_6116_, lean_object* v_inst_6117_, lean_object* v_a_6118_){
_start:
{
lean_object* v_res_6119_; 
v_res_6119_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8(v___x_6113_, v___x_6114_, v___x_6115_, v_fixedParamPerms_6116_, v_inst_6117_, v_a_6118_);
lean_dec_ref(v_fixedParamPerms_6116_);
lean_dec(v___x_6115_);
lean_dec_ref(v___x_6114_);
lean_dec(v___x_6113_);
return v_res_6119_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9(lean_object* v_upperBound_6120_, lean_object* v_inst_6121_, lean_object* v_R_6122_, lean_object* v_a_6123_, lean_object* v_b_6124_, lean_object* v_c_6125_){
_start:
{
lean_object* v___x_6126_; 
v___x_6126_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg(v_upperBound_6120_, v_a_6123_, v_b_6124_);
return v___x_6126_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___boxed(lean_object* v_upperBound_6127_, lean_object* v_inst_6128_, lean_object* v_R_6129_, lean_object* v_a_6130_, lean_object* v_b_6131_, lean_object* v_c_6132_){
_start:
{
lean_object* v_res_6133_; 
v_res_6133_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9(v_upperBound_6127_, v_inst_6128_, v_R_6129_, v_a_6130_, v_b_6131_, v_c_6132_);
lean_dec(v_upperBound_6127_);
return v_res_6133_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10(lean_object* v_upperBound_6134_, lean_object* v___x_6135_, lean_object* v___x_6136_, lean_object* v_inst_6137_, lean_object* v_R_6138_, lean_object* v_a_6139_, lean_object* v_b_6140_, lean_object* v_c_6141_){
_start:
{
lean_object* v___x_6142_; 
v___x_6142_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg(v_upperBound_6134_, v___x_6135_, v___x_6136_, v_a_6139_, v_b_6140_);
return v___x_6142_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___boxed(lean_object* v_upperBound_6143_, lean_object* v___x_6144_, lean_object* v___x_6145_, lean_object* v_inst_6146_, lean_object* v_R_6147_, lean_object* v_a_6148_, lean_object* v_b_6149_, lean_object* v_c_6150_){
_start:
{
lean_object* v_res_6151_; 
v_res_6151_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10(v_upperBound_6143_, v___x_6144_, v___x_6145_, v_inst_6146_, v_R_6147_, v_a_6148_, v_b_6149_, v_c_6150_);
lean_dec(v___x_6145_);
lean_dec(v___x_6144_);
lean_dec(v_upperBound_6143_);
return v_res_6151_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7(lean_object* v_upperBound_6152_, lean_object* v___x_6153_, lean_object* v_fixedParamPerms_6154_, lean_object* v___x_6155_, lean_object* v___x_6156_, lean_object* v_inst_6157_, lean_object* v_R_6158_, lean_object* v_a_6159_, lean_object* v_b_6160_, lean_object* v_c_6161_){
_start:
{
lean_object* v___x_6162_; 
v___x_6162_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg(v_upperBound_6152_, v___x_6153_, v_fixedParamPerms_6154_, v___x_6155_, v___x_6156_, v_a_6159_, v_b_6160_);
return v___x_6162_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___boxed(lean_object* v_upperBound_6163_, lean_object* v___x_6164_, lean_object* v_fixedParamPerms_6165_, lean_object* v___x_6166_, lean_object* v___x_6167_, lean_object* v_inst_6168_, lean_object* v_R_6169_, lean_object* v_a_6170_, lean_object* v_b_6171_, lean_object* v_c_6172_){
_start:
{
lean_object* v_res_6173_; 
v_res_6173_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7(v_upperBound_6163_, v___x_6164_, v_fixedParamPerms_6165_, v___x_6166_, v___x_6167_, v_inst_6168_, v_R_6169_, v_a_6170_, v_b_6171_, v_c_6172_);
lean_dec(v___x_6167_);
lean_dec(v___x_6166_);
lean_dec_ref(v_fixedParamPerms_6165_);
lean_dec_ref(v___x_6164_);
lean_dec(v_upperBound_6163_);
return v_res_6173_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_6231_; uint8_t v___x_6232_; lean_object* v___x_6233_; lean_object* v___x_6234_; 
v___x_6231_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_6232_ = 0;
v___x_6233_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__23_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_));
v___x_6234_ = l_Lean_registerTraceClass(v___x_6231_, v___x_6232_, v___x_6233_);
return v___x_6234_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2____boxed(lean_object* v_a_6235_){
_start:
{
lean_object* v_res_6236_; 
v_res_6236_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_();
return v_res_6236_;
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
res = l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_();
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
