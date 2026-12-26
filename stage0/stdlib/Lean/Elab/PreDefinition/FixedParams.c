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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
double lean_float_of_nat(lean_object*);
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
static lean_once_cell_t l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__0;
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__1_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__2 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__2_value;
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
if (lean_obj_tag(v_v_36_) == 0)
{
v___y_40_ = v_v_36_;
goto v___jp_39_;
}
else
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
if (lean_obj_tag(v___x_131_) == 0)
{
uint8_t v___x_132_; 
v___x_132_ = 0;
return v___x_132_;
}
else
{
uint8_t v___x_133_; 
v___x_133_ = 1;
return v___x_133_;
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
lean_object* v_graph_187_; lean_object* v_revDeps_188_; lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_215_; 
v_graph_187_ = lean_ctor_get(v_info_185_, 0);
v_revDeps_188_ = lean_ctor_get(v_info_185_, 1);
v_isSharedCheck_215_ = !lean_is_exclusive(v_info_185_);
if (v_isSharedCheck_215_ == 0)
{
v___x_190_ = v_info_185_;
v_isShared_191_ = v_isSharedCheck_215_;
goto v_resetjp_189_;
}
else
{
lean_inc(v_revDeps_188_);
lean_inc(v_graph_187_);
lean_dec(v_info_185_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_215_;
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
lean_object* v_v_209_; lean_object* v___x_210_; lean_object* v_xs_x27_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
v_v_209_ = lean_array_fget(v_graph_187_, v_funIdx_183_);
v___x_210_ = lean_box(0);
v_xs_x27_211_ = lean_array_fset(v_graph_187_, v_funIdx_183_, v___x_210_);
v___x_212_ = lean_box(0);
v___x_213_ = lean_array_set(v_v_209_, v_paramIdx_184_, v___x_212_);
v___x_214_ = lean_array_fset(v_xs_x27_211_, v_funIdx_183_, v___x_213_);
v___y_194_ = v___x_214_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParams_Info_setVarying_spec__0(lean_object* v_funIdx_216_, lean_object* v_as_217_, size_t v_sz_218_, size_t v_i_219_, lean_object* v_b_220_){
_start:
{
uint8_t v___x_221_; 
v___x_221_ = lean_usize_dec_lt(v_i_219_, v_sz_218_);
if (v___x_221_ == 0)
{
return v_b_220_;
}
else
{
lean_object* v_a_222_; lean_object* v___x_223_; size_t v___x_224_; size_t v___x_225_; 
v_a_222_ = lean_array_uget_borrowed(v_as_217_, v_i_219_);
lean_inc(v_a_222_);
v___x_223_ = l_Lean_Elab_FixedParams_Info_setVarying(v_funIdx_216_, v_a_222_, v_b_220_);
v___x_224_ = ((size_t)1ULL);
v___x_225_ = lean_usize_add(v_i_219_, v___x_224_);
v_i_219_ = v___x_225_;
v_b_220_ = v___x_223_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParams_Info_setVarying_spec__0___boxed(lean_object* v_funIdx_227_, lean_object* v_as_228_, lean_object* v_sz_229_, lean_object* v_i_230_, lean_object* v_b_231_){
_start:
{
size_t v_sz_boxed_232_; size_t v_i_boxed_233_; lean_object* v_res_234_; 
v_sz_boxed_232_ = lean_unbox_usize(v_sz_229_);
lean_dec(v_sz_229_);
v_i_boxed_233_ = lean_unbox_usize(v_i_230_);
lean_dec(v_i_230_);
v_res_234_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParams_Info_setVarying_spec__0(v_funIdx_227_, v_as_228_, v_sz_boxed_232_, v_i_boxed_233_, v_b_231_);
lean_dec_ref(v_as_228_);
lean_dec(v_funIdx_227_);
return v_res_234_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2___redArg___boxed(lean_object* v_upperBound_235_, lean_object* v_funIdx_236_, lean_object* v_paramIdx_237_, lean_object* v_a_238_, lean_object* v_b_239_){
_start:
{
lean_object* v_res_240_; 
v_res_240_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2___redArg(v_upperBound_235_, v_funIdx_236_, v_paramIdx_237_, v_a_238_, v_b_239_);
lean_dec(v_funIdx_236_);
lean_dec(v_upperBound_235_);
return v_res_240_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1___redArg___boxed(lean_object* v_upperBound_241_, lean_object* v_next_242_, lean_object* v_funIdx_243_, lean_object* v_paramIdx_244_, lean_object* v_a_245_, lean_object* v_b_246_){
_start:
{
lean_object* v_res_247_; 
v_res_247_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1___redArg(v_upperBound_241_, v_next_242_, v_funIdx_243_, v_paramIdx_244_, v_a_245_, v_b_246_);
lean_dec(v_funIdx_243_);
lean_dec(v_next_242_);
lean_dec(v_upperBound_241_);
return v_res_247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_setVarying___boxed(lean_object* v_funIdx_248_, lean_object* v_paramIdx_249_, lean_object* v_info_250_){
_start:
{
lean_object* v_res_251_; 
v_res_251_ = l_Lean_Elab_FixedParams_Info_setVarying(v_funIdx_248_, v_paramIdx_249_, v_info_250_);
lean_dec(v_funIdx_248_);
return v_res_251_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1(lean_object* v_upperBound_252_, lean_object* v_next_253_, lean_object* v_funIdx_254_, lean_object* v_paramIdx_255_, lean_object* v_inst_256_, lean_object* v_R_257_, lean_object* v_a_258_, lean_object* v_b_259_, lean_object* v_c_260_){
_start:
{
lean_object* v___x_261_; 
v___x_261_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1___redArg(v_upperBound_252_, v_next_253_, v_funIdx_254_, v_paramIdx_255_, v_a_258_, v_b_259_);
return v___x_261_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1___boxed(lean_object* v_upperBound_262_, lean_object* v_next_263_, lean_object* v_funIdx_264_, lean_object* v_paramIdx_265_, lean_object* v_inst_266_, lean_object* v_R_267_, lean_object* v_a_268_, lean_object* v_b_269_, lean_object* v_c_270_){
_start:
{
lean_object* v_res_271_; 
v_res_271_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__1(v_upperBound_262_, v_next_263_, v_funIdx_264_, v_paramIdx_265_, v_inst_266_, v_R_267_, v_a_268_, v_b_269_, v_c_270_);
lean_dec(v_funIdx_264_);
lean_dec(v_next_263_);
lean_dec(v_upperBound_262_);
return v_res_271_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2(lean_object* v_upperBound_272_, lean_object* v_funIdx_273_, lean_object* v_paramIdx_274_, lean_object* v_inst_275_, lean_object* v_R_276_, lean_object* v_a_277_, lean_object* v_b_278_, lean_object* v_c_279_){
_start:
{
lean_object* v___x_280_; 
v___x_280_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2___redArg(v_upperBound_272_, v_funIdx_273_, v_paramIdx_274_, v_a_277_, v_b_278_);
return v___x_280_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2___boxed(lean_object* v_upperBound_281_, lean_object* v_funIdx_282_, lean_object* v_paramIdx_283_, lean_object* v_inst_284_, lean_object* v_R_285_, lean_object* v_a_286_, lean_object* v_b_287_, lean_object* v_c_288_){
_start:
{
lean_object* v_res_289_; 
v_res_289_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setVarying_spec__2(v_upperBound_281_, v_funIdx_282_, v_paramIdx_283_, v_inst_284_, v_R_285_, v_a_286_, v_b_287_, v_c_288_);
lean_dec(v_funIdx_282_);
lean_dec(v_upperBound_281_);
return v_res_289_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_getCallerParam_x3f(lean_object* v_calleeIdx_290_, lean_object* v_argIdx_291_, lean_object* v_callerIdx_292_, lean_object* v_info_293_){
_start:
{
lean_object* v_graph_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v_graph_294_ = lean_ctor_get(v_info_293_, 0);
v___x_295_ = lean_box(0);
v___x_296_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_297_ = lean_array_get_borrowed(v___x_296_, v_graph_294_, v_calleeIdx_290_);
v___x_298_ = lean_array_get_borrowed(v___x_295_, v___x_297_, v_argIdx_291_);
if (lean_obj_tag(v___x_298_) == 0)
{
return v___x_295_;
}
else
{
lean_object* v_val_299_; lean_object* v___x_300_; 
v_val_299_ = lean_ctor_get(v___x_298_, 0);
v___x_300_ = lean_array_get_borrowed(v___x_295_, v_val_299_, v_callerIdx_292_);
lean_inc(v___x_300_);
return v___x_300_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_getCallerParam_x3f___boxed(lean_object* v_calleeIdx_301_, lean_object* v_argIdx_302_, lean_object* v_callerIdx_303_, lean_object* v_info_304_){
_start:
{
lean_object* v_res_305_; 
v_res_305_ = l_Lean_Elab_FixedParams_Info_getCallerParam_x3f(v_calleeIdx_301_, v_argIdx_302_, v_callerIdx_303_, v_info_304_);
lean_dec_ref(v_info_304_);
lean_dec(v_callerIdx_303_);
lean_dec(v_argIdx_302_);
lean_dec(v_calleeIdx_301_);
return v_res_305_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2___redArg(lean_object* v_upperBound_306_, lean_object* v_val_307_, lean_object* v_calleeIdx_308_, lean_object* v_argIdx_309_, lean_object* v_a_310_, lean_object* v_b_311_){
_start:
{
lean_object* v_a_313_; uint8_t v___x_317_; 
v___x_317_ = lean_nat_dec_lt(v_a_310_, v_upperBound_306_);
if (v___x_317_ == 0)
{
lean_dec(v_a_310_);
lean_dec(v_argIdx_309_);
return v_b_311_;
}
else
{
lean_object* v___x_318_; 
v___x_318_ = lean_array_fget_borrowed(v_val_307_, v_a_310_);
if (lean_obj_tag(v___x_318_) == 1)
{
lean_object* v_val_319_; lean_object* v___x_320_; 
v_val_319_ = lean_ctor_get(v___x_318_, 0);
lean_inc(v_val_319_);
lean_inc(v_argIdx_309_);
v___x_320_ = l_Lean_Elab_FixedParams_Info_setCallerParam(v_calleeIdx_308_, v_argIdx_309_, v_a_310_, v_val_319_, v_b_311_);
v_a_313_ = v___x_320_;
goto v___jp_312_;
}
else
{
v_a_313_ = v_b_311_;
goto v___jp_312_;
}
}
v___jp_312_:
{
lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_314_ = lean_unsigned_to_nat(1u);
v___x_315_ = lean_nat_add(v_a_310_, v___x_314_);
lean_dec(v_a_310_);
v_a_310_ = v___x_315_;
v_b_311_ = v_a_313_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_setCallerParam(lean_object* v_calleeIdx_321_, lean_object* v_argIdx_322_, lean_object* v_callerIdx_323_, lean_object* v_paramIdx_324_, lean_object* v_info_325_){
_start:
{
lean_object* v_info_327_; lean_object* v_graph_328_; uint8_t v___x_332_; 
v___x_332_ = l_Lean_Elab_FixedParams_Info_mayBeFixed(v_calleeIdx_321_, v_argIdx_322_, v_info_325_);
if (v___x_332_ == 0)
{
lean_dec(v_paramIdx_324_);
lean_dec(v_argIdx_322_);
return v_info_325_;
}
else
{
uint8_t v___x_333_; 
v___x_333_ = l_Lean_Elab_FixedParams_Info_mayBeFixed(v_callerIdx_323_, v_paramIdx_324_, v_info_325_);
if (v___x_333_ == 0)
{
lean_object* v___x_334_; 
lean_dec(v_paramIdx_324_);
v___x_334_ = l_Lean_Elab_FixedParams_Info_setVarying(v_calleeIdx_321_, v_argIdx_322_, v_info_325_);
return v___x_334_;
}
else
{
lean_object* v___x_335_; 
v___x_335_ = l_Lean_Elab_FixedParams_Info_getCallerParam_x3f(v_calleeIdx_321_, v_argIdx_322_, v_callerIdx_323_, v_info_325_);
if (lean_obj_tag(v___x_335_) == 1)
{
lean_object* v_val_336_; uint8_t v___x_337_; 
v_val_336_ = lean_ctor_get(v___x_335_, 0);
lean_inc(v_val_336_);
lean_dec_ref_known(v___x_335_, 1);
v___x_337_ = lean_nat_dec_eq(v_paramIdx_324_, v_val_336_);
lean_dec(v_val_336_);
lean_dec(v_paramIdx_324_);
if (v___x_337_ == 0)
{
lean_object* v___x_338_; 
v___x_338_ = l_Lean_Elab_FixedParams_Info_setVarying(v_calleeIdx_321_, v_argIdx_322_, v_info_325_);
return v___x_338_;
}
else
{
lean_dec(v_argIdx_322_);
return v_info_325_;
}
}
else
{
lean_object* v_graph_339_; lean_object* v_revDeps_340_; lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_383_; 
lean_dec(v___x_335_);
v_graph_339_ = lean_ctor_get(v_info_325_, 0);
v_revDeps_340_ = lean_ctor_get(v_info_325_, 1);
v_isSharedCheck_383_ = !lean_is_exclusive(v_info_325_);
if (v_isSharedCheck_383_ == 0)
{
v___x_342_ = v_info_325_;
v_isShared_343_ = v_isSharedCheck_383_;
goto v_resetjp_341_;
}
else
{
lean_inc(v_revDeps_340_);
lean_inc(v_graph_339_);
lean_dec(v_info_325_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_383_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___y_347_; lean_object* v___x_358_; uint8_t v___x_359_; 
v___x_344_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_345_ = lean_box(0);
v___x_358_ = lean_array_get_size(v_graph_339_);
v___x_359_ = lean_nat_dec_lt(v_calleeIdx_321_, v___x_358_);
if (v___x_359_ == 0)
{
v___y_347_ = v_graph_339_;
goto v___jp_346_;
}
else
{
lean_object* v_v_360_; lean_object* v___x_361_; lean_object* v_xs_x27_362_; lean_object* v___y_364_; lean_object* v___x_366_; uint8_t v___x_367_; 
v_v_360_ = lean_array_fget(v_graph_339_, v_calleeIdx_321_);
v___x_361_ = lean_box(0);
v_xs_x27_362_ = lean_array_fset(v_graph_339_, v_calleeIdx_321_, v___x_361_);
v___x_366_ = lean_array_get_size(v_v_360_);
v___x_367_ = lean_nat_dec_lt(v_argIdx_322_, v___x_366_);
if (v___x_367_ == 0)
{
v___y_364_ = v_v_360_;
goto v___jp_363_;
}
else
{
lean_object* v_v_368_; lean_object* v_xs_x27_369_; lean_object* v___y_371_; 
v_v_368_ = lean_array_fget(v_v_360_, v_argIdx_322_);
v_xs_x27_369_ = lean_array_fset(v_v_360_, v_argIdx_322_, v___x_361_);
if (lean_obj_tag(v_v_368_) == 0)
{
v___y_371_ = v_v_368_;
goto v___jp_370_;
}
else
{
lean_object* v_val_373_; lean_object* v___x_375_; uint8_t v_isShared_376_; uint8_t v_isSharedCheck_382_; 
v_val_373_ = lean_ctor_get(v_v_368_, 0);
v_isSharedCheck_382_ = !lean_is_exclusive(v_v_368_);
if (v_isSharedCheck_382_ == 0)
{
v___x_375_ = v_v_368_;
v_isShared_376_ = v_isSharedCheck_382_;
goto v_resetjp_374_;
}
else
{
lean_inc(v_val_373_);
lean_dec(v_v_368_);
v___x_375_ = lean_box(0);
v_isShared_376_ = v_isSharedCheck_382_;
goto v_resetjp_374_;
}
v_resetjp_374_:
{
lean_object* v___x_378_; 
lean_inc(v_paramIdx_324_);
if (v_isShared_376_ == 0)
{
lean_ctor_set(v___x_375_, 0, v_paramIdx_324_);
v___x_378_ = v___x_375_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v_paramIdx_324_);
v___x_378_ = v_reuseFailAlloc_381_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_379_ = lean_array_set(v_val_373_, v_callerIdx_323_, v___x_378_);
v___x_380_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_380_, 0, v___x_379_);
v___y_371_ = v___x_380_;
goto v___jp_370_;
}
}
}
v___jp_370_:
{
lean_object* v___x_372_; 
v___x_372_ = lean_array_fset(v_xs_x27_369_, v_argIdx_322_, v___y_371_);
v___y_364_ = v___x_372_;
goto v___jp_363_;
}
}
v___jp_363_:
{
lean_object* v___x_365_; 
v___x_365_ = lean_array_fset(v_xs_x27_362_, v_calleeIdx_321_, v___y_364_);
v___y_347_ = v___x_365_;
goto v___jp_346_;
}
}
v___jp_346_:
{
lean_object* v_info_349_; 
lean_inc_ref(v___y_347_);
if (v_isShared_343_ == 0)
{
lean_ctor_set(v___x_342_, 0, v___y_347_);
v_info_349_ = v___x_342_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_357_; 
v_reuseFailAlloc_357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_357_, 0, v___y_347_);
lean_ctor_set(v_reuseFailAlloc_357_, 1, v_revDeps_340_);
v_info_349_ = v_reuseFailAlloc_357_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
lean_object* v___x_350_; lean_object* v___x_351_; 
v___x_350_ = lean_array_get_borrowed(v___x_344_, v___y_347_, v_callerIdx_323_);
v___x_351_ = lean_array_get_borrowed(v___x_345_, v___x_350_, v_paramIdx_324_);
if (lean_obj_tag(v___x_351_) == 1)
{
lean_object* v_val_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v_graph_356_; 
lean_inc_ref(v___x_351_);
lean_dec_ref(v___y_347_);
v_val_352_ = lean_ctor_get(v___x_351_, 0);
lean_inc(v_val_352_);
lean_dec_ref_known(v___x_351_, 1);
v___x_353_ = lean_array_get_size(v_val_352_);
v___x_354_ = lean_unsigned_to_nat(0u);
lean_inc(v_argIdx_322_);
v___x_355_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2___redArg(v___x_353_, v_val_352_, v_calleeIdx_321_, v_argIdx_322_, v___x_354_, v_info_349_);
lean_dec(v_val_352_);
v_graph_356_ = lean_ctor_get(v___x_355_, 0);
lean_inc_ref(v_graph_356_);
v_info_327_ = v___x_355_;
v_graph_328_ = v_graph_356_;
goto v___jp_326_;
}
else
{
v_info_327_ = v_info_349_;
v_graph_328_ = v___y_347_;
goto v___jp_326_;
}
}
}
}
}
}
}
v___jp_326_:
{
lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; 
v___x_329_ = lean_array_get_size(v_graph_328_);
lean_dec_ref(v_graph_328_);
v___x_330_ = lean_unsigned_to_nat(0u);
v___x_331_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1___redArg(v___x_329_, v_calleeIdx_321_, v_argIdx_322_, v_callerIdx_323_, v_paramIdx_324_, v___x_330_, v_info_327_);
lean_dec(v_argIdx_322_);
return v___x_331_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0___redArg(lean_object* v_upperBound_384_, lean_object* v_next_385_, lean_object* v_calleeIdx_386_, lean_object* v_argIdx_387_, lean_object* v_callerIdx_388_, lean_object* v_paramIdx_389_, lean_object* v_a_390_, lean_object* v_b_391_){
_start:
{
lean_object* v_a_393_; uint8_t v___x_397_; 
v___x_397_ = lean_nat_dec_lt(v_a_390_, v_upperBound_384_);
if (v___x_397_ == 0)
{
lean_dec(v_a_390_);
lean_dec(v_paramIdx_389_);
return v_b_391_;
}
else
{
lean_object* v_graph_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v_graph_398_ = lean_ctor_get(v_b_391_, 0);
v___x_399_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_400_ = lean_box(0);
v___x_401_ = lean_array_get_borrowed(v___x_399_, v_graph_398_, v_next_385_);
v___x_402_ = lean_array_get_borrowed(v___x_400_, v___x_401_, v_a_390_);
if (lean_obj_tag(v___x_402_) == 1)
{
lean_object* v_val_403_; lean_object* v___x_404_; 
v_val_403_ = lean_ctor_get(v___x_402_, 0);
v___x_404_ = lean_array_get_borrowed(v___x_400_, v_val_403_, v_calleeIdx_386_);
if (lean_obj_tag(v___x_404_) == 1)
{
lean_object* v_val_405_; uint8_t v___x_406_; 
v_val_405_ = lean_ctor_get(v___x_404_, 0);
v___x_406_ = lean_nat_dec_eq(v_val_405_, v_argIdx_387_);
if (v___x_406_ == 0)
{
v_a_393_ = v_b_391_;
goto v___jp_392_;
}
else
{
lean_object* v___x_407_; 
lean_inc(v_paramIdx_389_);
lean_inc(v_a_390_);
v___x_407_ = l_Lean_Elab_FixedParams_Info_setCallerParam(v_next_385_, v_a_390_, v_callerIdx_388_, v_paramIdx_389_, v_b_391_);
v_a_393_ = v___x_407_;
goto v___jp_392_;
}
}
else
{
v_a_393_ = v_b_391_;
goto v___jp_392_;
}
}
else
{
v_a_393_ = v_b_391_;
goto v___jp_392_;
}
}
v___jp_392_:
{
lean_object* v___x_394_; lean_object* v___x_395_; 
v___x_394_ = lean_unsigned_to_nat(1u);
v___x_395_ = lean_nat_add(v_a_390_, v___x_394_);
lean_dec(v_a_390_);
v_a_390_ = v___x_395_;
v_b_391_ = v_a_393_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1___redArg(lean_object* v_upperBound_408_, lean_object* v_calleeIdx_409_, lean_object* v_argIdx_410_, lean_object* v_callerIdx_411_, lean_object* v_paramIdx_412_, lean_object* v_a_413_, lean_object* v_b_414_){
_start:
{
uint8_t v___x_415_; 
v___x_415_ = lean_nat_dec_lt(v_a_413_, v_upperBound_408_);
if (v___x_415_ == 0)
{
lean_dec(v_a_413_);
lean_dec(v_paramIdx_412_);
return v_b_414_;
}
else
{
lean_object* v_graph_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v_graph_416_ = lean_ctor_get(v_b_414_, 0);
v___x_417_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_418_ = lean_array_get_borrowed(v___x_417_, v_graph_416_, v_a_413_);
v___x_419_ = lean_array_get_size(v___x_418_);
v___x_420_ = lean_unsigned_to_nat(0u);
lean_inc(v_paramIdx_412_);
v___x_421_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0___redArg(v___x_419_, v_a_413_, v_calleeIdx_409_, v_argIdx_410_, v_callerIdx_411_, v_paramIdx_412_, v___x_420_, v_b_414_);
v___x_422_ = lean_unsigned_to_nat(1u);
v___x_423_ = lean_nat_add(v_a_413_, v___x_422_);
lean_dec(v_a_413_);
v_a_413_ = v___x_423_;
v_b_414_ = v___x_421_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1___redArg___boxed(lean_object* v_upperBound_425_, lean_object* v_calleeIdx_426_, lean_object* v_argIdx_427_, lean_object* v_callerIdx_428_, lean_object* v_paramIdx_429_, lean_object* v_a_430_, lean_object* v_b_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1___redArg(v_upperBound_425_, v_calleeIdx_426_, v_argIdx_427_, v_callerIdx_428_, v_paramIdx_429_, v_a_430_, v_b_431_);
lean_dec(v_callerIdx_428_);
lean_dec(v_argIdx_427_);
lean_dec(v_calleeIdx_426_);
lean_dec(v_upperBound_425_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2___redArg___boxed(lean_object* v_upperBound_433_, lean_object* v_val_434_, lean_object* v_calleeIdx_435_, lean_object* v_argIdx_436_, lean_object* v_a_437_, lean_object* v_b_438_){
_start:
{
lean_object* v_res_439_; 
v_res_439_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2___redArg(v_upperBound_433_, v_val_434_, v_calleeIdx_435_, v_argIdx_436_, v_a_437_, v_b_438_);
lean_dec(v_calleeIdx_435_);
lean_dec_ref(v_val_434_);
lean_dec(v_upperBound_433_);
return v_res_439_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0___redArg___boxed(lean_object* v_upperBound_440_, lean_object* v_next_441_, lean_object* v_calleeIdx_442_, lean_object* v_argIdx_443_, lean_object* v_callerIdx_444_, lean_object* v_paramIdx_445_, lean_object* v_a_446_, lean_object* v_b_447_){
_start:
{
lean_object* v_res_448_; 
v_res_448_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0___redArg(v_upperBound_440_, v_next_441_, v_calleeIdx_442_, v_argIdx_443_, v_callerIdx_444_, v_paramIdx_445_, v_a_446_, v_b_447_);
lean_dec(v_callerIdx_444_);
lean_dec(v_argIdx_443_);
lean_dec(v_calleeIdx_442_);
lean_dec(v_next_441_);
lean_dec(v_upperBound_440_);
return v_res_448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_setCallerParam___boxed(lean_object* v_calleeIdx_449_, lean_object* v_argIdx_450_, lean_object* v_callerIdx_451_, lean_object* v_paramIdx_452_, lean_object* v_info_453_){
_start:
{
lean_object* v_res_454_; 
v_res_454_ = l_Lean_Elab_FixedParams_Info_setCallerParam(v_calleeIdx_449_, v_argIdx_450_, v_callerIdx_451_, v_paramIdx_452_, v_info_453_);
lean_dec(v_callerIdx_451_);
lean_dec(v_calleeIdx_449_);
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0(lean_object* v_upperBound_455_, lean_object* v_next_456_, lean_object* v_calleeIdx_457_, lean_object* v_argIdx_458_, lean_object* v_callerIdx_459_, lean_object* v_paramIdx_460_, lean_object* v_inst_461_, lean_object* v_R_462_, lean_object* v_a_463_, lean_object* v_b_464_, lean_object* v_c_465_){
_start:
{
lean_object* v___x_466_; 
v___x_466_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0___redArg(v_upperBound_455_, v_next_456_, v_calleeIdx_457_, v_argIdx_458_, v_callerIdx_459_, v_paramIdx_460_, v_a_463_, v_b_464_);
return v___x_466_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0___boxed(lean_object* v_upperBound_467_, lean_object* v_next_468_, lean_object* v_calleeIdx_469_, lean_object* v_argIdx_470_, lean_object* v_callerIdx_471_, lean_object* v_paramIdx_472_, lean_object* v_inst_473_, lean_object* v_R_474_, lean_object* v_a_475_, lean_object* v_b_476_, lean_object* v_c_477_){
_start:
{
lean_object* v_res_478_; 
v_res_478_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__0(v_upperBound_467_, v_next_468_, v_calleeIdx_469_, v_argIdx_470_, v_callerIdx_471_, v_paramIdx_472_, v_inst_473_, v_R_474_, v_a_475_, v_b_476_, v_c_477_);
lean_dec(v_callerIdx_471_);
lean_dec(v_argIdx_470_);
lean_dec(v_calleeIdx_469_);
lean_dec(v_next_468_);
lean_dec(v_upperBound_467_);
return v_res_478_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1(lean_object* v_upperBound_479_, lean_object* v_calleeIdx_480_, lean_object* v_argIdx_481_, lean_object* v_callerIdx_482_, lean_object* v_paramIdx_483_, lean_object* v_inst_484_, lean_object* v_R_485_, lean_object* v_a_486_, lean_object* v_b_487_, lean_object* v_c_488_){
_start:
{
lean_object* v___x_489_; 
v___x_489_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1___redArg(v_upperBound_479_, v_calleeIdx_480_, v_argIdx_481_, v_callerIdx_482_, v_paramIdx_483_, v_a_486_, v_b_487_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1___boxed(lean_object* v_upperBound_490_, lean_object* v_calleeIdx_491_, lean_object* v_argIdx_492_, lean_object* v_callerIdx_493_, lean_object* v_paramIdx_494_, lean_object* v_inst_495_, lean_object* v_R_496_, lean_object* v_a_497_, lean_object* v_b_498_, lean_object* v_c_499_){
_start:
{
lean_object* v_res_500_; 
v_res_500_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__1(v_upperBound_490_, v_calleeIdx_491_, v_argIdx_492_, v_callerIdx_493_, v_paramIdx_494_, v_inst_495_, v_R_496_, v_a_497_, v_b_498_, v_c_499_);
lean_dec(v_callerIdx_493_);
lean_dec(v_argIdx_492_);
lean_dec(v_calleeIdx_491_);
lean_dec(v_upperBound_490_);
return v_res_500_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2(lean_object* v_upperBound_501_, lean_object* v_val_502_, lean_object* v_calleeIdx_503_, lean_object* v_argIdx_504_, lean_object* v_inst_505_, lean_object* v_R_506_, lean_object* v_a_507_, lean_object* v_b_508_, lean_object* v_c_509_){
_start:
{
lean_object* v___x_510_; 
v___x_510_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2___redArg(v_upperBound_501_, v_val_502_, v_calleeIdx_503_, v_argIdx_504_, v_a_507_, v_b_508_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2___boxed(lean_object* v_upperBound_511_, lean_object* v_val_512_, lean_object* v_calleeIdx_513_, lean_object* v_argIdx_514_, lean_object* v_inst_515_, lean_object* v_R_516_, lean_object* v_a_517_, lean_object* v_b_518_, lean_object* v_c_519_){
_start:
{
lean_object* v_res_520_; 
v_res_520_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParams_Info_setCallerParam_spec__2(v_upperBound_511_, v_val_512_, v_calleeIdx_513_, v_argIdx_514_, v_inst_515_, v_R_516_, v_a_517_, v_b_518_, v_c_519_);
lean_dec(v_calleeIdx_513_);
lean_dec_ref(v_val_512_);
lean_dec(v_upperBound_511_);
return v_res_520_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Elab_FixedParams_Info_format_spec__2(lean_object* v_a_521_){
_start:
{
lean_object* v___x_522_; 
v___x_522_ = lean_nat_to_int(v_a_521_);
return v___x_522_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Lean_Elab_FixedParams_Info_format_spec__1_spec__1(lean_object* v_x_523_, lean_object* v_x_524_, lean_object* v_x_525_){
_start:
{
if (lean_obj_tag(v_x_525_) == 0)
{
lean_dec(v_x_523_);
return v_x_524_;
}
else
{
lean_object* v_head_526_; lean_object* v_tail_527_; lean_object* v___x_529_; uint8_t v_isShared_530_; uint8_t v_isSharedCheck_536_; 
v_head_526_ = lean_ctor_get(v_x_525_, 0);
v_tail_527_ = lean_ctor_get(v_x_525_, 1);
v_isSharedCheck_536_ = !lean_is_exclusive(v_x_525_);
if (v_isSharedCheck_536_ == 0)
{
v___x_529_ = v_x_525_;
v_isShared_530_ = v_isSharedCheck_536_;
goto v_resetjp_528_;
}
else
{
lean_inc(v_tail_527_);
lean_inc(v_head_526_);
lean_dec(v_x_525_);
v___x_529_ = lean_box(0);
v_isShared_530_ = v_isSharedCheck_536_;
goto v_resetjp_528_;
}
v_resetjp_528_:
{
lean_object* v___x_532_; 
lean_inc(v_x_523_);
if (v_isShared_530_ == 0)
{
lean_ctor_set_tag(v___x_529_, 5);
lean_ctor_set(v___x_529_, 1, v_x_523_);
lean_ctor_set(v___x_529_, 0, v_x_524_);
v___x_532_ = v___x_529_;
goto v_reusejp_531_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v_x_524_);
lean_ctor_set(v_reuseFailAlloc_535_, 1, v_x_523_);
v___x_532_ = v_reuseFailAlloc_535_;
goto v_reusejp_531_;
}
v_reusejp_531_:
{
lean_object* v___x_533_; 
v___x_533_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_533_, 0, v___x_532_);
lean_ctor_set(v___x_533_, 1, v_head_526_);
v_x_524_ = v___x_533_;
v_x_525_ = v_tail_527_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Lean_Elab_FixedParams_Info_format_spec__1(lean_object* v_x_537_, lean_object* v_x_538_){
_start:
{
if (lean_obj_tag(v_x_537_) == 0)
{
lean_object* v___x_539_; 
lean_dec(v_x_538_);
v___x_539_ = lean_box(0);
return v___x_539_;
}
else
{
lean_object* v_tail_540_; 
v_tail_540_ = lean_ctor_get(v_x_537_, 1);
if (lean_obj_tag(v_tail_540_) == 0)
{
lean_object* v_head_541_; 
lean_dec(v_x_538_);
v_head_541_ = lean_ctor_get(v_x_537_, 0);
lean_inc(v_head_541_);
lean_dec_ref_known(v_x_537_, 2);
return v_head_541_;
}
else
{
lean_object* v_head_542_; lean_object* v___x_543_; 
lean_inc_ref(v_tail_540_);
v_head_542_ = lean_ctor_get(v_x_537_, 0);
lean_inc(v_head_542_);
lean_dec_ref_known(v_x_537_, 2);
v___x_543_ = l_List_foldl___at___00Std_Format_joinSep___at___00Lean_Elab_FixedParams_Info_format_spec__1_spec__1(v_x_538_, v_head_542_, v_tail_540_);
return v___x_543_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0(lean_object* v_a_550_, lean_object* v_a_551_){
_start:
{
if (lean_obj_tag(v_a_550_) == 0)
{
lean_object* v___x_552_; 
v___x_552_ = l_List_reverse___redArg(v_a_551_);
return v___x_552_;
}
else
{
lean_object* v_head_553_; lean_object* v_tail_554_; lean_object* v___x_556_; uint8_t v_isShared_557_; uint8_t v_isSharedCheck_578_; 
v_head_553_ = lean_ctor_get(v_a_550_, 0);
v_tail_554_ = lean_ctor_get(v_a_550_, 1);
v_isSharedCheck_578_ = !lean_is_exclusive(v_a_550_);
if (v_isSharedCheck_578_ == 0)
{
v___x_556_ = v_a_550_;
v_isShared_557_ = v_isSharedCheck_578_;
goto v_resetjp_555_;
}
else
{
lean_inc(v_tail_554_);
lean_inc(v_head_553_);
lean_dec(v_a_550_);
v___x_556_ = lean_box(0);
v_isShared_557_ = v_isSharedCheck_578_;
goto v_resetjp_555_;
}
v_resetjp_555_:
{
lean_object* v___y_559_; 
if (lean_obj_tag(v_head_553_) == 0)
{
lean_object* v___x_564_; 
v___x_564_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__1));
v___y_559_ = v___x_564_;
goto v___jp_558_;
}
else
{
lean_object* v_val_565_; lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_577_; 
v_val_565_ = lean_ctor_get(v_head_553_, 0);
v_isSharedCheck_577_ = !lean_is_exclusive(v_head_553_);
if (v_isSharedCheck_577_ == 0)
{
v___x_567_ = v_head_553_;
v_isShared_568_ = v_isSharedCheck_577_;
goto v_resetjp_566_;
}
else
{
lean_inc(v_val_565_);
lean_dec(v_head_553_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_577_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_574_; 
v___x_569_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0___closed__3));
v___x_570_ = lean_unsigned_to_nat(1u);
v___x_571_ = lean_nat_add(v_val_565_, v___x_570_);
lean_dec(v_val_565_);
v___x_572_ = l_Nat_reprFast(v___x_571_);
lean_dec(v___x_571_);
if (v_isShared_568_ == 0)
{
lean_ctor_set_tag(v___x_567_, 3);
lean_ctor_set(v___x_567_, 0, v___x_572_);
v___x_574_ = v___x_567_;
goto v_reusejp_573_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v___x_572_);
v___x_574_ = v_reuseFailAlloc_576_;
goto v_reusejp_573_;
}
v_reusejp_573_:
{
lean_object* v___x_575_; 
v___x_575_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_575_, 0, v___x_569_);
lean_ctor_set(v___x_575_, 1, v___x_574_);
v___y_559_ = v___x_575_;
goto v___jp_558_;
}
}
}
v___jp_558_:
{
lean_object* v___x_561_; 
if (v_isShared_557_ == 0)
{
lean_ctor_set(v___x_556_, 1, v_a_551_);
lean_ctor_set(v___x_556_, 0, v___y_559_);
v___x_561_ = v___x_556_;
goto v_reusejp_560_;
}
else
{
lean_object* v_reuseFailAlloc_563_; 
v_reuseFailAlloc_563_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_563_, 0, v___y_559_);
lean_ctor_set(v_reuseFailAlloc_563_, 1, v_a_551_);
v___x_561_ = v_reuseFailAlloc_563_;
goto v_reusejp_560_;
}
v_reusejp_560_:
{
v_a_550_ = v_tail_554_;
v_a_551_ = v___x_561_;
goto _start;
}
}
}
}
}
}
static lean_object* _init_l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__6(void){
_start:
{
lean_object* v___x_587_; lean_object* v___x_588_; 
v___x_587_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__4));
v___x_588_ = lean_string_length(v___x_587_);
return v___x_588_;
}
}
static lean_object* _init_l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__7(void){
_start:
{
lean_object* v___x_589_; lean_object* v___x_590_; 
v___x_589_ = lean_obj_once(&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__6, &l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__6_once, _init_l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__6);
v___x_590_ = lean_nat_to_int(v___x_589_);
return v___x_590_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3(lean_object* v_a_595_, lean_object* v_a_596_){
_start:
{
if (lean_obj_tag(v_a_595_) == 0)
{
lean_object* v___x_597_; 
v___x_597_ = l_List_reverse___redArg(v_a_596_);
return v___x_597_;
}
else
{
lean_object* v_head_598_; lean_object* v_tail_599_; lean_object* v___x_601_; uint8_t v_isShared_602_; uint8_t v_isSharedCheck_624_; 
v_head_598_ = lean_ctor_get(v_a_595_, 0);
v_tail_599_ = lean_ctor_get(v_a_595_, 1);
v_isSharedCheck_624_ = !lean_is_exclusive(v_a_595_);
if (v_isSharedCheck_624_ == 0)
{
v___x_601_ = v_a_595_;
v_isShared_602_ = v_isSharedCheck_624_;
goto v_resetjp_600_;
}
else
{
lean_inc(v_tail_599_);
lean_inc(v_head_598_);
lean_dec(v_a_595_);
v___x_601_ = lean_box(0);
v_isShared_602_ = v_isSharedCheck_624_;
goto v_resetjp_600_;
}
v_resetjp_600_:
{
lean_object* v___y_604_; 
if (lean_obj_tag(v_head_598_) == 0)
{
lean_object* v___x_609_; 
v___x_609_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__1));
v___y_604_ = v___x_609_;
goto v___jp_603_;
}
else
{
lean_object* v_val_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; uint8_t v___x_622_; lean_object* v___x_623_; 
v_val_610_ = lean_ctor_get(v_head_598_, 0);
lean_inc(v_val_610_);
lean_dec_ref_known(v_head_598_, 1);
v___x_611_ = lean_array_to_list(v_val_610_);
v___x_612_ = lean_box(0);
v___x_613_ = l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__0(v___x_611_, v___x_612_);
v___x_614_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__3));
v___x_615_ = l_Std_Format_joinSep___at___00Lean_Elab_FixedParams_Info_format_spec__1(v___x_613_, v___x_614_);
v___x_616_ = lean_obj_once(&l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__7, &l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__7_once, _init_l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__7);
v___x_617_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__8));
v___x_618_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_618_, 0, v___x_617_);
lean_ctor_set(v___x_618_, 1, v___x_615_);
v___x_619_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_620_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_620_, 0, v___x_618_);
lean_ctor_set(v___x_620_, 1, v___x_619_);
v___x_621_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_621_, 0, v___x_616_);
lean_ctor_set(v___x_621_, 1, v___x_620_);
v___x_622_ = 0;
v___x_623_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_623_, 0, v___x_621_);
lean_ctor_set_uint8(v___x_623_, sizeof(void*)*1, v___x_622_);
v___y_604_ = v___x_623_;
goto v___jp_603_;
}
v___jp_603_:
{
lean_object* v___x_606_; 
if (v_isShared_602_ == 0)
{
lean_ctor_set(v___x_601_, 1, v_a_596_);
lean_ctor_set(v___x_601_, 0, v___y_604_);
v___x_606_ = v___x_601_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v___y_604_);
lean_ctor_set(v_reuseFailAlloc_608_, 1, v_a_596_);
v___x_606_ = v_reuseFailAlloc_608_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
v_a_595_ = v_tail_599_;
v_a_596_ = v___x_606_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__4(lean_object* v_a_628_, lean_object* v_a_629_){
_start:
{
if (lean_obj_tag(v_a_628_) == 0)
{
lean_object* v___x_630_; 
v___x_630_ = l_List_reverse___redArg(v_a_629_);
return v___x_630_;
}
else
{
lean_object* v_head_631_; lean_object* v_tail_632_; lean_object* v___x_634_; uint8_t v_isShared_635_; uint8_t v_isSharedCheck_647_; 
v_head_631_ = lean_ctor_get(v_a_628_, 0);
v_tail_632_ = lean_ctor_get(v_a_628_, 1);
v_isSharedCheck_647_ = !lean_is_exclusive(v_a_628_);
if (v_isSharedCheck_647_ == 0)
{
v___x_634_ = v_a_628_;
v_isShared_635_ = v_isSharedCheck_647_;
goto v_resetjp_633_;
}
else
{
lean_inc(v_tail_632_);
lean_inc(v_head_631_);
lean_dec(v_a_628_);
v___x_634_ = lean_box(0);
v_isShared_635_ = v_isSharedCheck_647_;
goto v_resetjp_633_;
}
v_resetjp_633_:
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_644_; 
v___x_636_ = lean_array_to_list(v_head_631_);
v___x_637_ = lean_box(0);
v___x_638_ = l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3(v___x_636_, v___x_637_);
v___x_639_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__3));
v___x_640_ = l_Std_Format_joinSep___at___00Lean_Elab_FixedParams_Info_format_spec__1(v___x_638_, v___x_639_);
v___x_641_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__4___closed__1));
v___x_642_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_642_, 0, v___x_641_);
lean_ctor_set(v___x_642_, 1, v___x_640_);
if (v_isShared_635_ == 0)
{
lean_ctor_set(v___x_634_, 1, v_a_629_);
lean_ctor_set(v___x_634_, 0, v___x_642_);
v___x_644_ = v___x_634_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v___x_642_);
lean_ctor_set(v_reuseFailAlloc_646_, 1, v_a_629_);
v___x_644_ = v_reuseFailAlloc_646_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
v_a_628_ = v_tail_632_;
v_a_629_ = v___x_644_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParams_Info_format(lean_object* v_info_648_){
_start:
{
lean_object* v_graph_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; 
v_graph_649_ = lean_ctor_get(v_info_648_, 0);
lean_inc_ref(v_graph_649_);
lean_dec_ref(v_info_648_);
v___x_650_ = lean_array_to_list(v_graph_649_);
v___x_651_ = lean_box(0);
v___x_652_ = l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__4(v___x_650_, v___x_651_);
v___x_653_ = lean_box(1);
v___x_654_ = l_Std_Format_joinSep___at___00Lean_Elab_FixedParams_Info_format_spec__1(v___x_652_, v___x_653_);
return v___x_654_;
}
}
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__0(lean_object* v_x_657_){
_start:
{
uint8_t v___x_658_; 
v___x_658_ = 0;
return v___x_658_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__0___boxed(lean_object* v_x_659_){
_start:
{
uint8_t v_res_660_; lean_object* v_r_661_; 
v_res_660_ = l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__0(v_x_659_);
lean_dec(v_x_659_);
v_r_661_ = lean_box(v_res_660_);
return v_r_661_;
}
}
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__1(lean_object* v_fvarId_662_, lean_object* v_x_663_){
_start:
{
uint8_t v___x_664_; 
v___x_664_ = l_Lean_instBEqFVarId_beq(v_fvarId_662_, v_x_663_);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__1___boxed(lean_object* v_fvarId_665_, lean_object* v_x_666_){
_start:
{
uint8_t v_res_667_; lean_object* v_r_668_; 
v_res_667_ = l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__1(v_fvarId_665_, v_x_666_);
lean_dec(v_x_666_);
lean_dec(v_fvarId_665_);
v_r_668_ = lean_box(v_res_667_);
return v_r_668_;
}
}
static lean_object* _init_l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; 
v___x_670_ = lean_box(0);
v___x_671_ = lean_unsigned_to_nat(16u);
v___x_672_ = lean_mk_array(v___x_671_, v___x_670_);
return v___x_672_;
}
}
static lean_object* _init_l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_673_ = lean_obj_once(&l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__1, &l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__1_once, _init_l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__1);
v___x_674_ = lean_unsigned_to_nat(0u);
v___x_675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_675_, 0, v___x_674_);
lean_ctor_set(v___x_675_, 1, v___x_673_);
return v___x_675_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg(lean_object* v_e_676_, lean_object* v_fvarId_677_, lean_object* v___y_678_){
_start:
{
lean_object* v___f_680_; lean_object* v___f_681_; lean_object* v___x_682_; uint8_t v_fst_684_; lean_object* v_mctx_685_; lean_object* v___y_703_; lean_object* v_mctx_708_; lean_object* v___x_709_; lean_object* v___x_710_; uint8_t v___x_711_; 
v___f_680_ = ((lean_object*)(l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__0));
v___f_681_ = lean_alloc_closure((void*)(l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_681_, 0, v_fvarId_677_);
v___x_682_ = lean_st_ref_get(v___y_678_);
v_mctx_708_ = lean_ctor_get(v___x_682_, 0);
lean_inc_ref_n(v_mctx_708_, 2);
lean_dec(v___x_682_);
v___x_709_ = lean_obj_once(&l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2, &l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2_once, _init_l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2);
v___x_710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_710_, 0, v___x_709_);
lean_ctor_set(v___x_710_, 1, v_mctx_708_);
v___x_711_ = l_Lean_Expr_hasFVar(v_e_676_);
if (v___x_711_ == 0)
{
uint8_t v___x_712_; 
v___x_712_ = l_Lean_Expr_hasMVar(v_e_676_);
if (v___x_712_ == 0)
{
lean_dec_ref_known(v___x_710_, 2);
lean_dec_ref(v___f_681_);
lean_dec_ref(v_e_676_);
v_fst_684_ = v___x_712_;
v_mctx_685_ = v_mctx_708_;
goto v___jp_683_;
}
else
{
lean_object* v___x_713_; 
lean_dec_ref(v_mctx_708_);
v___x_713_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_681_, v___f_680_, v_e_676_, v___x_710_);
v___y_703_ = v___x_713_;
goto v___jp_702_;
}
}
else
{
lean_object* v___x_714_; 
lean_dec_ref(v_mctx_708_);
v___x_714_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_681_, v___f_680_, v_e_676_, v___x_710_);
v___y_703_ = v___x_714_;
goto v___jp_702_;
}
v___jp_683_:
{
lean_object* v___x_686_; lean_object* v_cache_687_; lean_object* v_zetaDeltaFVarIds_688_; lean_object* v_postponed_689_; lean_object* v_diag_690_; lean_object* v___x_692_; uint8_t v_isShared_693_; uint8_t v_isSharedCheck_700_; 
v___x_686_ = lean_st_ref_take(v___y_678_);
v_cache_687_ = lean_ctor_get(v___x_686_, 1);
v_zetaDeltaFVarIds_688_ = lean_ctor_get(v___x_686_, 2);
v_postponed_689_ = lean_ctor_get(v___x_686_, 3);
v_diag_690_ = lean_ctor_get(v___x_686_, 4);
v_isSharedCheck_700_ = !lean_is_exclusive(v___x_686_);
if (v_isSharedCheck_700_ == 0)
{
lean_object* v_unused_701_; 
v_unused_701_ = lean_ctor_get(v___x_686_, 0);
lean_dec(v_unused_701_);
v___x_692_ = v___x_686_;
v_isShared_693_ = v_isSharedCheck_700_;
goto v_resetjp_691_;
}
else
{
lean_inc(v_diag_690_);
lean_inc(v_postponed_689_);
lean_inc(v_zetaDeltaFVarIds_688_);
lean_inc(v_cache_687_);
lean_dec(v___x_686_);
v___x_692_ = lean_box(0);
v_isShared_693_ = v_isSharedCheck_700_;
goto v_resetjp_691_;
}
v_resetjp_691_:
{
lean_object* v___x_695_; 
if (v_isShared_693_ == 0)
{
lean_ctor_set(v___x_692_, 0, v_mctx_685_);
v___x_695_ = v___x_692_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v_mctx_685_);
lean_ctor_set(v_reuseFailAlloc_699_, 1, v_cache_687_);
lean_ctor_set(v_reuseFailAlloc_699_, 2, v_zetaDeltaFVarIds_688_);
lean_ctor_set(v_reuseFailAlloc_699_, 3, v_postponed_689_);
lean_ctor_set(v_reuseFailAlloc_699_, 4, v_diag_690_);
v___x_695_ = v_reuseFailAlloc_699_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v___x_696_ = lean_st_ref_put(v___y_678_, v___x_695_);
v___x_697_ = lean_box(v_fst_684_);
v___x_698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_698_, 0, v___x_697_);
return v___x_698_;
}
}
}
v___jp_702_:
{
lean_object* v_snd_704_; lean_object* v_fst_705_; lean_object* v_mctx_706_; uint8_t v___x_707_; 
v_snd_704_ = lean_ctor_get(v___y_703_, 1);
lean_inc(v_snd_704_);
v_fst_705_ = lean_ctor_get(v___y_703_, 0);
lean_inc(v_fst_705_);
lean_dec_ref(v___y_703_);
v_mctx_706_ = lean_ctor_get(v_snd_704_, 1);
lean_inc_ref(v_mctx_706_);
lean_dec(v_snd_704_);
v___x_707_ = lean_unbox(v_fst_705_);
lean_dec(v_fst_705_);
v_fst_684_ = v___x_707_;
v_mctx_685_ = v_mctx_706_;
goto v___jp_683_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___boxed(lean_object* v_e_715_, lean_object* v_fvarId_716_, lean_object* v___y_717_, lean_object* v___y_718_){
_start:
{
lean_object* v_res_719_; 
v_res_719_ = l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg(v_e_715_, v_fvarId_716_, v___y_717_);
lean_dec(v___y_717_);
return v_res_719_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0(lean_object* v_e_720_, lean_object* v_fvarId_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_){
_start:
{
lean_object* v___x_727_; 
v___x_727_ = l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg(v_e_720_, v_fvarId_721_, v___y_723_);
return v___x_727_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___boxed(lean_object* v_e_728_, lean_object* v_fvarId_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_){
_start:
{
lean_object* v_res_735_; 
v_res_735_ = l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0(v_e_728_, v_fvarId_729_, v___y_730_, v___y_731_, v___y_732_, v___y_733_);
lean_dec(v___y_733_);
lean_dec_ref(v___y_732_);
lean_dec(v___y_731_);
lean_dec_ref(v___y_730_);
return v_res_735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0(lean_object* v_k_736_, lean_object* v_b_737_, lean_object* v_c_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_){
_start:
{
lean_object* v___x_744_; 
lean_inc(v___y_742_);
lean_inc_ref(v___y_741_);
lean_inc(v___y_740_);
lean_inc_ref(v___y_739_);
v___x_744_ = lean_apply_7(v_k_736_, v_b_737_, v_c_738_, v___y_739_, v___y_740_, v___y_741_, v___y_742_, lean_box(0));
return v___x_744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0___boxed(lean_object* v_k_745_, lean_object* v_b_746_, lean_object* v_c_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_){
_start:
{
lean_object* v_res_753_; 
v_res_753_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0(v_k_745_, v_b_746_, v_c_747_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
lean_dec(v___y_751_);
lean_dec_ref(v___y_750_);
lean_dec(v___y_749_);
lean_dec_ref(v___y_748_);
return v_res_753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(lean_object* v_e_754_, lean_object* v_k_755_, uint8_t v_cleanupAnnotations_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_){
_start:
{
lean_object* v___f_762_; uint8_t v___x_763_; uint8_t v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; 
v___f_762_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_762_, 0, v_k_755_);
v___x_763_ = 1;
v___x_764_ = 0;
v___x_765_ = lean_box(0);
v___x_766_ = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_754_, v___x_763_, v___x_764_, v___x_763_, v___x_764_, v___x_765_, v___f_762_, v_cleanupAnnotations_756_, v___y_757_, v___y_758_, v___y_759_, v___y_760_);
if (lean_obj_tag(v___x_766_) == 0)
{
lean_object* v_a_767_; lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_774_; 
v_a_767_ = lean_ctor_get(v___x_766_, 0);
v_isSharedCheck_774_ = !lean_is_exclusive(v___x_766_);
if (v_isSharedCheck_774_ == 0)
{
v___x_769_ = v___x_766_;
v_isShared_770_ = v_isSharedCheck_774_;
goto v_resetjp_768_;
}
else
{
lean_inc(v_a_767_);
lean_dec(v___x_766_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_774_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v___x_772_; 
if (v_isShared_770_ == 0)
{
v___x_772_ = v___x_769_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v_a_767_);
v___x_772_ = v_reuseFailAlloc_773_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
return v___x_772_;
}
}
}
else
{
lean_object* v_a_775_; lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_782_; 
v_a_775_ = lean_ctor_get(v___x_766_, 0);
v_isSharedCheck_782_ = !lean_is_exclusive(v___x_766_);
if (v_isSharedCheck_782_ == 0)
{
v___x_777_ = v___x_766_;
v_isShared_778_ = v_isSharedCheck_782_;
goto v_resetjp_776_;
}
else
{
lean_inc(v_a_775_);
lean_dec(v___x_766_);
v___x_777_ = lean_box(0);
v_isShared_778_ = v_isSharedCheck_782_;
goto v_resetjp_776_;
}
v_resetjp_776_:
{
lean_object* v___x_780_; 
if (v_isShared_778_ == 0)
{
v___x_780_ = v___x_777_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v_a_775_);
v___x_780_ = v_reuseFailAlloc_781_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
return v___x_780_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___boxed(lean_object* v_e_783_, lean_object* v_k_784_, lean_object* v_cleanupAnnotations_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_791_; lean_object* v_res_792_; 
v_cleanupAnnotations_boxed_791_ = lean_unbox(v_cleanupAnnotations_785_);
v_res_792_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(v_e_783_, v_k_784_, v_cleanupAnnotations_boxed_791_, v___y_786_, v___y_787_, v___y_788_, v___y_789_);
lean_dec(v___y_789_);
lean_dec_ref(v___y_788_);
lean_dec(v___y_787_);
lean_dec_ref(v___y_786_);
return v_res_792_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3(lean_object* v_00_u03b1_793_, lean_object* v_e_794_, lean_object* v_k_795_, uint8_t v_cleanupAnnotations_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
lean_object* v___x_802_; 
v___x_802_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(v_e_794_, v_k_795_, v_cleanupAnnotations_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_);
return v___x_802_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___boxed(lean_object* v_00_u03b1_803_, lean_object* v_e_804_, lean_object* v_k_805_, lean_object* v_cleanupAnnotations_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_812_; lean_object* v_res_813_; 
v_cleanupAnnotations_boxed_812_ = lean_unbox(v_cleanupAnnotations_806_);
v_res_813_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3(v_00_u03b1_803_, v_e_804_, v_k_805_, v_cleanupAnnotations_boxed_812_, v___y_807_, v___y_808_, v___y_809_, v___y_810_);
lean_dec(v___y_810_);
lean_dec_ref(v___y_809_);
lean_dec(v___y_808_);
lean_dec_ref(v___y_807_);
return v_res_813_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg(lean_object* v_upperBound_814_, lean_object* v_xs_815_, lean_object* v_next_816_, lean_object* v_a_817_, lean_object* v_b_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_){
_start:
{
lean_object* v_a_825_; uint8_t v___x_829_; 
v___x_829_ = lean_nat_dec_lt(v_a_817_, v_upperBound_814_);
if (v___x_829_ == 0)
{
lean_object* v___x_830_; 
lean_dec(v_a_817_);
v___x_830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_830_, 0, v_b_818_);
return v___x_830_;
}
else
{
lean_object* v___x_831_; lean_object* v___x_832_; 
v___x_831_ = lean_array_fget_borrowed(v_xs_815_, v_a_817_);
lean_inc(v___x_831_);
v___x_832_ = lean_infer_type(v___x_831_, v___y_819_, v___y_820_, v___y_821_, v___y_822_);
if (lean_obj_tag(v___x_832_) == 0)
{
lean_object* v_a_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
v_a_833_ = lean_ctor_get(v___x_832_, 0);
lean_inc(v_a_833_);
lean_dec_ref_known(v___x_832_, 1);
v___x_834_ = lean_array_fget_borrowed(v_xs_815_, v_next_816_);
v___x_835_ = l_Lean_Expr_fvarId_x21(v___x_834_);
v___x_836_ = l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg(v_a_833_, v___x_835_, v___y_820_);
if (lean_obj_tag(v___x_836_) == 0)
{
lean_object* v_a_837_; uint8_t v___x_838_; 
v_a_837_ = lean_ctor_get(v___x_836_, 0);
lean_inc(v_a_837_);
lean_dec_ref_known(v___x_836_, 1);
v___x_838_ = lean_unbox(v_a_837_);
lean_dec(v_a_837_);
if (v___x_838_ == 0)
{
v_a_825_ = v_b_818_;
goto v___jp_824_;
}
else
{
lean_object* v___x_839_; 
lean_inc(v_a_817_);
v___x_839_ = lean_array_push(v_b_818_, v_a_817_);
v_a_825_ = v___x_839_;
goto v___jp_824_;
}
}
else
{
lean_object* v_a_840_; lean_object* v___x_842_; uint8_t v_isShared_843_; uint8_t v_isSharedCheck_847_; 
lean_dec_ref(v_b_818_);
lean_dec(v_a_817_);
v_a_840_ = lean_ctor_get(v___x_836_, 0);
v_isSharedCheck_847_ = !lean_is_exclusive(v___x_836_);
if (v_isSharedCheck_847_ == 0)
{
v___x_842_ = v___x_836_;
v_isShared_843_ = v_isSharedCheck_847_;
goto v_resetjp_841_;
}
else
{
lean_inc(v_a_840_);
lean_dec(v___x_836_);
v___x_842_ = lean_box(0);
v_isShared_843_ = v_isSharedCheck_847_;
goto v_resetjp_841_;
}
v_resetjp_841_:
{
lean_object* v___x_845_; 
if (v_isShared_843_ == 0)
{
v___x_845_ = v___x_842_;
goto v_reusejp_844_;
}
else
{
lean_object* v_reuseFailAlloc_846_; 
v_reuseFailAlloc_846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_846_, 0, v_a_840_);
v___x_845_ = v_reuseFailAlloc_846_;
goto v_reusejp_844_;
}
v_reusejp_844_:
{
return v___x_845_;
}
}
}
}
else
{
lean_object* v_a_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_855_; 
lean_dec_ref(v_b_818_);
lean_dec(v_a_817_);
v_a_848_ = lean_ctor_get(v___x_832_, 0);
v_isSharedCheck_855_ = !lean_is_exclusive(v___x_832_);
if (v_isSharedCheck_855_ == 0)
{
v___x_850_ = v___x_832_;
v_isShared_851_ = v_isSharedCheck_855_;
goto v_resetjp_849_;
}
else
{
lean_inc(v_a_848_);
lean_dec(v___x_832_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_855_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v___x_853_; 
if (v_isShared_851_ == 0)
{
v___x_853_ = v___x_850_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v_a_848_);
v___x_853_ = v_reuseFailAlloc_854_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
return v___x_853_;
}
}
}
}
v___jp_824_:
{
lean_object* v___x_826_; lean_object* v___x_827_; 
v___x_826_ = lean_unsigned_to_nat(1u);
v___x_827_ = lean_nat_add(v_a_817_, v___x_826_);
lean_dec(v_a_817_);
v_a_817_ = v___x_827_;
v_b_818_ = v_a_825_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg___boxed(lean_object* v_upperBound_856_, lean_object* v_xs_857_, lean_object* v_next_858_, lean_object* v_a_859_, lean_object* v_b_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_){
_start:
{
lean_object* v_res_866_; 
v_res_866_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg(v_upperBound_856_, v_xs_857_, v_next_858_, v_a_859_, v_b_860_, v___y_861_, v___y_862_, v___y_863_, v___y_864_);
lean_dec(v___y_864_);
lean_dec_ref(v___y_863_);
lean_dec(v___y_862_);
lean_dec_ref(v___y_861_);
lean_dec(v_next_858_);
lean_dec_ref(v_xs_857_);
lean_dec(v_upperBound_856_);
return v_res_866_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg(lean_object* v_upperBound_869_, lean_object* v___x_870_, lean_object* v_xs_871_, lean_object* v_a_872_, lean_object* v_b_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_){
_start:
{
uint8_t v___x_879_; 
v___x_879_ = lean_nat_dec_lt(v_a_872_, v_upperBound_869_);
if (v___x_879_ == 0)
{
lean_object* v___x_880_; 
lean_dec(v_a_872_);
v___x_880_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_880_, 0, v_b_873_);
return v___x_880_;
}
else
{
lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; 
v___x_881_ = lean_unsigned_to_nat(1u);
v___x_882_ = lean_nat_add(v_a_872_, v___x_881_);
v___x_883_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg___closed__0));
lean_inc(v___x_882_);
v___x_884_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg(v___x_870_, v_xs_871_, v_a_872_, v___x_882_, v___x_883_, v___y_874_, v___y_875_, v___y_876_, v___y_877_);
lean_dec(v_a_872_);
if (lean_obj_tag(v___x_884_) == 0)
{
lean_object* v_a_885_; lean_object* v___x_886_; 
v_a_885_ = lean_ctor_get(v___x_884_, 0);
lean_inc(v_a_885_);
lean_dec_ref_known(v___x_884_, 1);
v___x_886_ = lean_array_push(v_b_873_, v_a_885_);
v_a_872_ = v___x_882_;
v_b_873_ = v___x_886_;
goto _start;
}
else
{
lean_object* v_a_888_; lean_object* v___x_890_; uint8_t v_isShared_891_; uint8_t v_isSharedCheck_895_; 
lean_dec(v___x_882_);
lean_dec_ref(v_b_873_);
v_a_888_ = lean_ctor_get(v___x_884_, 0);
v_isSharedCheck_895_ = !lean_is_exclusive(v___x_884_);
if (v_isSharedCheck_895_ == 0)
{
v___x_890_ = v___x_884_;
v_isShared_891_ = v_isSharedCheck_895_;
goto v_resetjp_889_;
}
else
{
lean_inc(v_a_888_);
lean_dec(v___x_884_);
v___x_890_ = lean_box(0);
v_isShared_891_ = v_isSharedCheck_895_;
goto v_resetjp_889_;
}
v_resetjp_889_:
{
lean_object* v___x_893_; 
if (v_isShared_891_ == 0)
{
v___x_893_ = v___x_890_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_894_; 
v_reuseFailAlloc_894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_894_, 0, v_a_888_);
v___x_893_ = v_reuseFailAlloc_894_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
return v___x_893_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg___boxed(lean_object* v_upperBound_896_, lean_object* v___x_897_, lean_object* v_xs_898_, lean_object* v_a_899_, lean_object* v_b_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_){
_start:
{
lean_object* v_res_906_; 
v_res_906_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg(v_upperBound_896_, v___x_897_, v_xs_898_, v_a_899_, v_b_900_, v___y_901_, v___y_902_, v___y_903_, v___y_904_);
lean_dec(v___y_904_);
lean_dec_ref(v___y_903_);
lean_dec(v___y_902_);
lean_dec_ref(v___y_901_);
lean_dec_ref(v_xs_898_);
lean_dec(v___x_897_);
lean_dec(v_upperBound_896_);
return v_res_906_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getParamRevDeps___lam__0(lean_object* v_xs_909_, lean_object* v_x_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_){
_start:
{
lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v_revDeps_918_; lean_object* v___x_919_; 
v___x_916_ = lean_array_get_size(v_xs_909_);
v___x_917_ = lean_unsigned_to_nat(0u);
v_revDeps_918_ = ((lean_object*)(l_Lean_Elab_getParamRevDeps___lam__0___closed__0));
v___x_919_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg(v___x_916_, v___x_916_, v_xs_909_, v___x_917_, v_revDeps_918_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
return v___x_919_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getParamRevDeps___lam__0___boxed(lean_object* v_xs_920_, lean_object* v_x_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_){
_start:
{
lean_object* v_res_927_; 
v_res_927_ = l_Lean_Elab_getParamRevDeps___lam__0(v_xs_920_, v_x_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_);
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
lean_dec(v___y_923_);
lean_dec_ref(v___y_922_);
lean_dec_ref(v_x_921_);
lean_dec_ref(v_xs_920_);
return v_res_927_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getParamRevDeps(lean_object* v_value_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_){
_start:
{
lean_object* v___f_935_; uint8_t v___x_936_; lean_object* v___x_937_; 
v___f_935_ = ((lean_object*)(l_Lean_Elab_getParamRevDeps___closed__0));
v___x_936_ = 1;
v___x_937_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(v_value_929_, v___f_935_, v___x_936_, v_a_930_, v_a_931_, v_a_932_, v_a_933_);
return v___x_937_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getParamRevDeps___boxed(lean_object* v_value_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_){
_start:
{
lean_object* v_res_944_; 
v_res_944_ = l_Lean_Elab_getParamRevDeps(v_value_938_, v_a_939_, v_a_940_, v_a_941_, v_a_942_);
lean_dec(v_a_942_);
lean_dec_ref(v_a_941_);
lean_dec(v_a_940_);
lean_dec_ref(v_a_939_);
return v_res_944_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1(lean_object* v_upperBound_945_, lean_object* v_xs_946_, lean_object* v_next_947_, lean_object* v_inst_948_, lean_object* v_R_949_, lean_object* v_a_950_, lean_object* v_b_951_, lean_object* v_c_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_){
_start:
{
lean_object* v___x_958_; 
v___x_958_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___redArg(v_upperBound_945_, v_xs_946_, v_next_947_, v_a_950_, v_b_951_, v___y_953_, v___y_954_, v___y_955_, v___y_956_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1___boxed(lean_object* v_upperBound_959_, lean_object* v_xs_960_, lean_object* v_next_961_, lean_object* v_inst_962_, lean_object* v_R_963_, lean_object* v_a_964_, lean_object* v_b_965_, lean_object* v_c_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_){
_start:
{
lean_object* v_res_972_; 
v_res_972_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__1(v_upperBound_959_, v_xs_960_, v_next_961_, v_inst_962_, v_R_963_, v_a_964_, v_b_965_, v_c_966_, v___y_967_, v___y_968_, v___y_969_, v___y_970_);
lean_dec(v___y_970_);
lean_dec_ref(v___y_969_);
lean_dec(v___y_968_);
lean_dec_ref(v___y_967_);
lean_dec(v_next_961_);
lean_dec_ref(v_xs_960_);
lean_dec(v_upperBound_959_);
return v_res_972_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2(lean_object* v_upperBound_973_, lean_object* v___x_974_, lean_object* v_xs_975_, lean_object* v_inst_976_, lean_object* v_R_977_, lean_object* v_a_978_, lean_object* v_b_979_, lean_object* v_c_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_){
_start:
{
lean_object* v___x_986_; 
v___x_986_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___redArg(v_upperBound_973_, v___x_974_, v_xs_975_, v_a_978_, v_b_979_, v___y_981_, v___y_982_, v___y_983_, v___y_984_);
return v___x_986_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2___boxed(lean_object* v_upperBound_987_, lean_object* v___x_988_, lean_object* v_xs_989_, lean_object* v_inst_990_, lean_object* v_R_991_, lean_object* v_a_992_, lean_object* v_b_993_, lean_object* v_c_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_){
_start:
{
lean_object* v_res_1000_; 
v_res_1000_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getParamRevDeps_spec__2(v_upperBound_987_, v___x_988_, v_xs_989_, v_inst_990_, v_R_991_, v_a_992_, v_b_993_, v_c_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec(v___y_996_);
lean_dec_ref(v___y_995_);
lean_dec_ref(v_xs_989_);
lean_dec(v___x_988_);
lean_dec(v_upperBound_987_);
return v_res_1000_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6(lean_object* v_msg_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_){
_start:
{
lean_object* v___f_1008_; lean_object* v___x_26933__overap_1009_; lean_object* v___x_1010_; 
v___f_1008_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_26933__overap_1009_ = lean_panic_fn_borrowed(v___f_1008_, v_msg_1002_);
lean_inc(v___y_1006_);
lean_inc_ref(v___y_1005_);
lean_inc(v___y_1004_);
lean_inc_ref(v___y_1003_);
v___x_1010_ = lean_apply_5(v___x_26933__overap_1009_, v___y_1003_, v___y_1004_, v___y_1005_, v___y_1006_, lean_box(0));
return v___x_1010_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___boxed(lean_object* v_msg_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_){
_start:
{
lean_object* v_res_1017_; 
v_res_1017_ = l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6(v_msg_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_);
lean_dec(v___y_1015_);
lean_dec_ref(v___y_1014_);
lean_dec(v___y_1013_);
lean_dec_ref(v___y_1012_);
return v_res_1017_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__0(lean_object* v_e_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_){
_start:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1024_, 0, v_e_1018_);
v___x_1025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1025_, 0, v___x_1024_);
return v___x_1025_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__0___boxed(lean_object* v_e_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_){
_start:
{
lean_object* v_res_1032_; 
v_res_1032_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__0(v_e_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_);
lean_dec(v___y_1030_);
lean_dec_ref(v___y_1029_);
lean_dec(v___y_1028_);
lean_dec_ref(v___y_1027_);
return v_res_1032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0(lean_object* v_00_u03b1_1033_, lean_object* v_x_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_){
_start:
{
lean_object* v___x_1040_; lean_object* v___x_1041_; 
v___x_1040_ = lean_apply_1(v_x_1034_, lean_box(0));
v___x_1041_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1041_, 0, v___x_1040_);
return v___x_1041_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0___boxed(lean_object* v_00_u03b1_1042_, lean_object* v_x_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
lean_object* v_res_1049_; 
v_res_1049_ = l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0(v_00_u03b1_1042_, v_x_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_);
lean_dec(v___y_1047_);
lean_dec_ref(v___y_1046_);
lean_dec(v___y_1045_);
lean_dec_ref(v___y_1044_);
return v_res_1049_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg(lean_object* v_a_1050_, lean_object* v_x_1051_){
_start:
{
if (lean_obj_tag(v_x_1051_) == 0)
{
lean_object* v___x_1052_; 
v___x_1052_ = lean_box(0);
return v___x_1052_;
}
else
{
lean_object* v_key_1053_; lean_object* v_value_1054_; lean_object* v_tail_1055_; uint8_t v___x_1056_; 
v_key_1053_ = lean_ctor_get(v_x_1051_, 0);
v_value_1054_ = lean_ctor_get(v_x_1051_, 1);
v_tail_1055_ = lean_ctor_get(v_x_1051_, 2);
v___x_1056_ = l_Lean_ExprStructEq_beq(v_key_1053_, v_a_1050_);
if (v___x_1056_ == 0)
{
v_x_1051_ = v_tail_1055_;
goto _start;
}
else
{
lean_object* v___x_1058_; 
lean_inc(v_value_1054_);
v___x_1058_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1058_, 0, v_value_1054_);
return v___x_1058_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg___boxed(lean_object* v_a_1059_, lean_object* v_x_1060_){
_start:
{
lean_object* v_res_1061_; 
v_res_1061_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg(v_a_1059_, v_x_1060_);
lean_dec(v_x_1060_);
lean_dec_ref(v_a_1059_);
return v_res_1061_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg(lean_object* v_m_1062_, lean_object* v_a_1063_){
_start:
{
lean_object* v_buckets_1064_; lean_object* v___x_1065_; uint64_t v___x_1066_; uint64_t v___x_1067_; uint64_t v___x_1068_; uint64_t v_fold_1069_; uint64_t v___x_1070_; uint64_t v___x_1071_; uint64_t v___x_1072_; size_t v___x_1073_; size_t v___x_1074_; size_t v___x_1075_; size_t v___x_1076_; size_t v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; 
v_buckets_1064_ = lean_ctor_get(v_m_1062_, 1);
v___x_1065_ = lean_array_get_size(v_buckets_1064_);
v___x_1066_ = l_Lean_ExprStructEq_hash(v_a_1063_);
v___x_1067_ = 32ULL;
v___x_1068_ = lean_uint64_shift_right(v___x_1066_, v___x_1067_);
v_fold_1069_ = lean_uint64_xor(v___x_1066_, v___x_1068_);
v___x_1070_ = 16ULL;
v___x_1071_ = lean_uint64_shift_right(v_fold_1069_, v___x_1070_);
v___x_1072_ = lean_uint64_xor(v_fold_1069_, v___x_1071_);
v___x_1073_ = lean_uint64_to_usize(v___x_1072_);
v___x_1074_ = lean_usize_of_nat(v___x_1065_);
v___x_1075_ = ((size_t)1ULL);
v___x_1076_ = lean_usize_sub(v___x_1074_, v___x_1075_);
v___x_1077_ = lean_usize_land(v___x_1073_, v___x_1076_);
v___x_1078_ = lean_array_uget_borrowed(v_buckets_1064_, v___x_1077_);
v___x_1079_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg(v_a_1063_, v___x_1078_);
return v___x_1079_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg___boxed(lean_object* v_m_1080_, lean_object* v_a_1081_){
_start:
{
lean_object* v_res_1082_; 
v_res_1082_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg(v_m_1080_, v_a_1081_);
lean_dec_ref(v_a_1081_);
lean_dec_ref(v_m_1080_);
return v_res_1082_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__3(void){
_start:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; 
v___x_1088_ = l_Lean_maxRecDepthErrorMessage;
v___x_1089_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1088_);
return v___x_1089_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__4(void){
_start:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; 
v___x_1090_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__3);
v___x_1091_ = l_Lean_MessageData_ofFormat(v___x_1090_);
return v___x_1091_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__5(void){
_start:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1092_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__4);
v___x_1093_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__2));
v___x_1094_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1093_);
lean_ctor_set(v___x_1094_, 1, v___x_1092_);
return v___x_1094_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg(lean_object* v_ref_1095_){
_start:
{
lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1097_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___closed__5);
v___x_1098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1098_, 0, v_ref_1095_);
lean_ctor_set(v___x_1098_, 1, v___x_1097_);
v___x_1099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1098_);
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg___boxed(lean_object* v_ref_1100_, lean_object* v___y_1101_){
_start:
{
lean_object* v_res_1102_; 
v_res_1102_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg(v_ref_1100_);
return v_res_1102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg(lean_object* v_x_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_){
_start:
{
lean_object* v___y_1111_; lean_object* v_toCold_1120_; lean_object* v_currRecDepth_1121_; lean_object* v_ref_1122_; uint16_t v_optionFlags_1123_; uint8_t v_suppressElabErrors_1124_; uint8_t v_checkDeprecated_1125_; uint8_t v_isRecordingDeps_1126_; lean_object* v_maxRecDepth_1132_; lean_object* v___x_1133_; uint8_t v___x_1134_; 
v_toCold_1120_ = lean_ctor_get(v___y_1107_, 0);
v_currRecDepth_1121_ = lean_ctor_get(v___y_1107_, 1);
v_ref_1122_ = lean_ctor_get(v___y_1107_, 2);
v_optionFlags_1123_ = lean_ctor_get_uint16(v___y_1107_, sizeof(void*)*3);
v_suppressElabErrors_1124_ = lean_ctor_get_uint8(v___y_1107_, sizeof(void*)*3 + 2);
v_checkDeprecated_1125_ = lean_ctor_get_uint8(v___y_1107_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1126_ = lean_ctor_get_uint8(v___y_1107_, sizeof(void*)*3 + 4);
v_maxRecDepth_1132_ = lean_ctor_get(v_toCold_1120_, 3);
v___x_1133_ = lean_unsigned_to_nat(0u);
v___x_1134_ = lean_nat_dec_eq(v_maxRecDepth_1132_, v___x_1133_);
if (v___x_1134_ == 0)
{
uint8_t v___x_1135_; 
v___x_1135_ = lean_nat_dec_eq(v_currRecDepth_1121_, v_maxRecDepth_1132_);
if (v___x_1135_ == 0)
{
goto v___jp_1127_;
}
else
{
lean_object* v___x_1136_; 
lean_dec_ref(v_x_1103_);
lean_inc(v_ref_1122_);
v___x_1136_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg(v_ref_1122_);
v___y_1111_ = v___x_1136_;
goto v___jp_1110_;
}
}
else
{
goto v___jp_1127_;
}
v___jp_1110_:
{
if (lean_obj_tag(v___y_1111_) == 0)
{
return v___y_1111_;
}
else
{
lean_object* v_a_1112_; lean_object* v___x_1114_; uint8_t v_isShared_1115_; uint8_t v_isSharedCheck_1119_; 
v_a_1112_ = lean_ctor_get(v___y_1111_, 0);
v_isSharedCheck_1119_ = !lean_is_exclusive(v___y_1111_);
if (v_isSharedCheck_1119_ == 0)
{
v___x_1114_ = v___y_1111_;
v_isShared_1115_ = v_isSharedCheck_1119_;
goto v_resetjp_1113_;
}
else
{
lean_inc(v_a_1112_);
lean_dec(v___y_1111_);
v___x_1114_ = lean_box(0);
v_isShared_1115_ = v_isSharedCheck_1119_;
goto v_resetjp_1113_;
}
v_resetjp_1113_:
{
lean_object* v___x_1117_; 
if (v_isShared_1115_ == 0)
{
v___x_1117_ = v___x_1114_;
goto v_reusejp_1116_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v_a_1112_);
v___x_1117_ = v_reuseFailAlloc_1118_;
goto v_reusejp_1116_;
}
v_reusejp_1116_:
{
return v___x_1117_;
}
}
}
}
v___jp_1127_:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1128_ = lean_unsigned_to_nat(1u);
v___x_1129_ = lean_nat_add(v_currRecDepth_1121_, v___x_1128_);
lean_inc(v_ref_1122_);
lean_inc_ref(v_toCold_1120_);
v___x_1130_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1130_, 0, v_toCold_1120_);
lean_ctor_set(v___x_1130_, 1, v___x_1129_);
lean_ctor_set(v___x_1130_, 2, v_ref_1122_);
lean_ctor_set_uint16(v___x_1130_, sizeof(void*)*3, v_optionFlags_1123_);
lean_ctor_set_uint8(v___x_1130_, sizeof(void*)*3 + 2, v_suppressElabErrors_1124_);
lean_ctor_set_uint8(v___x_1130_, sizeof(void*)*3 + 3, v_checkDeprecated_1125_);
lean_ctor_set_uint8(v___x_1130_, sizeof(void*)*3 + 4, v_isRecordingDeps_1126_);
lean_inc(v___y_1108_);
lean_inc(v___y_1106_);
lean_inc_ref(v___y_1105_);
lean_inc(v___y_1104_);
v___x_1131_ = lean_apply_6(v_x_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___x_1130_, v___y_1108_, lean_box(0));
v___y_1111_ = v___x_1131_;
goto v___jp_1110_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg___boxed(lean_object* v_x_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_){
_start:
{
lean_object* v_res_1144_; 
v_res_1144_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg(v_x_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_, v___y_1142_);
lean_dec(v___y_1142_);
lean_dec_ref(v___y_1141_);
lean_dec(v___y_1140_);
lean_dec_ref(v___y_1139_);
lean_dec(v___y_1138_);
return v_res_1144_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0(lean_object* v_00_u03b1_1145_, lean_object* v_x_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_){
_start:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; 
v___x_1152_ = lean_apply_1(v_x_1146_, lean_box(0));
v___x_1153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1153_, 0, v___x_1152_);
return v___x_1153_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0___boxed(lean_object* v_00_u03b1_1154_, lean_object* v_x_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_){
_start:
{
lean_object* v_res_1161_; 
v_res_1161_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0(v_00_u03b1_1154_, v_x_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_);
lean_dec(v___y_1159_);
lean_dec_ref(v___y_1158_);
lean_dec(v___y_1157_);
lean_dec_ref(v___y_1156_);
return v_res_1161_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25_spec__26___redArg(lean_object* v_x_1162_, lean_object* v_x_1163_){
_start:
{
if (lean_obj_tag(v_x_1163_) == 0)
{
return v_x_1162_;
}
else
{
lean_object* v_key_1164_; lean_object* v_value_1165_; lean_object* v_tail_1166_; lean_object* v___x_1168_; uint8_t v_isShared_1169_; uint8_t v_isSharedCheck_1189_; 
v_key_1164_ = lean_ctor_get(v_x_1163_, 0);
v_value_1165_ = lean_ctor_get(v_x_1163_, 1);
v_tail_1166_ = lean_ctor_get(v_x_1163_, 2);
v_isSharedCheck_1189_ = !lean_is_exclusive(v_x_1163_);
if (v_isSharedCheck_1189_ == 0)
{
v___x_1168_ = v_x_1163_;
v_isShared_1169_ = v_isSharedCheck_1189_;
goto v_resetjp_1167_;
}
else
{
lean_inc(v_tail_1166_);
lean_inc(v_value_1165_);
lean_inc(v_key_1164_);
lean_dec(v_x_1163_);
v___x_1168_ = lean_box(0);
v_isShared_1169_ = v_isSharedCheck_1189_;
goto v_resetjp_1167_;
}
v_resetjp_1167_:
{
lean_object* v___x_1170_; uint64_t v___x_1171_; uint64_t v___x_1172_; uint64_t v___x_1173_; uint64_t v_fold_1174_; uint64_t v___x_1175_; uint64_t v___x_1176_; uint64_t v___x_1177_; size_t v___x_1178_; size_t v___x_1179_; size_t v___x_1180_; size_t v___x_1181_; size_t v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1185_; 
v___x_1170_ = lean_array_get_size(v_x_1162_);
v___x_1171_ = l_Lean_ExprStructEq_hash(v_key_1164_);
v___x_1172_ = 32ULL;
v___x_1173_ = lean_uint64_shift_right(v___x_1171_, v___x_1172_);
v_fold_1174_ = lean_uint64_xor(v___x_1171_, v___x_1173_);
v___x_1175_ = 16ULL;
v___x_1176_ = lean_uint64_shift_right(v_fold_1174_, v___x_1175_);
v___x_1177_ = lean_uint64_xor(v_fold_1174_, v___x_1176_);
v___x_1178_ = lean_uint64_to_usize(v___x_1177_);
v___x_1179_ = lean_usize_of_nat(v___x_1170_);
v___x_1180_ = ((size_t)1ULL);
v___x_1181_ = lean_usize_sub(v___x_1179_, v___x_1180_);
v___x_1182_ = lean_usize_land(v___x_1178_, v___x_1181_);
v___x_1183_ = lean_array_uget_borrowed(v_x_1162_, v___x_1182_);
lean_inc(v___x_1183_);
if (v_isShared_1169_ == 0)
{
lean_ctor_set(v___x_1168_, 2, v___x_1183_);
v___x_1185_ = v___x_1168_;
goto v_reusejp_1184_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v_key_1164_);
lean_ctor_set(v_reuseFailAlloc_1188_, 1, v_value_1165_);
lean_ctor_set(v_reuseFailAlloc_1188_, 2, v___x_1183_);
v___x_1185_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1184_;
}
v_reusejp_1184_:
{
lean_object* v___x_1186_; 
v___x_1186_ = lean_array_uset(v_x_1162_, v___x_1182_, v___x_1185_);
v_x_1162_ = v___x_1186_;
v_x_1163_ = v_tail_1166_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25___redArg(lean_object* v_i_1190_, lean_object* v_source_1191_, lean_object* v_target_1192_){
_start:
{
lean_object* v___x_1193_; uint8_t v___x_1194_; 
v___x_1193_ = lean_array_get_size(v_source_1191_);
v___x_1194_ = lean_nat_dec_lt(v_i_1190_, v___x_1193_);
if (v___x_1194_ == 0)
{
lean_dec_ref(v_source_1191_);
lean_dec(v_i_1190_);
return v_target_1192_;
}
else
{
lean_object* v_es_1195_; lean_object* v___x_1196_; lean_object* v_source_1197_; lean_object* v_target_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; 
v_es_1195_ = lean_array_fget(v_source_1191_, v_i_1190_);
v___x_1196_ = lean_box(0);
v_source_1197_ = lean_array_fset(v_source_1191_, v_i_1190_, v___x_1196_);
v_target_1198_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25_spec__26___redArg(v_target_1192_, v_es_1195_);
v___x_1199_ = lean_unsigned_to_nat(1u);
v___x_1200_ = lean_nat_add(v_i_1190_, v___x_1199_);
lean_dec(v_i_1190_);
v_i_1190_ = v___x_1200_;
v_source_1191_ = v_source_1197_;
v_target_1192_ = v_target_1198_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24___redArg(lean_object* v_data_1202_){
_start:
{
lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v_nbuckets_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1203_ = lean_array_get_size(v_data_1202_);
v___x_1204_ = lean_unsigned_to_nat(2u);
v_nbuckets_1205_ = lean_nat_mul(v___x_1203_, v___x_1204_);
v___x_1206_ = lean_unsigned_to_nat(0u);
v___x_1207_ = lean_box(0);
v___x_1208_ = lean_mk_array(v_nbuckets_1205_, v___x_1207_);
v___x_1209_ = lean_array_propagate_mark(v_data_1202_, v___x_1208_);
v___x_1210_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25___redArg(v___x_1206_, v_data_1202_, v___x_1209_);
return v___x_1210_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg(lean_object* v_a_1211_, lean_object* v_x_1212_){
_start:
{
if (lean_obj_tag(v_x_1212_) == 0)
{
uint8_t v___x_1213_; 
v___x_1213_ = 0;
return v___x_1213_;
}
else
{
lean_object* v_key_1214_; lean_object* v_tail_1215_; uint8_t v___x_1216_; 
v_key_1214_ = lean_ctor_get(v_x_1212_, 0);
v_tail_1215_ = lean_ctor_get(v_x_1212_, 2);
v___x_1216_ = l_Lean_ExprStructEq_beq(v_key_1214_, v_a_1211_);
if (v___x_1216_ == 0)
{
v_x_1212_ = v_tail_1215_;
goto _start;
}
else
{
return v___x_1216_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg___boxed(lean_object* v_a_1218_, lean_object* v_x_1219_){
_start:
{
uint8_t v_res_1220_; lean_object* v_r_1221_; 
v_res_1220_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg(v_a_1218_, v_x_1219_);
lean_dec(v_x_1219_);
lean_dec_ref(v_a_1218_);
v_r_1221_ = lean_box(v_res_1220_);
return v_r_1221_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25___redArg(lean_object* v_a_1222_, lean_object* v_b_1223_, lean_object* v_x_1224_){
_start:
{
if (lean_obj_tag(v_x_1224_) == 0)
{
lean_dec(v_b_1223_);
lean_dec_ref(v_a_1222_);
return v_x_1224_;
}
else
{
lean_object* v_key_1225_; lean_object* v_value_1226_; lean_object* v_tail_1227_; lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1239_; 
v_key_1225_ = lean_ctor_get(v_x_1224_, 0);
v_value_1226_ = lean_ctor_get(v_x_1224_, 1);
v_tail_1227_ = lean_ctor_get(v_x_1224_, 2);
v_isSharedCheck_1239_ = !lean_is_exclusive(v_x_1224_);
if (v_isSharedCheck_1239_ == 0)
{
v___x_1229_ = v_x_1224_;
v_isShared_1230_ = v_isSharedCheck_1239_;
goto v_resetjp_1228_;
}
else
{
lean_inc(v_tail_1227_);
lean_inc(v_value_1226_);
lean_inc(v_key_1225_);
lean_dec(v_x_1224_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1239_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
uint8_t v___x_1231_; 
v___x_1231_ = l_Lean_ExprStructEq_beq(v_key_1225_, v_a_1222_);
if (v___x_1231_ == 0)
{
lean_object* v___x_1232_; lean_object* v___x_1234_; 
v___x_1232_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25___redArg(v_a_1222_, v_b_1223_, v_tail_1227_);
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 2, v___x_1232_);
v___x_1234_ = v___x_1229_;
goto v_reusejp_1233_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v_key_1225_);
lean_ctor_set(v_reuseFailAlloc_1235_, 1, v_value_1226_);
lean_ctor_set(v_reuseFailAlloc_1235_, 2, v___x_1232_);
v___x_1234_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1233_;
}
v_reusejp_1233_:
{
return v___x_1234_;
}
}
else
{
lean_object* v___x_1237_; 
lean_dec(v_value_1226_);
lean_dec(v_key_1225_);
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 1, v_b_1223_);
lean_ctor_set(v___x_1229_, 0, v_a_1222_);
v___x_1237_ = v___x_1229_;
goto v_reusejp_1236_;
}
else
{
lean_object* v_reuseFailAlloc_1238_; 
v_reuseFailAlloc_1238_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1238_, 0, v_a_1222_);
lean_ctor_set(v_reuseFailAlloc_1238_, 1, v_b_1223_);
lean_ctor_set(v_reuseFailAlloc_1238_, 2, v_tail_1227_);
v___x_1237_ = v_reuseFailAlloc_1238_;
goto v_reusejp_1236_;
}
v_reusejp_1236_:
{
return v___x_1237_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17___redArg(lean_object* v_m_1240_, lean_object* v_a_1241_, lean_object* v_b_1242_){
_start:
{
lean_object* v_size_1243_; lean_object* v_buckets_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1287_; 
v_size_1243_ = lean_ctor_get(v_m_1240_, 0);
v_buckets_1244_ = lean_ctor_get(v_m_1240_, 1);
v_isSharedCheck_1287_ = !lean_is_exclusive(v_m_1240_);
if (v_isSharedCheck_1287_ == 0)
{
v___x_1246_ = v_m_1240_;
v_isShared_1247_ = v_isSharedCheck_1287_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_buckets_1244_);
lean_inc(v_size_1243_);
lean_dec(v_m_1240_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1287_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___x_1248_; uint64_t v___x_1249_; uint64_t v___x_1250_; uint64_t v___x_1251_; uint64_t v_fold_1252_; uint64_t v___x_1253_; uint64_t v___x_1254_; uint64_t v___x_1255_; size_t v___x_1256_; size_t v___x_1257_; size_t v___x_1258_; size_t v___x_1259_; size_t v___x_1260_; lean_object* v_bkt_1261_; uint8_t v___x_1262_; 
v___x_1248_ = lean_array_get_size(v_buckets_1244_);
v___x_1249_ = l_Lean_ExprStructEq_hash(v_a_1241_);
v___x_1250_ = 32ULL;
v___x_1251_ = lean_uint64_shift_right(v___x_1249_, v___x_1250_);
v_fold_1252_ = lean_uint64_xor(v___x_1249_, v___x_1251_);
v___x_1253_ = 16ULL;
v___x_1254_ = lean_uint64_shift_right(v_fold_1252_, v___x_1253_);
v___x_1255_ = lean_uint64_xor(v_fold_1252_, v___x_1254_);
v___x_1256_ = lean_uint64_to_usize(v___x_1255_);
v___x_1257_ = lean_usize_of_nat(v___x_1248_);
v___x_1258_ = ((size_t)1ULL);
v___x_1259_ = lean_usize_sub(v___x_1257_, v___x_1258_);
v___x_1260_ = lean_usize_land(v___x_1256_, v___x_1259_);
v_bkt_1261_ = lean_array_uget_borrowed(v_buckets_1244_, v___x_1260_);
v___x_1262_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg(v_a_1241_, v_bkt_1261_);
if (v___x_1262_ == 0)
{
lean_object* v___x_1263_; lean_object* v_size_x27_1264_; lean_object* v___x_1265_; lean_object* v_buckets_x27_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; uint8_t v___x_1272_; 
v___x_1263_ = lean_unsigned_to_nat(1u);
v_size_x27_1264_ = lean_nat_add(v_size_1243_, v___x_1263_);
lean_dec(v_size_1243_);
lean_inc(v_bkt_1261_);
v___x_1265_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1265_, 0, v_a_1241_);
lean_ctor_set(v___x_1265_, 1, v_b_1242_);
lean_ctor_set(v___x_1265_, 2, v_bkt_1261_);
v_buckets_x27_1266_ = lean_array_uset(v_buckets_1244_, v___x_1260_, v___x_1265_);
v___x_1267_ = lean_unsigned_to_nat(4u);
v___x_1268_ = lean_nat_mul(v_size_x27_1264_, v___x_1267_);
v___x_1269_ = lean_unsigned_to_nat(3u);
v___x_1270_ = lean_nat_div(v___x_1268_, v___x_1269_);
lean_dec(v___x_1268_);
v___x_1271_ = lean_array_get_size(v_buckets_x27_1266_);
v___x_1272_ = lean_nat_dec_le(v___x_1270_, v___x_1271_);
lean_dec(v___x_1270_);
if (v___x_1272_ == 0)
{
lean_object* v_val_1273_; lean_object* v___x_1275_; 
v_val_1273_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24___redArg(v_buckets_x27_1266_);
if (v_isShared_1247_ == 0)
{
lean_ctor_set(v___x_1246_, 1, v_val_1273_);
lean_ctor_set(v___x_1246_, 0, v_size_x27_1264_);
v___x_1275_ = v___x_1246_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v_size_x27_1264_);
lean_ctor_set(v_reuseFailAlloc_1276_, 1, v_val_1273_);
v___x_1275_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
return v___x_1275_;
}
}
else
{
lean_object* v___x_1278_; 
if (v_isShared_1247_ == 0)
{
lean_ctor_set(v___x_1246_, 1, v_buckets_x27_1266_);
lean_ctor_set(v___x_1246_, 0, v_size_x27_1264_);
v___x_1278_ = v___x_1246_;
goto v_reusejp_1277_;
}
else
{
lean_object* v_reuseFailAlloc_1279_; 
v_reuseFailAlloc_1279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1279_, 0, v_size_x27_1264_);
lean_ctor_set(v_reuseFailAlloc_1279_, 1, v_buckets_x27_1266_);
v___x_1278_ = v_reuseFailAlloc_1279_;
goto v_reusejp_1277_;
}
v_reusejp_1277_:
{
return v___x_1278_;
}
}
}
else
{
lean_object* v___x_1280_; lean_object* v_buckets_x27_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1285_; 
lean_inc(v_bkt_1261_);
v___x_1280_ = lean_box(0);
v_buckets_x27_1281_ = lean_array_uset(v_buckets_1244_, v___x_1260_, v___x_1280_);
v___x_1282_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25___redArg(v_a_1241_, v_b_1242_, v_bkt_1261_);
v___x_1283_ = lean_array_uset(v_buckets_x27_1281_, v___x_1260_, v___x_1282_);
if (v_isShared_1247_ == 0)
{
lean_ctor_set(v___x_1246_, 1, v___x_1283_);
v___x_1285_ = v___x_1246_;
goto v_reusejp_1284_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v_size_1243_);
lean_ctor_set(v_reuseFailAlloc_1286_, 1, v___x_1283_);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__2(lean_object* v_a_1288_, lean_object* v_e_1289_, lean_object* v_a_1290_){
_start:
{
lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; 
v___x_1292_ = lean_st_ref_take(v_a_1288_);
v___x_1293_ = lean_box(0);
v___x_1294_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17___redArg(v___x_1292_, v_e_1289_, v_a_1290_);
v___x_1295_ = lean_st_ref_put(v_a_1288_, v___x_1294_);
return v___x_1293_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__2___boxed(lean_object* v_a_1296_, lean_object* v_e_1297_, lean_object* v_a_1298_, lean_object* v___y_1299_){
_start:
{
lean_object* v_res_1300_; 
v_res_1300_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__2(v_a_1296_, v_e_1297_, v_a_1298_);
lean_dec(v_a_1296_);
return v_res_1300_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__2(lean_object* v___x_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_){
_start:
{
lean_object* v___x_1307_; 
v___x_1307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1307_, 0, v___x_1301_);
return v___x_1307_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__2___boxed(lean_object* v___x_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_){
_start:
{
lean_object* v_res_1314_; 
v_res_1314_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__2(v___x_1308_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_);
lean_dec(v___y_1312_);
lean_dec_ref(v___y_1311_);
lean_dec(v___y_1310_);
lean_dec_ref(v___y_1309_);
return v_res_1314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0(lean_object* v_k_1315_, lean_object* v___y_1316_, lean_object* v_b_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_){
_start:
{
lean_object* v___x_1323_; 
lean_inc(v___y_1321_);
lean_inc_ref(v___y_1320_);
lean_inc(v___y_1319_);
lean_inc_ref(v___y_1318_);
lean_inc(v___y_1316_);
v___x_1323_ = lean_apply_7(v_k_1315_, v_b_1317_, v___y_1316_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, lean_box(0));
return v___x_1323_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0___boxed(lean_object* v_k_1324_, lean_object* v___y_1325_, lean_object* v_b_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_){
_start:
{
lean_object* v_res_1332_; 
v_res_1332_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0(v_k_1324_, v___y_1325_, v_b_1326_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_);
lean_dec(v___y_1330_);
lean_dec_ref(v___y_1329_);
lean_dec(v___y_1328_);
lean_dec_ref(v___y_1327_);
lean_dec(v___y_1325_);
return v_res_1332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(lean_object* v_name_1333_, uint8_t v_bi_1334_, lean_object* v_type_1335_, lean_object* v_k_1336_, uint8_t v_kind_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_){
_start:
{
lean_object* v___f_1344_; lean_object* v___x_1345_; 
lean_inc(v___y_1338_);
v___f_1344_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1344_, 0, v_k_1336_);
lean_closure_set(v___f_1344_, 1, v___y_1338_);
v___x_1345_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1333_, v_bi_1334_, v_type_1335_, v___f_1344_, v_kind_1337_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_);
if (lean_obj_tag(v___x_1345_) == 0)
{
return v___x_1345_;
}
else
{
lean_object* v_a_1346_; lean_object* v___x_1348_; uint8_t v_isShared_1349_; uint8_t v_isSharedCheck_1353_; 
v_a_1346_ = lean_ctor_get(v___x_1345_, 0);
v_isSharedCheck_1353_ = !lean_is_exclusive(v___x_1345_);
if (v_isSharedCheck_1353_ == 0)
{
v___x_1348_ = v___x_1345_;
v_isShared_1349_ = v_isSharedCheck_1353_;
goto v_resetjp_1347_;
}
else
{
lean_inc(v_a_1346_);
lean_dec(v___x_1345_);
v___x_1348_ = lean_box(0);
v_isShared_1349_ = v_isSharedCheck_1353_;
goto v_resetjp_1347_;
}
v_resetjp_1347_:
{
lean_object* v___x_1351_; 
if (v_isShared_1349_ == 0)
{
v___x_1351_ = v___x_1348_;
goto v_reusejp_1350_;
}
else
{
lean_object* v_reuseFailAlloc_1352_; 
v_reuseFailAlloc_1352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1352_, 0, v_a_1346_);
v___x_1351_ = v_reuseFailAlloc_1352_;
goto v_reusejp_1350_;
}
v_reusejp_1350_:
{
return v___x_1351_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___boxed(lean_object* v_name_1354_, lean_object* v_bi_1355_, lean_object* v_type_1356_, lean_object* v_k_1357_, lean_object* v_kind_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_){
_start:
{
uint8_t v_bi_boxed_1365_; uint8_t v_kind_boxed_1366_; lean_object* v_res_1367_; 
v_bi_boxed_1365_ = lean_unbox(v_bi_1355_);
v_kind_boxed_1366_ = lean_unbox(v_kind_1358_);
v_res_1367_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(v_name_1354_, v_bi_boxed_1365_, v_type_1356_, v_k_1357_, v_kind_boxed_1366_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_);
lean_dec(v___y_1363_);
lean_dec_ref(v___y_1362_);
lean_dec(v___y_1361_);
lean_dec_ref(v___y_1360_);
lean_dec(v___y_1359_);
return v_res_1367_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg(lean_object* v_name_1368_, lean_object* v_type_1369_, lean_object* v_val_1370_, lean_object* v_k_1371_, uint8_t v_nondep_1372_, uint8_t v_kind_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_){
_start:
{
lean_object* v___f_1380_; lean_object* v___x_1381_; 
lean_inc(v___y_1374_);
v___f_1380_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1380_, 0, v_k_1371_);
lean_closure_set(v___f_1380_, 1, v___y_1374_);
v___x_1381_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_1368_, v_type_1369_, v_val_1370_, v___f_1380_, v_nondep_1372_, v_kind_1373_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_);
if (lean_obj_tag(v___x_1381_) == 0)
{
return v___x_1381_;
}
else
{
lean_object* v_a_1382_; lean_object* v___x_1384_; uint8_t v_isShared_1385_; uint8_t v_isSharedCheck_1389_; 
v_a_1382_ = lean_ctor_get(v___x_1381_, 0);
v_isSharedCheck_1389_ = !lean_is_exclusive(v___x_1381_);
if (v_isSharedCheck_1389_ == 0)
{
v___x_1384_ = v___x_1381_;
v_isShared_1385_ = v_isSharedCheck_1389_;
goto v_resetjp_1383_;
}
else
{
lean_inc(v_a_1382_);
lean_dec(v___x_1381_);
v___x_1384_ = lean_box(0);
v_isShared_1385_ = v_isSharedCheck_1389_;
goto v_resetjp_1383_;
}
v_resetjp_1383_:
{
lean_object* v___x_1387_; 
if (v_isShared_1385_ == 0)
{
v___x_1387_ = v___x_1384_;
goto v_reusejp_1386_;
}
else
{
lean_object* v_reuseFailAlloc_1388_; 
v_reuseFailAlloc_1388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1388_, 0, v_a_1382_);
v___x_1387_ = v_reuseFailAlloc_1388_;
goto v_reusejp_1386_;
}
v_reusejp_1386_:
{
return v___x_1387_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg___boxed(lean_object* v_name_1390_, lean_object* v_type_1391_, lean_object* v_val_1392_, lean_object* v_k_1393_, lean_object* v_nondep_1394_, lean_object* v_kind_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_){
_start:
{
uint8_t v_nondep_boxed_1402_; uint8_t v_kind_boxed_1403_; lean_object* v_res_1404_; 
v_nondep_boxed_1402_ = lean_unbox(v_nondep_1394_);
v_kind_boxed_1403_ = lean_unbox(v_kind_1395_);
v_res_1404_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg(v_name_1390_, v_type_1391_, v_val_1392_, v_k_1393_, v_nondep_boxed_1402_, v_kind_boxed_1403_, v___y_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_);
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
lean_dec(v___y_1398_);
lean_dec_ref(v___y_1397_);
lean_dec(v___y_1396_);
return v_res_1404_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___lam__0___boxed(lean_object* v_fvars_1405_, lean_object* v_pre_1406_, lean_object* v_post_1407_, lean_object* v_usedLetOnly_1408_, lean_object* v_skipConstInApp_1409_, lean_object* v_skipInstances_1410_, lean_object* v_body_1411_, lean_object* v_x_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_){
_start:
{
uint8_t v_usedLetOnly_boxed_1419_; uint8_t v_skipConstInApp_boxed_1420_; uint8_t v_skipInstances_boxed_1421_; lean_object* v_res_1422_; 
v_usedLetOnly_boxed_1419_ = lean_unbox(v_usedLetOnly_1408_);
v_skipConstInApp_boxed_1420_ = lean_unbox(v_skipConstInApp_1409_);
v_skipInstances_boxed_1421_ = lean_unbox(v_skipInstances_1410_);
v_res_1422_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___lam__0(v_fvars_1405_, v_pre_1406_, v_post_1407_, v_usedLetOnly_boxed_1419_, v_skipConstInApp_boxed_1420_, v_skipInstances_boxed_1421_, v_body_1411_, v_x_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_);
lean_dec(v___y_1417_);
lean_dec_ref(v___y_1416_);
lean_dec(v___y_1415_);
lean_dec_ref(v___y_1414_);
lean_dec(v___y_1413_);
return v_res_1422_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__10(lean_object* v_pre_1424_, lean_object* v_post_1425_, uint8_t v_usedLetOnly_1426_, uint8_t v_skipConstInApp_1427_, uint8_t v_skipInstances_1428_, size_t v_sz_1429_, size_t v_i_1430_, lean_object* v_bs_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_){
_start:
{
uint8_t v___x_1438_; 
v___x_1438_ = lean_usize_dec_lt(v_i_1430_, v_sz_1429_);
if (v___x_1438_ == 0)
{
lean_object* v___x_1439_; 
lean_dec_ref(v_post_1425_);
lean_dec_ref(v_pre_1424_);
v___x_1439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1439_, 0, v_bs_1431_);
return v___x_1439_;
}
else
{
lean_object* v_v_1440_; lean_object* v___x_1441_; lean_object* v_bs_x27_1442_; lean_object* v___x_1443_; 
v_v_1440_ = lean_array_uget(v_bs_1431_, v_i_1430_);
v___x_1441_ = lean_unsigned_to_nat(0u);
v_bs_x27_1442_ = lean_array_uset(v_bs_1431_, v_i_1430_, v___x_1441_);
lean_inc_ref(v_post_1425_);
lean_inc_ref(v_pre_1424_);
v___x_1443_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1424_, v_post_1425_, v_usedLetOnly_1426_, v_skipConstInApp_1427_, v_skipInstances_1428_, v_v_1440_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_);
if (lean_obj_tag(v___x_1443_) == 0)
{
lean_object* v_a_1444_; size_t v___x_1445_; size_t v___x_1446_; lean_object* v___x_1447_; 
v_a_1444_ = lean_ctor_get(v___x_1443_, 0);
lean_inc(v_a_1444_);
lean_dec_ref_known(v___x_1443_, 1);
v___x_1445_ = ((size_t)1ULL);
v___x_1446_ = lean_usize_add(v_i_1430_, v___x_1445_);
v___x_1447_ = lean_array_uset(v_bs_x27_1442_, v_i_1430_, v_a_1444_);
v_i_1430_ = v___x_1446_;
v_bs_1431_ = v___x_1447_;
goto _start;
}
else
{
lean_object* v_a_1449_; lean_object* v___x_1451_; uint8_t v_isShared_1452_; uint8_t v_isSharedCheck_1456_; 
lean_dec_ref(v_bs_x27_1442_);
lean_dec_ref(v_post_1425_);
lean_dec_ref(v_pre_1424_);
v_a_1449_ = lean_ctor_get(v___x_1443_, 0);
v_isSharedCheck_1456_ = !lean_is_exclusive(v___x_1443_);
if (v_isSharedCheck_1456_ == 0)
{
v___x_1451_ = v___x_1443_;
v_isShared_1452_ = v_isSharedCheck_1456_;
goto v_resetjp_1450_;
}
else
{
lean_inc(v_a_1449_);
lean_dec(v___x_1443_);
v___x_1451_ = lean_box(0);
v_isShared_1452_ = v_isSharedCheck_1456_;
goto v_resetjp_1450_;
}
v_resetjp_1450_:
{
lean_object* v___x_1454_; 
if (v_isShared_1452_ == 0)
{
v___x_1454_ = v___x_1451_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1455_; 
v_reuseFailAlloc_1455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1455_, 0, v_a_1449_);
v___x_1454_ = v_reuseFailAlloc_1455_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
return v___x_1454_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(lean_object* v_pre_1457_, lean_object* v_post_1458_, uint8_t v_usedLetOnly_1459_, uint8_t v_skipConstInApp_1460_, uint8_t v_skipInstances_1461_, lean_object* v_e_1462_, lean_object* v_a_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_){
_start:
{
lean_object* v___x_1469_; 
lean_inc_ref(v_post_1458_);
lean_inc(v___y_1467_);
lean_inc_ref(v___y_1466_);
lean_inc(v___y_1465_);
lean_inc_ref(v___y_1464_);
lean_inc_ref(v_e_1462_);
v___x_1469_ = lean_apply_6(v_post_1458_, v_e_1462_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_, lean_box(0));
if (lean_obj_tag(v___x_1469_) == 0)
{
lean_object* v_a_1470_; lean_object* v___x_1472_; uint8_t v_isShared_1473_; uint8_t v_isSharedCheck_1488_; 
v_a_1470_ = lean_ctor_get(v___x_1469_, 0);
v_isSharedCheck_1488_ = !lean_is_exclusive(v___x_1469_);
if (v_isSharedCheck_1488_ == 0)
{
v___x_1472_ = v___x_1469_;
v_isShared_1473_ = v_isSharedCheck_1488_;
goto v_resetjp_1471_;
}
else
{
lean_inc(v_a_1470_);
lean_dec(v___x_1469_);
v___x_1472_ = lean_box(0);
v_isShared_1473_ = v_isSharedCheck_1488_;
goto v_resetjp_1471_;
}
v_resetjp_1471_:
{
switch(lean_obj_tag(v_a_1470_))
{
case 0:
{
lean_object* v_e_1474_; lean_object* v___x_1476_; 
lean_dec_ref(v_e_1462_);
lean_dec_ref(v_post_1458_);
lean_dec_ref(v_pre_1457_);
v_e_1474_ = lean_ctor_get(v_a_1470_, 0);
lean_inc_ref(v_e_1474_);
lean_dec_ref_known(v_a_1470_, 1);
if (v_isShared_1473_ == 0)
{
lean_ctor_set(v___x_1472_, 0, v_e_1474_);
v___x_1476_ = v___x_1472_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v_e_1474_);
v___x_1476_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
return v___x_1476_;
}
}
case 1:
{
lean_object* v_e_1478_; lean_object* v___x_1479_; 
lean_del_object(v___x_1472_);
lean_dec_ref(v_e_1462_);
v_e_1478_ = lean_ctor_get(v_a_1470_, 0);
lean_inc_ref(v_e_1478_);
lean_dec_ref_known(v_a_1470_, 1);
v___x_1479_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1457_, v_post_1458_, v_usedLetOnly_1459_, v_skipConstInApp_1460_, v_skipInstances_1461_, v_e_1478_, v_a_1463_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_);
return v___x_1479_;
}
default: 
{
lean_object* v_e_x3f_1480_; 
lean_dec_ref(v_post_1458_);
lean_dec_ref(v_pre_1457_);
v_e_x3f_1480_ = lean_ctor_get(v_a_1470_, 0);
lean_inc(v_e_x3f_1480_);
lean_dec_ref_known(v_a_1470_, 1);
if (lean_obj_tag(v_e_x3f_1480_) == 0)
{
lean_object* v___x_1482_; 
if (v_isShared_1473_ == 0)
{
lean_ctor_set(v___x_1472_, 0, v_e_1462_);
v___x_1482_ = v___x_1472_;
goto v_reusejp_1481_;
}
else
{
lean_object* v_reuseFailAlloc_1483_; 
v_reuseFailAlloc_1483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1483_, 0, v_e_1462_);
v___x_1482_ = v_reuseFailAlloc_1483_;
goto v_reusejp_1481_;
}
v_reusejp_1481_:
{
return v___x_1482_;
}
}
else
{
lean_object* v_val_1484_; lean_object* v___x_1486_; 
lean_dec_ref(v_e_1462_);
v_val_1484_ = lean_ctor_get(v_e_x3f_1480_, 0);
lean_inc(v_val_1484_);
lean_dec_ref_known(v_e_x3f_1480_, 1);
if (v_isShared_1473_ == 0)
{
lean_ctor_set(v___x_1472_, 0, v_val_1484_);
v___x_1486_ = v___x_1472_;
goto v_reusejp_1485_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v_val_1484_);
v___x_1486_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1485_;
}
v_reusejp_1485_:
{
return v___x_1486_;
}
}
}
}
}
}
else
{
lean_object* v_a_1489_; lean_object* v___x_1491_; uint8_t v_isShared_1492_; uint8_t v_isSharedCheck_1496_; 
lean_dec_ref(v_e_1462_);
lean_dec_ref(v_post_1458_);
lean_dec_ref(v_pre_1457_);
v_a_1489_ = lean_ctor_get(v___x_1469_, 0);
v_isSharedCheck_1496_ = !lean_is_exclusive(v___x_1469_);
if (v_isSharedCheck_1496_ == 0)
{
v___x_1491_ = v___x_1469_;
v_isShared_1492_ = v_isSharedCheck_1496_;
goto v_resetjp_1490_;
}
else
{
lean_inc(v_a_1489_);
lean_dec(v___x_1469_);
v___x_1491_ = lean_box(0);
v_isShared_1492_ = v_isSharedCheck_1496_;
goto v_resetjp_1490_;
}
v_resetjp_1490_:
{
lean_object* v___x_1494_; 
if (v_isShared_1492_ == 0)
{
v___x_1494_ = v___x_1491_;
goto v_reusejp_1493_;
}
else
{
lean_object* v_reuseFailAlloc_1495_; 
v_reuseFailAlloc_1495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1495_, 0, v_a_1489_);
v___x_1494_ = v_reuseFailAlloc_1495_;
goto v_reusejp_1493_;
}
v_reusejp_1493_:
{
return v___x_1494_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0(lean_object* v_pre_1497_, lean_object* v_post_1498_, uint8_t v_usedLetOnly_1499_, uint8_t v_skipConstInApp_1500_, uint8_t v_skipInstances_1501_, lean_object* v___x_1502_, lean_object* v___y_1503_, lean_object* v_b_1504_, lean_object* v_a_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_){
_start:
{
lean_object* v___x_1511_; 
v___x_1511_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1497_, v_post_1498_, v_usedLetOnly_1499_, v_skipConstInApp_1500_, v_skipInstances_1501_, v___x_1502_, v___y_1503_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_);
if (lean_obj_tag(v___x_1511_) == 0)
{
lean_object* v_a_1512_; lean_object* v___x_1514_; uint8_t v_isShared_1515_; uint8_t v_isSharedCheck_1521_; 
v_a_1512_ = lean_ctor_get(v___x_1511_, 0);
v_isSharedCheck_1521_ = !lean_is_exclusive(v___x_1511_);
if (v_isSharedCheck_1521_ == 0)
{
v___x_1514_ = v___x_1511_;
v_isShared_1515_ = v_isSharedCheck_1521_;
goto v_resetjp_1513_;
}
else
{
lean_inc(v_a_1512_);
lean_dec(v___x_1511_);
v___x_1514_ = lean_box(0);
v_isShared_1515_ = v_isSharedCheck_1521_;
goto v_resetjp_1513_;
}
v_resetjp_1513_:
{
lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1519_; 
v___x_1516_ = lean_array_fset(v_b_1504_, v_a_1505_, v_a_1512_);
v___x_1517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1517_, 0, v___x_1516_);
if (v_isShared_1515_ == 0)
{
lean_ctor_set(v___x_1514_, 0, v___x_1517_);
v___x_1519_ = v___x_1514_;
goto v_reusejp_1518_;
}
else
{
lean_object* v_reuseFailAlloc_1520_; 
v_reuseFailAlloc_1520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1520_, 0, v___x_1517_);
v___x_1519_ = v_reuseFailAlloc_1520_;
goto v_reusejp_1518_;
}
v_reusejp_1518_:
{
return v___x_1519_;
}
}
}
else
{
lean_object* v_a_1522_; lean_object* v___x_1524_; uint8_t v_isShared_1525_; uint8_t v_isSharedCheck_1529_; 
lean_dec_ref(v_b_1504_);
v_a_1522_ = lean_ctor_get(v___x_1511_, 0);
v_isSharedCheck_1529_ = !lean_is_exclusive(v___x_1511_);
if (v_isSharedCheck_1529_ == 0)
{
v___x_1524_ = v___x_1511_;
v_isShared_1525_ = v_isSharedCheck_1529_;
goto v_resetjp_1523_;
}
else
{
lean_inc(v_a_1522_);
lean_dec(v___x_1511_);
v___x_1524_ = lean_box(0);
v_isShared_1525_ = v_isSharedCheck_1529_;
goto v_resetjp_1523_;
}
v_resetjp_1523_:
{
lean_object* v___x_1527_; 
if (v_isShared_1525_ == 0)
{
v___x_1527_ = v___x_1524_;
goto v_reusejp_1526_;
}
else
{
lean_object* v_reuseFailAlloc_1528_; 
v_reuseFailAlloc_1528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1528_, 0, v_a_1522_);
v___x_1527_ = v_reuseFailAlloc_1528_;
goto v_reusejp_1526_;
}
v_reusejp_1526_:
{
return v___x_1527_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0___boxed(lean_object* v_pre_1530_, lean_object* v_post_1531_, lean_object* v_usedLetOnly_1532_, lean_object* v_skipConstInApp_1533_, lean_object* v_skipInstances_1534_, lean_object* v___x_1535_, lean_object* v___y_1536_, lean_object* v_b_1537_, lean_object* v_a_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_){
_start:
{
uint8_t v_usedLetOnly_boxed_1544_; uint8_t v_skipConstInApp_boxed_1545_; uint8_t v_skipInstances_boxed_1546_; lean_object* v_res_1547_; 
v_usedLetOnly_boxed_1544_ = lean_unbox(v_usedLetOnly_1532_);
v_skipConstInApp_boxed_1545_ = lean_unbox(v_skipConstInApp_1533_);
v_skipInstances_boxed_1546_ = lean_unbox(v_skipInstances_1534_);
v_res_1547_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0(v_pre_1530_, v_post_1531_, v_usedLetOnly_boxed_1544_, v_skipConstInApp_boxed_1545_, v_skipInstances_boxed_1546_, v___x_1535_, v___y_1536_, v_b_1537_, v_a_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_);
lean_dec(v___y_1542_);
lean_dec_ref(v___y_1541_);
lean_dec(v___y_1540_);
lean_dec_ref(v___y_1539_);
lean_dec(v_a_1538_);
lean_dec(v___y_1536_);
return v_res_1547_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg(lean_object* v_upperBound_1548_, lean_object* v___x_1549_, lean_object* v_pre_1550_, lean_object* v_post_1551_, uint8_t v_usedLetOnly_1552_, uint8_t v_skipConstInApp_1553_, uint8_t v_skipInstances_1554_, lean_object* v_a_1555_, lean_object* v_b_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_){
_start:
{
lean_object* v___y_1564_; uint8_t v___x_1587_; 
v___x_1587_ = lean_nat_dec_lt(v_a_1555_, v_upperBound_1548_);
if (v___x_1587_ == 0)
{
lean_object* v___x_1588_; 
lean_dec(v_a_1555_);
lean_dec_ref(v_post_1551_);
lean_dec_ref(v_pre_1550_);
v___x_1588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1588_, 0, v_b_1556_);
return v___x_1588_;
}
else
{
lean_object* v___x_1589_; lean_object* v___x_1590_; uint8_t v___x_1591_; 
v___x_1589_ = lean_array_fget_borrowed(v_b_1556_, v_a_1555_);
v___x_1590_ = lean_array_get_size(v___x_1549_);
v___x_1591_ = lean_nat_dec_lt(v_a_1555_, v___x_1590_);
if (v___x_1591_ == 0)
{
lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___f_1595_; 
lean_inc(v___x_1589_);
v___x_1592_ = lean_box(v_usedLetOnly_1552_);
v___x_1593_ = lean_box(v_skipConstInApp_1553_);
v___x_1594_ = lean_box(v_skipInstances_1554_);
lean_inc(v_a_1555_);
lean_inc(v___y_1557_);
lean_inc_ref(v_post_1551_);
lean_inc_ref(v_pre_1550_);
v___f_1595_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_1595_, 0, v_pre_1550_);
lean_closure_set(v___f_1595_, 1, v_post_1551_);
lean_closure_set(v___f_1595_, 2, v___x_1592_);
lean_closure_set(v___f_1595_, 3, v___x_1593_);
lean_closure_set(v___f_1595_, 4, v___x_1594_);
lean_closure_set(v___f_1595_, 5, v___x_1589_);
lean_closure_set(v___f_1595_, 6, v___y_1557_);
lean_closure_set(v___f_1595_, 7, v_b_1556_);
lean_closure_set(v___f_1595_, 8, v_a_1555_);
v___y_1564_ = v___f_1595_;
goto v___jp_1563_;
}
else
{
lean_object* v___x_1596_; uint8_t v_isInstance_1597_; 
v___x_1596_ = lean_array_fget_borrowed(v___x_1549_, v_a_1555_);
v_isInstance_1597_ = lean_ctor_get_uint8(v___x_1596_, sizeof(void*)*1 + 4);
if (v_isInstance_1597_ == 0)
{
lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___f_1601_; 
lean_inc(v___x_1589_);
v___x_1598_ = lean_box(v_usedLetOnly_1552_);
v___x_1599_ = lean_box(v_skipConstInApp_1553_);
v___x_1600_ = lean_box(v_skipInstances_1554_);
lean_inc(v_a_1555_);
lean_inc(v___y_1557_);
lean_inc_ref(v_post_1551_);
lean_inc_ref(v_pre_1550_);
v___f_1601_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_1601_, 0, v_pre_1550_);
lean_closure_set(v___f_1601_, 1, v_post_1551_);
lean_closure_set(v___f_1601_, 2, v___x_1598_);
lean_closure_set(v___f_1601_, 3, v___x_1599_);
lean_closure_set(v___f_1601_, 4, v___x_1600_);
lean_closure_set(v___f_1601_, 5, v___x_1589_);
lean_closure_set(v___f_1601_, 6, v___y_1557_);
lean_closure_set(v___f_1601_, 7, v_b_1556_);
lean_closure_set(v___f_1601_, 8, v_a_1555_);
v___y_1564_ = v___f_1601_;
goto v___jp_1563_;
}
else
{
lean_object* v___x_1602_; lean_object* v___f_1603_; 
v___x_1602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1602_, 0, v_b_1556_);
v___f_1603_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___lam__2___boxed), 6, 1);
lean_closure_set(v___f_1603_, 0, v___x_1602_);
v___y_1564_ = v___f_1603_;
goto v___jp_1563_;
}
}
}
v___jp_1563_:
{
lean_object* v___x_1565_; 
lean_inc(v___y_1561_);
lean_inc_ref(v___y_1560_);
lean_inc(v___y_1559_);
lean_inc_ref(v___y_1558_);
v___x_1565_ = lean_apply_5(v___y_1564_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_, lean_box(0));
if (lean_obj_tag(v___x_1565_) == 0)
{
lean_object* v_a_1566_; lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1578_; 
v_a_1566_ = lean_ctor_get(v___x_1565_, 0);
v_isSharedCheck_1578_ = !lean_is_exclusive(v___x_1565_);
if (v_isSharedCheck_1578_ == 0)
{
v___x_1568_ = v___x_1565_;
v_isShared_1569_ = v_isSharedCheck_1578_;
goto v_resetjp_1567_;
}
else
{
lean_inc(v_a_1566_);
lean_dec(v___x_1565_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1578_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
if (lean_obj_tag(v_a_1566_) == 0)
{
lean_object* v_a_1570_; lean_object* v___x_1572_; 
lean_dec(v_a_1555_);
lean_dec_ref(v_post_1551_);
lean_dec_ref(v_pre_1550_);
v_a_1570_ = lean_ctor_get(v_a_1566_, 0);
lean_inc(v_a_1570_);
lean_dec_ref_known(v_a_1566_, 1);
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 0, v_a_1570_);
v___x_1572_ = v___x_1568_;
goto v_reusejp_1571_;
}
else
{
lean_object* v_reuseFailAlloc_1573_; 
v_reuseFailAlloc_1573_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1573_, 0, v_a_1570_);
v___x_1572_ = v_reuseFailAlloc_1573_;
goto v_reusejp_1571_;
}
v_reusejp_1571_:
{
return v___x_1572_;
}
}
else
{
lean_object* v_a_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; 
lean_del_object(v___x_1568_);
v_a_1574_ = lean_ctor_get(v_a_1566_, 0);
lean_inc(v_a_1574_);
lean_dec_ref_known(v_a_1566_, 1);
v___x_1575_ = lean_unsigned_to_nat(1u);
v___x_1576_ = lean_nat_add(v_a_1555_, v___x_1575_);
lean_dec(v_a_1555_);
v_a_1555_ = v___x_1576_;
v_b_1556_ = v_a_1574_;
goto _start;
}
}
}
else
{
lean_object* v_a_1579_; lean_object* v___x_1581_; uint8_t v_isShared_1582_; uint8_t v_isSharedCheck_1586_; 
lean_dec(v_a_1555_);
lean_dec_ref(v_post_1551_);
lean_dec_ref(v_pre_1550_);
v_a_1579_ = lean_ctor_get(v___x_1565_, 0);
v_isSharedCheck_1586_ = !lean_is_exclusive(v___x_1565_);
if (v_isSharedCheck_1586_ == 0)
{
v___x_1581_ = v___x_1565_;
v_isShared_1582_ = v_isSharedCheck_1586_;
goto v_resetjp_1580_;
}
else
{
lean_inc(v_a_1579_);
lean_dec(v___x_1565_);
v___x_1581_ = lean_box(0);
v_isShared_1582_ = v_isSharedCheck_1586_;
goto v_resetjp_1580_;
}
v_resetjp_1580_:
{
lean_object* v___x_1584_; 
if (v_isShared_1582_ == 0)
{
v___x_1584_ = v___x_1581_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v_a_1579_);
v___x_1584_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
return v___x_1584_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___lam__0(lean_object* v_fvars_1606_, lean_object* v_pre_1607_, lean_object* v_post_1608_, uint8_t v_usedLetOnly_1609_, uint8_t v_skipConstInApp_1610_, uint8_t v_skipInstances_1611_, lean_object* v_body_1612_, lean_object* v_x_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_){
_start:
{
lean_object* v___x_1620_; lean_object* v___x_1621_; 
v___x_1620_ = lean_array_push(v_fvars_1606_, v_x_1613_);
v___x_1621_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14(v_pre_1607_, v_post_1608_, v_usedLetOnly_1609_, v_skipConstInApp_1610_, v_skipInstances_1611_, v___x_1620_, v_body_1612_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
return v___x_1621_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___lam__0___boxed(lean_object* v_fvars_1622_, lean_object* v_pre_1623_, lean_object* v_post_1624_, lean_object* v_usedLetOnly_1625_, lean_object* v_skipConstInApp_1626_, lean_object* v_skipInstances_1627_, lean_object* v_body_1628_, lean_object* v_x_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_){
_start:
{
uint8_t v_usedLetOnly_boxed_1636_; uint8_t v_skipConstInApp_boxed_1637_; uint8_t v_skipInstances_boxed_1638_; lean_object* v_res_1639_; 
v_usedLetOnly_boxed_1636_ = lean_unbox(v_usedLetOnly_1625_);
v_skipConstInApp_boxed_1637_ = lean_unbox(v_skipConstInApp_1626_);
v_skipInstances_boxed_1638_ = lean_unbox(v_skipInstances_1627_);
v_res_1639_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___lam__0(v_fvars_1622_, v_pre_1623_, v_post_1624_, v_usedLetOnly_boxed_1636_, v_skipConstInApp_boxed_1637_, v_skipInstances_boxed_1638_, v_body_1628_, v_x_1629_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_);
lean_dec(v___y_1634_);
lean_dec_ref(v___y_1633_);
lean_dec(v___y_1632_);
lean_dec_ref(v___y_1631_);
lean_dec(v___y_1630_);
return v_res_1639_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14(lean_object* v_pre_1640_, lean_object* v_post_1641_, uint8_t v_usedLetOnly_1642_, uint8_t v_skipConstInApp_1643_, uint8_t v_skipInstances_1644_, lean_object* v_fvars_1645_, lean_object* v_e_1646_, lean_object* v_a_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_){
_start:
{
if (lean_obj_tag(v_e_1646_) == 6)
{
lean_object* v_binderName_1653_; lean_object* v_binderType_1654_; lean_object* v_body_1655_; uint8_t v_binderInfo_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___f_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; 
v_binderName_1653_ = lean_ctor_get(v_e_1646_, 0);
lean_inc(v_binderName_1653_);
v_binderType_1654_ = lean_ctor_get(v_e_1646_, 1);
lean_inc_ref(v_binderType_1654_);
v_body_1655_ = lean_ctor_get(v_e_1646_, 2);
lean_inc_ref(v_body_1655_);
v_binderInfo_1656_ = lean_ctor_get_uint8(v_e_1646_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1646_, 3);
v___x_1657_ = lean_box(v_usedLetOnly_1642_);
v___x_1658_ = lean_box(v_skipConstInApp_1643_);
v___x_1659_ = lean_box(v_skipInstances_1644_);
lean_inc_ref(v_post_1641_);
lean_inc_ref(v_pre_1640_);
lean_inc_ref(v_fvars_1645_);
v___f_1660_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___lam__0___boxed), 14, 7);
lean_closure_set(v___f_1660_, 0, v_fvars_1645_);
lean_closure_set(v___f_1660_, 1, v_pre_1640_);
lean_closure_set(v___f_1660_, 2, v_post_1641_);
lean_closure_set(v___f_1660_, 3, v___x_1657_);
lean_closure_set(v___f_1660_, 4, v___x_1658_);
lean_closure_set(v___f_1660_, 5, v___x_1659_);
lean_closure_set(v___f_1660_, 6, v_body_1655_);
v___x_1661_ = lean_expr_instantiate_rev(v_binderType_1654_, v_fvars_1645_);
lean_dec_ref(v_fvars_1645_);
lean_dec_ref(v_binderType_1654_);
v___x_1662_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1640_, v_post_1641_, v_usedLetOnly_1642_, v_skipConstInApp_1643_, v_skipInstances_1644_, v___x_1661_, v_a_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_);
if (lean_obj_tag(v___x_1662_) == 0)
{
lean_object* v_a_1663_; uint8_t v___x_1664_; lean_object* v___x_1665_; 
v_a_1663_ = lean_ctor_get(v___x_1662_, 0);
lean_inc(v_a_1663_);
lean_dec_ref_known(v___x_1662_, 1);
v___x_1664_ = 0;
v___x_1665_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(v_binderName_1653_, v_binderInfo_1656_, v_a_1663_, v___f_1660_, v___x_1664_, v_a_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_);
return v___x_1665_;
}
else
{
lean_dec_ref(v___f_1660_);
lean_dec(v_binderName_1653_);
return v___x_1662_;
}
}
else
{
lean_object* v___x_1666_; lean_object* v___x_1667_; 
v___x_1666_ = lean_expr_instantiate_rev(v_e_1646_, v_fvars_1645_);
lean_dec_ref(v_e_1646_);
lean_inc_ref(v_post_1641_);
lean_inc_ref(v_pre_1640_);
v___x_1667_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1640_, v_post_1641_, v_usedLetOnly_1642_, v_skipConstInApp_1643_, v_skipInstances_1644_, v___x_1666_, v_a_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_);
if (lean_obj_tag(v___x_1667_) == 0)
{
lean_object* v_a_1668_; uint8_t v___x_1669_; uint8_t v___x_1670_; uint8_t v___x_1671_; lean_object* v___x_1672_; 
v_a_1668_ = lean_ctor_get(v___x_1667_, 0);
lean_inc(v_a_1668_);
lean_dec_ref_known(v___x_1667_, 1);
v___x_1669_ = 0;
v___x_1670_ = 1;
v___x_1671_ = 1;
v___x_1672_ = l_Lean_Meta_mkLambdaFVars(v_fvars_1645_, v_a_1668_, v___x_1669_, v_usedLetOnly_1642_, v___x_1669_, v___x_1670_, v___x_1671_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_);
lean_dec_ref(v_fvars_1645_);
if (lean_obj_tag(v___x_1672_) == 0)
{
lean_object* v_a_1673_; lean_object* v___x_1674_; 
v_a_1673_ = lean_ctor_get(v___x_1672_, 0);
lean_inc(v_a_1673_);
lean_dec_ref_known(v___x_1672_, 1);
v___x_1674_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1640_, v_post_1641_, v_usedLetOnly_1642_, v_skipConstInApp_1643_, v_skipInstances_1644_, v_a_1673_, v_a_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_);
return v___x_1674_;
}
else
{
lean_dec_ref(v_post_1641_);
lean_dec_ref(v_pre_1640_);
return v___x_1672_;
}
}
else
{
lean_dec_ref(v_fvars_1645_);
lean_dec_ref(v_post_1641_);
lean_dec_ref(v_pre_1640_);
return v___x_1667_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___lam__0(lean_object* v_fvars_1675_, lean_object* v_pre_1676_, lean_object* v_post_1677_, uint8_t v_usedLetOnly_1678_, uint8_t v_skipConstInApp_1679_, uint8_t v_skipInstances_1680_, lean_object* v_body_1681_, lean_object* v_x_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_){
_start:
{
lean_object* v___x_1689_; lean_object* v___x_1690_; 
v___x_1689_ = lean_array_push(v_fvars_1675_, v_x_1682_);
v___x_1690_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15(v_pre_1676_, v_post_1677_, v_usedLetOnly_1678_, v_skipConstInApp_1679_, v_skipInstances_1680_, v___x_1689_, v_body_1681_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_);
return v___x_1690_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___lam__0___boxed(lean_object* v_fvars_1691_, lean_object* v_pre_1692_, lean_object* v_post_1693_, lean_object* v_usedLetOnly_1694_, lean_object* v_skipConstInApp_1695_, lean_object* v_skipInstances_1696_, lean_object* v_body_1697_, lean_object* v_x_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_){
_start:
{
uint8_t v_usedLetOnly_boxed_1705_; uint8_t v_skipConstInApp_boxed_1706_; uint8_t v_skipInstances_boxed_1707_; lean_object* v_res_1708_; 
v_usedLetOnly_boxed_1705_ = lean_unbox(v_usedLetOnly_1694_);
v_skipConstInApp_boxed_1706_ = lean_unbox(v_skipConstInApp_1695_);
v_skipInstances_boxed_1707_ = lean_unbox(v_skipInstances_1696_);
v_res_1708_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___lam__0(v_fvars_1691_, v_pre_1692_, v_post_1693_, v_usedLetOnly_boxed_1705_, v_skipConstInApp_boxed_1706_, v_skipInstances_boxed_1707_, v_body_1697_, v_x_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_);
lean_dec(v___y_1703_);
lean_dec_ref(v___y_1702_);
lean_dec(v___y_1701_);
lean_dec_ref(v___y_1700_);
lean_dec(v___y_1699_);
return v_res_1708_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15(lean_object* v_pre_1709_, lean_object* v_post_1710_, uint8_t v_usedLetOnly_1711_, uint8_t v_skipConstInApp_1712_, uint8_t v_skipInstances_1713_, lean_object* v_fvars_1714_, lean_object* v_e_1715_, lean_object* v_a_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_){
_start:
{
if (lean_obj_tag(v_e_1715_) == 8)
{
lean_object* v_declName_1722_; lean_object* v_type_1723_; lean_object* v_value_1724_; lean_object* v_body_1725_; uint8_t v_nondep_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___f_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; 
v_declName_1722_ = lean_ctor_get(v_e_1715_, 0);
lean_inc(v_declName_1722_);
v_type_1723_ = lean_ctor_get(v_e_1715_, 1);
lean_inc_ref(v_type_1723_);
v_value_1724_ = lean_ctor_get(v_e_1715_, 2);
lean_inc_ref(v_value_1724_);
v_body_1725_ = lean_ctor_get(v_e_1715_, 3);
lean_inc_ref(v_body_1725_);
v_nondep_1726_ = lean_ctor_get_uint8(v_e_1715_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_1715_, 4);
v___x_1727_ = lean_box(v_usedLetOnly_1711_);
v___x_1728_ = lean_box(v_skipConstInApp_1712_);
v___x_1729_ = lean_box(v_skipInstances_1713_);
lean_inc_ref_n(v_post_1710_, 2);
lean_inc_ref_n(v_pre_1709_, 2);
lean_inc_ref(v_fvars_1714_);
v___f_1730_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___lam__0___boxed), 14, 7);
lean_closure_set(v___f_1730_, 0, v_fvars_1714_);
lean_closure_set(v___f_1730_, 1, v_pre_1709_);
lean_closure_set(v___f_1730_, 2, v_post_1710_);
lean_closure_set(v___f_1730_, 3, v___x_1727_);
lean_closure_set(v___f_1730_, 4, v___x_1728_);
lean_closure_set(v___f_1730_, 5, v___x_1729_);
lean_closure_set(v___f_1730_, 6, v_body_1725_);
v___x_1731_ = lean_expr_instantiate_rev(v_type_1723_, v_fvars_1714_);
lean_dec_ref(v_type_1723_);
v___x_1732_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1709_, v_post_1710_, v_usedLetOnly_1711_, v_skipConstInApp_1712_, v_skipInstances_1713_, v___x_1731_, v_a_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_);
if (lean_obj_tag(v___x_1732_) == 0)
{
lean_object* v_a_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; 
v_a_1733_ = lean_ctor_get(v___x_1732_, 0);
lean_inc(v_a_1733_);
lean_dec_ref_known(v___x_1732_, 1);
v___x_1734_ = lean_expr_instantiate_rev(v_value_1724_, v_fvars_1714_);
lean_dec_ref(v_fvars_1714_);
lean_dec_ref(v_value_1724_);
v___x_1735_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1709_, v_post_1710_, v_usedLetOnly_1711_, v_skipConstInApp_1712_, v_skipInstances_1713_, v___x_1734_, v_a_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_);
if (lean_obj_tag(v___x_1735_) == 0)
{
lean_object* v_a_1736_; uint8_t v___x_1737_; lean_object* v___x_1738_; 
v_a_1736_ = lean_ctor_get(v___x_1735_, 0);
lean_inc(v_a_1736_);
lean_dec_ref_known(v___x_1735_, 1);
v___x_1737_ = 0;
v___x_1738_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg(v_declName_1722_, v_a_1733_, v_a_1736_, v___f_1730_, v_nondep_1726_, v___x_1737_, v_a_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_);
return v___x_1738_;
}
else
{
lean_dec(v_a_1733_);
lean_dec_ref(v___f_1730_);
lean_dec(v_declName_1722_);
return v___x_1735_;
}
}
else
{
lean_dec_ref(v___f_1730_);
lean_dec_ref(v_value_1724_);
lean_dec(v_declName_1722_);
lean_dec_ref(v_fvars_1714_);
lean_dec_ref(v_post_1710_);
lean_dec_ref(v_pre_1709_);
return v___x_1732_;
}
}
else
{
lean_object* v___x_1739_; lean_object* v___x_1740_; 
v___x_1739_ = lean_expr_instantiate_rev(v_e_1715_, v_fvars_1714_);
lean_dec_ref(v_e_1715_);
lean_inc_ref(v_post_1710_);
lean_inc_ref(v_pre_1709_);
v___x_1740_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1709_, v_post_1710_, v_usedLetOnly_1711_, v_skipConstInApp_1712_, v_skipInstances_1713_, v___x_1739_, v_a_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_);
if (lean_obj_tag(v___x_1740_) == 0)
{
lean_object* v_a_1741_; uint8_t v___x_1742_; uint8_t v___x_1743_; lean_object* v___x_1744_; 
v_a_1741_ = lean_ctor_get(v___x_1740_, 0);
lean_inc(v_a_1741_);
lean_dec_ref_known(v___x_1740_, 1);
v___x_1742_ = 0;
v___x_1743_ = 1;
v___x_1744_ = l_Lean_Meta_mkLetFVars(v_fvars_1714_, v_a_1741_, v_usedLetOnly_1711_, v___x_1742_, v___x_1743_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_);
lean_dec_ref(v_fvars_1714_);
if (lean_obj_tag(v___x_1744_) == 0)
{
lean_object* v_a_1745_; lean_object* v___x_1746_; 
v_a_1745_ = lean_ctor_get(v___x_1744_, 0);
lean_inc(v_a_1745_);
lean_dec_ref_known(v___x_1744_, 1);
v___x_1746_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1709_, v_post_1710_, v_usedLetOnly_1711_, v_skipConstInApp_1712_, v_skipInstances_1713_, v_a_1745_, v_a_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_);
return v___x_1746_;
}
else
{
lean_dec_ref(v_post_1710_);
lean_dec_ref(v_pre_1709_);
return v___x_1744_;
}
}
else
{
lean_dec_ref(v_fvars_1714_);
lean_dec_ref(v_post_1710_);
lean_dec_ref(v_pre_1709_);
return v___x_1740_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1(uint8_t v_skipInstances_1747_, lean_object* v_pre_1748_, lean_object* v_post_1749_, uint8_t v_usedLetOnly_1750_, uint8_t v_skipConstInApp_1751_, lean_object* v___x_1752_, lean_object* v_e_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_){
_start:
{
lean_object* v___y_1761_; lean_object* v_f_1762_; lean_object* v___y_1763_; lean_object* v___x_1803_; 
v___x_1803_ = l_Lean_Core_checkSystem(v___x_1752_, v___y_1757_, v___y_1758_);
if (lean_obj_tag(v___x_1803_) == 0)
{
lean_object* v___x_1804_; 
lean_dec_ref_known(v___x_1803_, 1);
lean_inc_ref(v_pre_1748_);
lean_inc(v___y_1758_);
lean_inc_ref(v___y_1757_);
lean_inc(v___y_1756_);
lean_inc_ref(v___y_1755_);
lean_inc_ref(v_e_1753_);
v___x_1804_ = lean_apply_6(v_pre_1748_, v_e_1753_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_, lean_box(0));
if (lean_obj_tag(v___x_1804_) == 0)
{
lean_object* v_a_1805_; lean_object* v___x_1807_; uint8_t v_isShared_1808_; uint8_t v_isSharedCheck_1863_; 
v_a_1805_ = lean_ctor_get(v___x_1804_, 0);
v_isSharedCheck_1863_ = !lean_is_exclusive(v___x_1804_);
if (v_isSharedCheck_1863_ == 0)
{
v___x_1807_ = v___x_1804_;
v_isShared_1808_ = v_isSharedCheck_1863_;
goto v_resetjp_1806_;
}
else
{
lean_inc(v_a_1805_);
lean_dec(v___x_1804_);
v___x_1807_ = lean_box(0);
v_isShared_1808_ = v_isSharedCheck_1863_;
goto v_resetjp_1806_;
}
v_resetjp_1806_:
{
lean_object* v___y_1810_; lean_object* v___y_1811_; lean_object* v___y_1812_; lean_object* v_f_1816_; lean_object* v_args_1817_; lean_object* v___y_1818_; lean_object* v___y_1821_; 
switch(lean_obj_tag(v_a_1805_))
{
case 0:
{
lean_object* v_e_1855_; lean_object* v___x_1857_; 
lean_dec_ref(v_e_1753_);
lean_dec_ref(v_post_1749_);
lean_dec_ref(v_pre_1748_);
v_e_1855_ = lean_ctor_get(v_a_1805_, 0);
lean_inc_ref(v_e_1855_);
lean_dec_ref_known(v_a_1805_, 1);
if (v_isShared_1808_ == 0)
{
lean_ctor_set(v___x_1807_, 0, v_e_1855_);
v___x_1857_ = v___x_1807_;
goto v_reusejp_1856_;
}
else
{
lean_object* v_reuseFailAlloc_1858_; 
v_reuseFailAlloc_1858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1858_, 0, v_e_1855_);
v___x_1857_ = v_reuseFailAlloc_1858_;
goto v_reusejp_1856_;
}
v_reusejp_1856_:
{
return v___x_1857_;
}
}
case 1:
{
lean_object* v_e_1859_; lean_object* v___x_1860_; 
lean_del_object(v___x_1807_);
lean_dec_ref(v_e_1753_);
v_e_1859_ = lean_ctor_get(v_a_1805_, 0);
lean_inc_ref(v_e_1859_);
lean_dec_ref_known(v_a_1805_, 1);
v___x_1860_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1748_, v_post_1749_, v_usedLetOnly_1750_, v_skipConstInApp_1751_, v_skipInstances_1747_, v_e_1859_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
return v___x_1860_;
}
default: 
{
lean_object* v_e_x3f_1861_; 
lean_del_object(v___x_1807_);
v_e_x3f_1861_ = lean_ctor_get(v_a_1805_, 0);
lean_inc(v_e_x3f_1861_);
lean_dec_ref_known(v_a_1805_, 1);
if (lean_obj_tag(v_e_x3f_1861_) == 0)
{
v___y_1821_ = v_e_1753_;
goto v___jp_1820_;
}
else
{
lean_object* v_val_1862_; 
lean_dec_ref(v_e_1753_);
v_val_1862_ = lean_ctor_get(v_e_x3f_1861_, 0);
lean_inc(v_val_1862_);
lean_dec_ref_known(v_e_x3f_1861_, 1);
v___y_1821_ = v_val_1862_;
goto v___jp_1820_;
}
}
}
v___jp_1809_:
{
lean_object* v___x_1813_; 
lean_inc_ref(v_post_1749_);
lean_inc_ref(v_pre_1748_);
v___x_1813_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1748_, v_post_1749_, v_usedLetOnly_1750_, v_skipConstInApp_1751_, v_skipInstances_1747_, v___y_1811_, v___y_1812_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
if (lean_obj_tag(v___x_1813_) == 0)
{
lean_object* v_a_1814_; 
v_a_1814_ = lean_ctor_get(v___x_1813_, 0);
lean_inc(v_a_1814_);
lean_dec_ref_known(v___x_1813_, 1);
v___y_1761_ = v___y_1810_;
v_f_1762_ = v_a_1814_;
v___y_1763_ = v___y_1812_;
goto v___jp_1760_;
}
else
{
lean_dec_ref(v___y_1810_);
lean_dec_ref(v_post_1749_);
lean_dec_ref(v_pre_1748_);
return v___x_1813_;
}
}
v___jp_1815_:
{
if (v_skipConstInApp_1751_ == 0)
{
v___y_1810_ = v_args_1817_;
v___y_1811_ = v_f_1816_;
v___y_1812_ = v___y_1818_;
goto v___jp_1809_;
}
else
{
uint8_t v___x_1819_; 
v___x_1819_ = l_Lean_Expr_isConst(v_f_1816_);
if (v___x_1819_ == 0)
{
v___y_1810_ = v_args_1817_;
v___y_1811_ = v_f_1816_;
v___y_1812_ = v___y_1818_;
goto v___jp_1809_;
}
else
{
v___y_1761_ = v_args_1817_;
v_f_1762_ = v_f_1816_;
v___y_1763_ = v___y_1818_;
goto v___jp_1760_;
}
}
}
v___jp_1820_:
{
switch(lean_obj_tag(v___y_1821_))
{
case 7:
{
lean_object* v___x_1822_; lean_object* v___x_1823_; 
v___x_1822_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0));
v___x_1823_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13(v_pre_1748_, v_post_1749_, v_usedLetOnly_1750_, v_skipConstInApp_1751_, v_skipInstances_1747_, v___x_1822_, v___y_1821_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
return v___x_1823_;
}
case 6:
{
lean_object* v___x_1824_; lean_object* v___x_1825_; 
v___x_1824_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0));
v___x_1825_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14(v_pre_1748_, v_post_1749_, v_usedLetOnly_1750_, v_skipConstInApp_1751_, v_skipInstances_1747_, v___x_1824_, v___y_1821_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
return v___x_1825_;
}
case 8:
{
lean_object* v___x_1826_; lean_object* v___x_1827_; 
v___x_1826_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0));
v___x_1827_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15(v_pre_1748_, v_post_1749_, v_usedLetOnly_1750_, v_skipConstInApp_1751_, v_skipInstances_1747_, v___x_1826_, v___y_1821_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
return v___x_1827_;
}
case 5:
{
lean_object* v___x_1828_; uint8_t v___x_1829_; 
v___x_1828_ = l_Lean_Expr_getAppFn(v___y_1821_);
v___x_1829_ = l_Lean_Expr_isApp(v___y_1821_);
if (v___x_1829_ == 0)
{
lean_object* v___x_1830_; 
lean_dec_ref_known(v___y_1821_, 2);
v___x_1830_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0));
v_f_1816_ = v___x_1828_;
v_args_1817_ = v___x_1830_;
v___y_1818_ = v___y_1754_;
goto v___jp_1815_;
}
else
{
lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1831_ = l_Lean_Expr_getAppNumArgs(v___y_1821_);
v___x_1832_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1831_, v___y_1821_);
lean_dec_ref_known(v___y_1821_, 2);
lean_dec(v___x_1831_);
v_f_1816_ = v___x_1828_;
v_args_1817_ = v___x_1832_;
v___y_1818_ = v___y_1754_;
goto v___jp_1815_;
}
}
case 10:
{
lean_object* v_data_1833_; lean_object* v_expr_1834_; lean_object* v___x_1835_; 
v_data_1833_ = lean_ctor_get(v___y_1821_, 0);
v_expr_1834_ = lean_ctor_get(v___y_1821_, 1);
lean_inc_ref(v_expr_1834_);
lean_inc_ref(v_post_1749_);
lean_inc_ref(v_pre_1748_);
v___x_1835_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1748_, v_post_1749_, v_usedLetOnly_1750_, v_skipConstInApp_1751_, v_skipInstances_1747_, v_expr_1834_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
if (lean_obj_tag(v___x_1835_) == 0)
{
lean_object* v_a_1836_; size_t v___x_1837_; size_t v___x_1838_; uint8_t v___x_1839_; 
v_a_1836_ = lean_ctor_get(v___x_1835_, 0);
lean_inc(v_a_1836_);
lean_dec_ref_known(v___x_1835_, 1);
v___x_1837_ = lean_ptr_addr(v_expr_1834_);
v___x_1838_ = lean_ptr_addr(v_a_1836_);
v___x_1839_ = lean_usize_dec_eq(v___x_1837_, v___x_1838_);
if (v___x_1839_ == 0)
{
lean_object* v___x_1840_; lean_object* v___x_1841_; 
lean_inc(v_data_1833_);
lean_dec_ref_known(v___y_1821_, 2);
v___x_1840_ = l_Lean_Expr_mdata___override(v_data_1833_, v_a_1836_);
v___x_1841_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1748_, v_post_1749_, v_usedLetOnly_1750_, v_skipConstInApp_1751_, v_skipInstances_1747_, v___x_1840_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
return v___x_1841_;
}
else
{
lean_object* v___x_1842_; 
lean_dec(v_a_1836_);
v___x_1842_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1748_, v_post_1749_, v_usedLetOnly_1750_, v_skipConstInApp_1751_, v_skipInstances_1747_, v___y_1821_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
return v___x_1842_;
}
}
else
{
lean_dec_ref_known(v___y_1821_, 2);
lean_dec_ref(v_post_1749_);
lean_dec_ref(v_pre_1748_);
return v___x_1835_;
}
}
case 11:
{
lean_object* v_typeName_1843_; lean_object* v_idx_1844_; lean_object* v_struct_1845_; lean_object* v___x_1846_; 
v_typeName_1843_ = lean_ctor_get(v___y_1821_, 0);
v_idx_1844_ = lean_ctor_get(v___y_1821_, 1);
v_struct_1845_ = lean_ctor_get(v___y_1821_, 2);
lean_inc_ref(v_struct_1845_);
lean_inc_ref(v_post_1749_);
lean_inc_ref(v_pre_1748_);
v___x_1846_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1748_, v_post_1749_, v_usedLetOnly_1750_, v_skipConstInApp_1751_, v_skipInstances_1747_, v_struct_1845_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
if (lean_obj_tag(v___x_1846_) == 0)
{
lean_object* v_a_1847_; size_t v___x_1848_; size_t v___x_1849_; uint8_t v___x_1850_; 
v_a_1847_ = lean_ctor_get(v___x_1846_, 0);
lean_inc(v_a_1847_);
lean_dec_ref_known(v___x_1846_, 1);
v___x_1848_ = lean_ptr_addr(v_struct_1845_);
v___x_1849_ = lean_ptr_addr(v_a_1847_);
v___x_1850_ = lean_usize_dec_eq(v___x_1848_, v___x_1849_);
if (v___x_1850_ == 0)
{
lean_object* v___x_1851_; lean_object* v___x_1852_; 
lean_inc(v_idx_1844_);
lean_inc(v_typeName_1843_);
lean_dec_ref_known(v___y_1821_, 3);
v___x_1851_ = l_Lean_Expr_proj___override(v_typeName_1843_, v_idx_1844_, v_a_1847_);
v___x_1852_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1748_, v_post_1749_, v_usedLetOnly_1750_, v_skipConstInApp_1751_, v_skipInstances_1747_, v___x_1851_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
return v___x_1852_;
}
else
{
lean_object* v___x_1853_; 
lean_dec(v_a_1847_);
v___x_1853_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1748_, v_post_1749_, v_usedLetOnly_1750_, v_skipConstInApp_1751_, v_skipInstances_1747_, v___y_1821_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
return v___x_1853_;
}
}
else
{
lean_dec_ref_known(v___y_1821_, 3);
lean_dec_ref(v_post_1749_);
lean_dec_ref(v_pre_1748_);
return v___x_1846_;
}
}
default: 
{
lean_object* v___x_1854_; 
v___x_1854_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1748_, v_post_1749_, v_usedLetOnly_1750_, v_skipConstInApp_1751_, v_skipInstances_1747_, v___y_1821_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
return v___x_1854_;
}
}
}
}
}
else
{
lean_object* v_a_1864_; lean_object* v___x_1866_; uint8_t v_isShared_1867_; uint8_t v_isSharedCheck_1871_; 
lean_dec_ref(v_e_1753_);
lean_dec_ref(v_post_1749_);
lean_dec_ref(v_pre_1748_);
v_a_1864_ = lean_ctor_get(v___x_1804_, 0);
v_isSharedCheck_1871_ = !lean_is_exclusive(v___x_1804_);
if (v_isSharedCheck_1871_ == 0)
{
v___x_1866_ = v___x_1804_;
v_isShared_1867_ = v_isSharedCheck_1871_;
goto v_resetjp_1865_;
}
else
{
lean_inc(v_a_1864_);
lean_dec(v___x_1804_);
v___x_1866_ = lean_box(0);
v_isShared_1867_ = v_isSharedCheck_1871_;
goto v_resetjp_1865_;
}
v_resetjp_1865_:
{
lean_object* v___x_1869_; 
if (v_isShared_1867_ == 0)
{
v___x_1869_ = v___x_1866_;
goto v_reusejp_1868_;
}
else
{
lean_object* v_reuseFailAlloc_1870_; 
v_reuseFailAlloc_1870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1870_, 0, v_a_1864_);
v___x_1869_ = v_reuseFailAlloc_1870_;
goto v_reusejp_1868_;
}
v_reusejp_1868_:
{
return v___x_1869_;
}
}
}
}
else
{
lean_object* v_a_1872_; lean_object* v___x_1874_; uint8_t v_isShared_1875_; uint8_t v_isSharedCheck_1879_; 
lean_dec_ref(v_e_1753_);
lean_dec_ref(v_post_1749_);
lean_dec_ref(v_pre_1748_);
v_a_1872_ = lean_ctor_get(v___x_1803_, 0);
v_isSharedCheck_1879_ = !lean_is_exclusive(v___x_1803_);
if (v_isSharedCheck_1879_ == 0)
{
v___x_1874_ = v___x_1803_;
v_isShared_1875_ = v_isSharedCheck_1879_;
goto v_resetjp_1873_;
}
else
{
lean_inc(v_a_1872_);
lean_dec(v___x_1803_);
v___x_1874_ = lean_box(0);
v_isShared_1875_ = v_isSharedCheck_1879_;
goto v_resetjp_1873_;
}
v_resetjp_1873_:
{
lean_object* v___x_1877_; 
if (v_isShared_1875_ == 0)
{
v___x_1877_ = v___x_1874_;
goto v_reusejp_1876_;
}
else
{
lean_object* v_reuseFailAlloc_1878_; 
v_reuseFailAlloc_1878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1878_, 0, v_a_1872_);
v___x_1877_ = v_reuseFailAlloc_1878_;
goto v_reusejp_1876_;
}
v_reusejp_1876_:
{
return v___x_1877_;
}
}
}
v___jp_1760_:
{
if (v_skipInstances_1747_ == 0)
{
size_t v_sz_1764_; size_t v___x_1765_; lean_object* v___x_1766_; 
v_sz_1764_ = lean_array_size(v___y_1761_);
v___x_1765_ = ((size_t)0ULL);
lean_inc_ref(v_post_1749_);
lean_inc_ref(v_pre_1748_);
v___x_1766_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__10(v_pre_1748_, v_post_1749_, v_usedLetOnly_1750_, v_skipConstInApp_1751_, v_skipInstances_1747_, v_sz_1764_, v___x_1765_, v___y_1761_, v___y_1763_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
if (lean_obj_tag(v___x_1766_) == 0)
{
lean_object* v_a_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; 
v_a_1767_ = lean_ctor_get(v___x_1766_, 0);
lean_inc(v_a_1767_);
lean_dec_ref_known(v___x_1766_, 1);
v___x_1768_ = l_Lean_mkAppN(v_f_1762_, v_a_1767_);
lean_dec(v_a_1767_);
v___x_1769_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1748_, v_post_1749_, v_usedLetOnly_1750_, v_skipConstInApp_1751_, v_skipInstances_1747_, v___x_1768_, v___y_1763_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
return v___x_1769_;
}
else
{
lean_object* v_a_1770_; lean_object* v___x_1772_; uint8_t v_isShared_1773_; uint8_t v_isSharedCheck_1777_; 
lean_dec_ref(v_f_1762_);
lean_dec_ref(v_post_1749_);
lean_dec_ref(v_pre_1748_);
v_a_1770_ = lean_ctor_get(v___x_1766_, 0);
v_isSharedCheck_1777_ = !lean_is_exclusive(v___x_1766_);
if (v_isSharedCheck_1777_ == 0)
{
v___x_1772_ = v___x_1766_;
v_isShared_1773_ = v_isSharedCheck_1777_;
goto v_resetjp_1771_;
}
else
{
lean_inc(v_a_1770_);
lean_dec(v___x_1766_);
v___x_1772_ = lean_box(0);
v_isShared_1773_ = v_isSharedCheck_1777_;
goto v_resetjp_1771_;
}
v_resetjp_1771_:
{
lean_object* v___x_1775_; 
if (v_isShared_1773_ == 0)
{
v___x_1775_ = v___x_1772_;
goto v_reusejp_1774_;
}
else
{
lean_object* v_reuseFailAlloc_1776_; 
v_reuseFailAlloc_1776_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1776_, 0, v_a_1770_);
v___x_1775_ = v_reuseFailAlloc_1776_;
goto v_reusejp_1774_;
}
v_reusejp_1774_:
{
return v___x_1775_;
}
}
}
}
else
{
lean_object* v___x_1778_; lean_object* v___x_1779_; 
v___x_1778_ = lean_array_get_size(v___y_1761_);
lean_inc_ref(v_f_1762_);
v___x_1779_ = l_Lean_Meta_getFunInfoNArgs(v_f_1762_, v___x_1778_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
if (lean_obj_tag(v___x_1779_) == 0)
{
lean_object* v_a_1780_; lean_object* v_paramInfo_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; 
v_a_1780_ = lean_ctor_get(v___x_1779_, 0);
lean_inc(v_a_1780_);
lean_dec_ref_known(v___x_1779_, 1);
v_paramInfo_1781_ = lean_ctor_get(v_a_1780_, 0);
lean_inc_ref(v_paramInfo_1781_);
lean_dec(v_a_1780_);
v___x_1782_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_post_1749_);
lean_inc_ref(v_pre_1748_);
v___x_1783_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg(v___x_1778_, v_paramInfo_1781_, v_pre_1748_, v_post_1749_, v_usedLetOnly_1750_, v_skipConstInApp_1751_, v_skipInstances_1747_, v___x_1782_, v___y_1761_, v___y_1763_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
lean_dec_ref(v_paramInfo_1781_);
if (lean_obj_tag(v___x_1783_) == 0)
{
lean_object* v_a_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; 
v_a_1784_ = lean_ctor_get(v___x_1783_, 0);
lean_inc(v_a_1784_);
lean_dec_ref_known(v___x_1783_, 1);
v___x_1785_ = l_Lean_mkAppN(v_f_1762_, v_a_1784_);
lean_dec(v_a_1784_);
v___x_1786_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1748_, v_post_1749_, v_usedLetOnly_1750_, v_skipConstInApp_1751_, v_skipInstances_1747_, v___x_1785_, v___y_1763_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_);
return v___x_1786_;
}
else
{
lean_object* v_a_1787_; lean_object* v___x_1789_; uint8_t v_isShared_1790_; uint8_t v_isSharedCheck_1794_; 
lean_dec_ref(v_f_1762_);
lean_dec_ref(v_post_1749_);
lean_dec_ref(v_pre_1748_);
v_a_1787_ = lean_ctor_get(v___x_1783_, 0);
v_isSharedCheck_1794_ = !lean_is_exclusive(v___x_1783_);
if (v_isSharedCheck_1794_ == 0)
{
v___x_1789_ = v___x_1783_;
v_isShared_1790_ = v_isSharedCheck_1794_;
goto v_resetjp_1788_;
}
else
{
lean_inc(v_a_1787_);
lean_dec(v___x_1783_);
v___x_1789_ = lean_box(0);
v_isShared_1790_ = v_isSharedCheck_1794_;
goto v_resetjp_1788_;
}
v_resetjp_1788_:
{
lean_object* v___x_1792_; 
if (v_isShared_1790_ == 0)
{
v___x_1792_ = v___x_1789_;
goto v_reusejp_1791_;
}
else
{
lean_object* v_reuseFailAlloc_1793_; 
v_reuseFailAlloc_1793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1793_, 0, v_a_1787_);
v___x_1792_ = v_reuseFailAlloc_1793_;
goto v_reusejp_1791_;
}
v_reusejp_1791_:
{
return v___x_1792_;
}
}
}
}
else
{
lean_object* v_a_1795_; lean_object* v___x_1797_; uint8_t v_isShared_1798_; uint8_t v_isSharedCheck_1802_; 
lean_dec_ref(v_f_1762_);
lean_dec_ref(v___y_1761_);
lean_dec_ref(v_post_1749_);
lean_dec_ref(v_pre_1748_);
v_a_1795_ = lean_ctor_get(v___x_1779_, 0);
v_isSharedCheck_1802_ = !lean_is_exclusive(v___x_1779_);
if (v_isSharedCheck_1802_ == 0)
{
v___x_1797_ = v___x_1779_;
v_isShared_1798_ = v_isSharedCheck_1802_;
goto v_resetjp_1796_;
}
else
{
lean_inc(v_a_1795_);
lean_dec(v___x_1779_);
v___x_1797_ = lean_box(0);
v_isShared_1798_ = v_isSharedCheck_1802_;
goto v_resetjp_1796_;
}
v_resetjp_1796_:
{
lean_object* v___x_1800_; 
if (v_isShared_1798_ == 0)
{
v___x_1800_ = v___x_1797_;
goto v_reusejp_1799_;
}
else
{
lean_object* v_reuseFailAlloc_1801_; 
v_reuseFailAlloc_1801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1801_, 0, v_a_1795_);
v___x_1800_ = v_reuseFailAlloc_1801_;
goto v_reusejp_1799_;
}
v_reusejp_1799_:
{
return v___x_1800_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___boxed(lean_object* v_skipInstances_1880_, lean_object* v_pre_1881_, lean_object* v_post_1882_, lean_object* v_usedLetOnly_1883_, lean_object* v_skipConstInApp_1884_, lean_object* v___x_1885_, lean_object* v_e_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_){
_start:
{
uint8_t v_skipInstances_boxed_1893_; uint8_t v_usedLetOnly_boxed_1894_; uint8_t v_skipConstInApp_boxed_1895_; lean_object* v_res_1896_; 
v_skipInstances_boxed_1893_ = lean_unbox(v_skipInstances_1880_);
v_usedLetOnly_boxed_1894_ = lean_unbox(v_usedLetOnly_1883_);
v_skipConstInApp_boxed_1895_ = lean_unbox(v_skipConstInApp_1884_);
v_res_1896_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1(v_skipInstances_boxed_1893_, v_pre_1881_, v_post_1882_, v_usedLetOnly_boxed_1894_, v_skipConstInApp_boxed_1895_, v___x_1885_, v_e_1886_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_, v___y_1891_);
lean_dec(v___y_1891_);
lean_dec_ref(v___y_1890_);
lean_dec(v___y_1889_);
lean_dec_ref(v___y_1888_);
lean_dec(v___y_1887_);
return v_res_1896_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(lean_object* v_pre_1897_, lean_object* v_post_1898_, uint8_t v_usedLetOnly_1899_, uint8_t v_skipConstInApp_1900_, uint8_t v_skipInstances_1901_, lean_object* v_e_1902_, lean_object* v_a_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_){
_start:
{
lean_object* v___x_1909_; lean_object* v___x_1910_; 
lean_inc(v_a_1903_);
v___x_1909_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1909_, 0, lean_box(0));
lean_closure_set(v___x_1909_, 1, lean_box(0));
lean_closure_set(v___x_1909_, 2, v_a_1903_);
v___x_1910_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0(lean_box(0), v___x_1909_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_);
if (lean_obj_tag(v___x_1910_) == 0)
{
lean_object* v_a_1911_; lean_object* v___x_1913_; uint8_t v_isShared_1914_; uint8_t v_isSharedCheck_1945_; 
v_a_1911_ = lean_ctor_get(v___x_1910_, 0);
v_isSharedCheck_1945_ = !lean_is_exclusive(v___x_1910_);
if (v_isSharedCheck_1945_ == 0)
{
v___x_1913_ = v___x_1910_;
v_isShared_1914_ = v_isSharedCheck_1945_;
goto v_resetjp_1912_;
}
else
{
lean_inc(v_a_1911_);
lean_dec(v___x_1910_);
v___x_1913_ = lean_box(0);
v_isShared_1914_ = v_isSharedCheck_1945_;
goto v_resetjp_1912_;
}
v_resetjp_1912_:
{
lean_object* v___x_1915_; 
v___x_1915_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg(v_a_1911_, v_e_1902_);
lean_dec(v_a_1911_);
if (lean_obj_tag(v___x_1915_) == 0)
{
lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___f_1920_; lean_object* v___x_1921_; 
lean_del_object(v___x_1913_);
v___x_1916_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___closed__0));
v___x_1917_ = lean_box(v_skipInstances_1901_);
v___x_1918_ = lean_box(v_usedLetOnly_1899_);
v___x_1919_ = lean_box(v_skipConstInApp_1900_);
lean_inc_ref(v_e_1902_);
v___f_1920_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___boxed), 13, 7);
lean_closure_set(v___f_1920_, 0, v___x_1917_);
lean_closure_set(v___f_1920_, 1, v_pre_1897_);
lean_closure_set(v___f_1920_, 2, v_post_1898_);
lean_closure_set(v___f_1920_, 3, v___x_1918_);
lean_closure_set(v___f_1920_, 4, v___x_1919_);
lean_closure_set(v___f_1920_, 5, v___x_1916_);
lean_closure_set(v___f_1920_, 6, v_e_1902_);
v___x_1921_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg(v___f_1920_, v_a_1903_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_);
if (lean_obj_tag(v___x_1921_) == 0)
{
lean_object* v_a_1922_; lean_object* v___f_1923_; lean_object* v___x_1924_; 
v_a_1922_ = lean_ctor_get(v___x_1921_, 0);
lean_inc_n(v_a_1922_, 2);
lean_dec_ref_known(v___x_1921_, 1);
lean_inc(v_a_1903_);
v___f_1923_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__2___boxed), 4, 3);
lean_closure_set(v___f_1923_, 0, v_a_1903_);
lean_closure_set(v___f_1923_, 1, v_e_1902_);
lean_closure_set(v___f_1923_, 2, v_a_1922_);
v___x_1924_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__0(lean_box(0), v___f_1923_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_);
if (lean_obj_tag(v___x_1924_) == 0)
{
lean_object* v___x_1926_; uint8_t v_isShared_1927_; uint8_t v_isSharedCheck_1931_; 
v_isSharedCheck_1931_ = !lean_is_exclusive(v___x_1924_);
if (v_isSharedCheck_1931_ == 0)
{
lean_object* v_unused_1932_; 
v_unused_1932_ = lean_ctor_get(v___x_1924_, 0);
lean_dec(v_unused_1932_);
v___x_1926_ = v___x_1924_;
v_isShared_1927_ = v_isSharedCheck_1931_;
goto v_resetjp_1925_;
}
else
{
lean_dec(v___x_1924_);
v___x_1926_ = lean_box(0);
v_isShared_1927_ = v_isSharedCheck_1931_;
goto v_resetjp_1925_;
}
v_resetjp_1925_:
{
lean_object* v___x_1929_; 
if (v_isShared_1927_ == 0)
{
lean_ctor_set(v___x_1926_, 0, v_a_1922_);
v___x_1929_ = v___x_1926_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1930_; 
v_reuseFailAlloc_1930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1930_, 0, v_a_1922_);
v___x_1929_ = v_reuseFailAlloc_1930_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
return v___x_1929_;
}
}
}
else
{
lean_object* v_a_1933_; lean_object* v___x_1935_; uint8_t v_isShared_1936_; uint8_t v_isSharedCheck_1940_; 
lean_dec(v_a_1922_);
v_a_1933_ = lean_ctor_get(v___x_1924_, 0);
v_isSharedCheck_1940_ = !lean_is_exclusive(v___x_1924_);
if (v_isSharedCheck_1940_ == 0)
{
v___x_1935_ = v___x_1924_;
v_isShared_1936_ = v_isSharedCheck_1940_;
goto v_resetjp_1934_;
}
else
{
lean_inc(v_a_1933_);
lean_dec(v___x_1924_);
v___x_1935_ = lean_box(0);
v_isShared_1936_ = v_isSharedCheck_1940_;
goto v_resetjp_1934_;
}
v_resetjp_1934_:
{
lean_object* v___x_1938_; 
if (v_isShared_1936_ == 0)
{
v___x_1938_ = v___x_1935_;
goto v_reusejp_1937_;
}
else
{
lean_object* v_reuseFailAlloc_1939_; 
v_reuseFailAlloc_1939_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1939_, 0, v_a_1933_);
v___x_1938_ = v_reuseFailAlloc_1939_;
goto v_reusejp_1937_;
}
v_reusejp_1937_:
{
return v___x_1938_;
}
}
}
}
else
{
lean_dec_ref(v_e_1902_);
return v___x_1921_;
}
}
else
{
lean_object* v_val_1941_; lean_object* v___x_1943_; 
lean_dec_ref(v_e_1902_);
lean_dec_ref(v_post_1898_);
lean_dec_ref(v_pre_1897_);
v_val_1941_ = lean_ctor_get(v___x_1915_, 0);
lean_inc(v_val_1941_);
lean_dec_ref_known(v___x_1915_, 1);
if (v_isShared_1914_ == 0)
{
lean_ctor_set(v___x_1913_, 0, v_val_1941_);
v___x_1943_ = v___x_1913_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1944_; 
v_reuseFailAlloc_1944_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1944_, 0, v_val_1941_);
v___x_1943_ = v_reuseFailAlloc_1944_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
return v___x_1943_;
}
}
}
}
else
{
lean_object* v_a_1946_; lean_object* v___x_1948_; uint8_t v_isShared_1949_; uint8_t v_isSharedCheck_1953_; 
lean_dec_ref(v_e_1902_);
lean_dec_ref(v_post_1898_);
lean_dec_ref(v_pre_1897_);
v_a_1946_ = lean_ctor_get(v___x_1910_, 0);
v_isSharedCheck_1953_ = !lean_is_exclusive(v___x_1910_);
if (v_isSharedCheck_1953_ == 0)
{
v___x_1948_ = v___x_1910_;
v_isShared_1949_ = v_isSharedCheck_1953_;
goto v_resetjp_1947_;
}
else
{
lean_inc(v_a_1946_);
lean_dec(v___x_1910_);
v___x_1948_ = lean_box(0);
v_isShared_1949_ = v_isSharedCheck_1953_;
goto v_resetjp_1947_;
}
v_resetjp_1947_:
{
lean_object* v___x_1951_; 
if (v_isShared_1949_ == 0)
{
v___x_1951_ = v___x_1948_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1952_; 
v_reuseFailAlloc_1952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1952_, 0, v_a_1946_);
v___x_1951_ = v_reuseFailAlloc_1952_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
return v___x_1951_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13(lean_object* v_pre_1954_, lean_object* v_post_1955_, uint8_t v_usedLetOnly_1956_, uint8_t v_skipConstInApp_1957_, uint8_t v_skipInstances_1958_, lean_object* v_fvars_1959_, lean_object* v_e_1960_, lean_object* v_a_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_){
_start:
{
if (lean_obj_tag(v_e_1960_) == 7)
{
lean_object* v_binderName_1967_; lean_object* v_binderType_1968_; lean_object* v_body_1969_; uint8_t v_binderInfo_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___f_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; 
v_binderName_1967_ = lean_ctor_get(v_e_1960_, 0);
lean_inc(v_binderName_1967_);
v_binderType_1968_ = lean_ctor_get(v_e_1960_, 1);
lean_inc_ref(v_binderType_1968_);
v_body_1969_ = lean_ctor_get(v_e_1960_, 2);
lean_inc_ref(v_body_1969_);
v_binderInfo_1970_ = lean_ctor_get_uint8(v_e_1960_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1960_, 3);
v___x_1971_ = lean_box(v_usedLetOnly_1956_);
v___x_1972_ = lean_box(v_skipConstInApp_1957_);
v___x_1973_ = lean_box(v_skipInstances_1958_);
lean_inc_ref(v_post_1955_);
lean_inc_ref(v_pre_1954_);
lean_inc_ref(v_fvars_1959_);
v___f_1974_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___lam__0___boxed), 14, 7);
lean_closure_set(v___f_1974_, 0, v_fvars_1959_);
lean_closure_set(v___f_1974_, 1, v_pre_1954_);
lean_closure_set(v___f_1974_, 2, v_post_1955_);
lean_closure_set(v___f_1974_, 3, v___x_1971_);
lean_closure_set(v___f_1974_, 4, v___x_1972_);
lean_closure_set(v___f_1974_, 5, v___x_1973_);
lean_closure_set(v___f_1974_, 6, v_body_1969_);
v___x_1975_ = lean_expr_instantiate_rev(v_binderType_1968_, v_fvars_1959_);
lean_dec_ref(v_fvars_1959_);
lean_dec_ref(v_binderType_1968_);
v___x_1976_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1954_, v_post_1955_, v_usedLetOnly_1956_, v_skipConstInApp_1957_, v_skipInstances_1958_, v___x_1975_, v_a_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_);
if (lean_obj_tag(v___x_1976_) == 0)
{
lean_object* v_a_1977_; uint8_t v___x_1978_; lean_object* v___x_1979_; 
v_a_1977_ = lean_ctor_get(v___x_1976_, 0);
lean_inc(v_a_1977_);
lean_dec_ref_known(v___x_1976_, 1);
v___x_1978_ = 0;
v___x_1979_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(v_binderName_1967_, v_binderInfo_1970_, v_a_1977_, v___f_1974_, v___x_1978_, v_a_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_);
return v___x_1979_;
}
else
{
lean_dec_ref(v___f_1974_);
lean_dec(v_binderName_1967_);
return v___x_1976_;
}
}
else
{
lean_object* v___x_1980_; lean_object* v___x_1981_; 
v___x_1980_ = lean_expr_instantiate_rev(v_e_1960_, v_fvars_1959_);
lean_dec_ref(v_e_1960_);
lean_inc_ref(v_post_1955_);
lean_inc_ref(v_pre_1954_);
v___x_1981_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_1954_, v_post_1955_, v_usedLetOnly_1956_, v_skipConstInApp_1957_, v_skipInstances_1958_, v___x_1980_, v_a_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_);
if (lean_obj_tag(v___x_1981_) == 0)
{
lean_object* v_a_1982_; uint8_t v___x_1983_; uint8_t v___x_1984_; uint8_t v___x_1985_; lean_object* v___x_1986_; 
v_a_1982_ = lean_ctor_get(v___x_1981_, 0);
lean_inc(v_a_1982_);
lean_dec_ref_known(v___x_1981_, 1);
v___x_1983_ = 0;
v___x_1984_ = 1;
v___x_1985_ = 1;
v___x_1986_ = l_Lean_Meta_mkForallFVars(v_fvars_1959_, v_a_1982_, v___x_1983_, v_usedLetOnly_1956_, v___x_1984_, v___x_1985_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_);
lean_dec_ref(v_fvars_1959_);
if (lean_obj_tag(v___x_1986_) == 0)
{
lean_object* v_a_1987_; lean_object* v___x_1988_; 
v_a_1987_ = lean_ctor_get(v___x_1986_, 0);
lean_inc(v_a_1987_);
lean_dec_ref_known(v___x_1986_, 1);
v___x_1988_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_1954_, v_post_1955_, v_usedLetOnly_1956_, v_skipConstInApp_1957_, v_skipInstances_1958_, v_a_1987_, v_a_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_);
return v___x_1988_;
}
else
{
lean_dec_ref(v_post_1955_);
lean_dec_ref(v_pre_1954_);
return v___x_1986_;
}
}
else
{
lean_dec_ref(v_fvars_1959_);
lean_dec_ref(v_post_1955_);
lean_dec_ref(v_pre_1954_);
return v___x_1981_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___lam__0(lean_object* v_fvars_1989_, lean_object* v_pre_1990_, lean_object* v_post_1991_, uint8_t v_usedLetOnly_1992_, uint8_t v_skipConstInApp_1993_, uint8_t v_skipInstances_1994_, lean_object* v_body_1995_, lean_object* v_x_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_){
_start:
{
lean_object* v___x_2003_; lean_object* v___x_2004_; 
v___x_2003_ = lean_array_push(v_fvars_1989_, v_x_1996_);
v___x_2004_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13(v_pre_1990_, v_post_1991_, v_usedLetOnly_1992_, v_skipConstInApp_1993_, v_skipInstances_1994_, v___x_2003_, v_body_1995_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_);
return v___x_2004_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11___boxed(lean_object* v_pre_2005_, lean_object* v_post_2006_, lean_object* v_usedLetOnly_2007_, lean_object* v_skipConstInApp_2008_, lean_object* v_skipInstances_2009_, lean_object* v_e_2010_, lean_object* v_a_2011_, lean_object* v___y_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_){
_start:
{
uint8_t v_usedLetOnly_boxed_2017_; uint8_t v_skipConstInApp_boxed_2018_; uint8_t v_skipInstances_boxed_2019_; lean_object* v_res_2020_; 
v_usedLetOnly_boxed_2017_ = lean_unbox(v_usedLetOnly_2007_);
v_skipConstInApp_boxed_2018_ = lean_unbox(v_skipConstInApp_2008_);
v_skipInstances_boxed_2019_ = lean_unbox(v_skipInstances_2009_);
v_res_2020_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__11(v_pre_2005_, v_post_2006_, v_usedLetOnly_boxed_2017_, v_skipConstInApp_boxed_2018_, v_skipInstances_boxed_2019_, v_e_2010_, v_a_2011_, v___y_2012_, v___y_2013_, v___y_2014_, v___y_2015_);
lean_dec(v___y_2015_);
lean_dec_ref(v___y_2014_);
lean_dec(v___y_2013_);
lean_dec_ref(v___y_2012_);
lean_dec(v_a_2011_);
return v_res_2020_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__10___boxed(lean_object* v_pre_2021_, lean_object* v_post_2022_, lean_object* v_usedLetOnly_2023_, lean_object* v_skipConstInApp_2024_, lean_object* v_skipInstances_2025_, lean_object* v_sz_2026_, lean_object* v_i_2027_, lean_object* v_bs_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_){
_start:
{
uint8_t v_usedLetOnly_boxed_2035_; uint8_t v_skipConstInApp_boxed_2036_; uint8_t v_skipInstances_boxed_2037_; size_t v_sz_boxed_2038_; size_t v_i_boxed_2039_; lean_object* v_res_2040_; 
v_usedLetOnly_boxed_2035_ = lean_unbox(v_usedLetOnly_2023_);
v_skipConstInApp_boxed_2036_ = lean_unbox(v_skipConstInApp_2024_);
v_skipInstances_boxed_2037_ = lean_unbox(v_skipInstances_2025_);
v_sz_boxed_2038_ = lean_unbox_usize(v_sz_2026_);
lean_dec(v_sz_2026_);
v_i_boxed_2039_ = lean_unbox_usize(v_i_2027_);
lean_dec(v_i_2027_);
v_res_2040_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__10(v_pre_2021_, v_post_2022_, v_usedLetOnly_boxed_2035_, v_skipConstInApp_boxed_2036_, v_skipInstances_boxed_2037_, v_sz_boxed_2038_, v_i_boxed_2039_, v_bs_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_);
lean_dec(v___y_2033_);
lean_dec_ref(v___y_2032_);
lean_dec(v___y_2031_);
lean_dec_ref(v___y_2030_);
lean_dec(v___y_2029_);
return v_res_2040_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___boxed(lean_object* v_pre_2041_, lean_object* v_post_2042_, lean_object* v_usedLetOnly_2043_, lean_object* v_skipConstInApp_2044_, lean_object* v_skipInstances_2045_, lean_object* v_e_2046_, lean_object* v_a_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_){
_start:
{
uint8_t v_usedLetOnly_boxed_2053_; uint8_t v_skipConstInApp_boxed_2054_; uint8_t v_skipInstances_boxed_2055_; lean_object* v_res_2056_; 
v_usedLetOnly_boxed_2053_ = lean_unbox(v_usedLetOnly_2043_);
v_skipConstInApp_boxed_2054_ = lean_unbox(v_skipConstInApp_2044_);
v_skipInstances_boxed_2055_ = lean_unbox(v_skipInstances_2045_);
v_res_2056_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_2041_, v_post_2042_, v_usedLetOnly_boxed_2053_, v_skipConstInApp_boxed_2054_, v_skipInstances_boxed_2055_, v_e_2046_, v_a_2047_, v___y_2048_, v___y_2049_, v___y_2050_, v___y_2051_);
lean_dec(v___y_2051_);
lean_dec_ref(v___y_2050_);
lean_dec(v___y_2049_);
lean_dec_ref(v___y_2048_);
lean_dec(v_a_2047_);
return v_res_2056_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13___boxed(lean_object* v_pre_2057_, lean_object* v_post_2058_, lean_object* v_usedLetOnly_2059_, lean_object* v_skipConstInApp_2060_, lean_object* v_skipInstances_2061_, lean_object* v_fvars_2062_, lean_object* v_e_2063_, lean_object* v_a_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_){
_start:
{
uint8_t v_usedLetOnly_boxed_2070_; uint8_t v_skipConstInApp_boxed_2071_; uint8_t v_skipInstances_boxed_2072_; lean_object* v_res_2073_; 
v_usedLetOnly_boxed_2070_ = lean_unbox(v_usedLetOnly_2059_);
v_skipConstInApp_boxed_2071_ = lean_unbox(v_skipConstInApp_2060_);
v_skipInstances_boxed_2072_ = lean_unbox(v_skipInstances_2061_);
v_res_2073_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13(v_pre_2057_, v_post_2058_, v_usedLetOnly_boxed_2070_, v_skipConstInApp_boxed_2071_, v_skipInstances_boxed_2072_, v_fvars_2062_, v_e_2063_, v_a_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_);
lean_dec(v___y_2068_);
lean_dec_ref(v___y_2067_);
lean_dec(v___y_2066_);
lean_dec_ref(v___y_2065_);
lean_dec(v_a_2064_);
return v_res_2073_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14___boxed(lean_object* v_pre_2074_, lean_object* v_post_2075_, lean_object* v_usedLetOnly_2076_, lean_object* v_skipConstInApp_2077_, lean_object* v_skipInstances_2078_, lean_object* v_fvars_2079_, lean_object* v_e_2080_, lean_object* v_a_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_){
_start:
{
uint8_t v_usedLetOnly_boxed_2087_; uint8_t v_skipConstInApp_boxed_2088_; uint8_t v_skipInstances_boxed_2089_; lean_object* v_res_2090_; 
v_usedLetOnly_boxed_2087_ = lean_unbox(v_usedLetOnly_2076_);
v_skipConstInApp_boxed_2088_ = lean_unbox(v_skipConstInApp_2077_);
v_skipInstances_boxed_2089_ = lean_unbox(v_skipInstances_2078_);
v_res_2090_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__14(v_pre_2074_, v_post_2075_, v_usedLetOnly_boxed_2087_, v_skipConstInApp_boxed_2088_, v_skipInstances_boxed_2089_, v_fvars_2079_, v_e_2080_, v_a_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_);
lean_dec(v___y_2085_);
lean_dec_ref(v___y_2084_);
lean_dec(v___y_2083_);
lean_dec_ref(v___y_2082_);
lean_dec(v_a_2081_);
return v_res_2090_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15___boxed(lean_object* v_pre_2091_, lean_object* v_post_2092_, lean_object* v_usedLetOnly_2093_, lean_object* v_skipConstInApp_2094_, lean_object* v_skipInstances_2095_, lean_object* v_fvars_2096_, lean_object* v_e_2097_, lean_object* v_a_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_){
_start:
{
uint8_t v_usedLetOnly_boxed_2104_; uint8_t v_skipConstInApp_boxed_2105_; uint8_t v_skipInstances_boxed_2106_; lean_object* v_res_2107_; 
v_usedLetOnly_boxed_2104_ = lean_unbox(v_usedLetOnly_2093_);
v_skipConstInApp_boxed_2105_ = lean_unbox(v_skipConstInApp_2094_);
v_skipInstances_boxed_2106_ = lean_unbox(v_skipInstances_2095_);
v_res_2107_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15(v_pre_2091_, v_post_2092_, v_usedLetOnly_boxed_2104_, v_skipConstInApp_boxed_2105_, v_skipInstances_boxed_2106_, v_fvars_2096_, v_e_2097_, v_a_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_);
lean_dec(v___y_2102_);
lean_dec_ref(v___y_2101_);
lean_dec(v___y_2100_);
lean_dec_ref(v___y_2099_);
lean_dec(v_a_2098_);
return v_res_2107_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg___boxed(lean_object* v_upperBound_2108_, lean_object* v___x_2109_, lean_object* v_pre_2110_, lean_object* v_post_2111_, lean_object* v_usedLetOnly_2112_, lean_object* v_skipConstInApp_2113_, lean_object* v_skipInstances_2114_, lean_object* v_a_2115_, lean_object* v_b_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_){
_start:
{
uint8_t v_usedLetOnly_boxed_2123_; uint8_t v_skipConstInApp_boxed_2124_; uint8_t v_skipInstances_boxed_2125_; lean_object* v_res_2126_; 
v_usedLetOnly_boxed_2123_ = lean_unbox(v_usedLetOnly_2112_);
v_skipConstInApp_boxed_2124_ = lean_unbox(v_skipConstInApp_2113_);
v_skipInstances_boxed_2125_ = lean_unbox(v_skipInstances_2114_);
v_res_2126_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg(v_upperBound_2108_, v___x_2109_, v_pre_2110_, v_post_2111_, v_usedLetOnly_boxed_2123_, v_skipConstInApp_boxed_2124_, v_skipInstances_boxed_2125_, v_a_2115_, v_b_2116_, v___y_2117_, v___y_2118_, v___y_2119_, v___y_2120_, v___y_2121_);
lean_dec(v___y_2121_);
lean_dec_ref(v___y_2120_);
lean_dec(v___y_2119_);
lean_dec_ref(v___y_2118_);
lean_dec(v___y_2117_);
lean_dec_ref(v___x_2109_);
lean_dec(v_upperBound_2108_);
return v_res_2126_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___closed__0(void){
_start:
{
lean_object* v___x_2127_; lean_object* v___x_2128_; 
v___x_2127_ = lean_obj_once(&l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2, &l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2_once, _init_l_Lean_exprDependsOn___at___00Lean_Elab_getParamRevDeps_spec__0___redArg___closed__2);
v___x_2128_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_2128_, 0, lean_box(0));
lean_closure_set(v___x_2128_, 1, lean_box(0));
lean_closure_set(v___x_2128_, 2, v___x_2127_);
return v___x_2128_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7(lean_object* v_input_2129_, lean_object* v_pre_2130_, lean_object* v_post_2131_, uint8_t v_usedLetOnly_2132_, uint8_t v_skipConstInApp_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_){
_start:
{
uint8_t v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v_a_2142_; lean_object* v___x_2143_; 
v___x_2139_ = 0;
v___x_2140_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___closed__0, &l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___closed__0_once, _init_l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___closed__0);
v___x_2141_ = l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0(lean_box(0), v___x_2140_, v___y_2134_, v___y_2135_, v___y_2136_, v___y_2137_);
v_a_2142_ = lean_ctor_get(v___x_2141_, 0);
lean_inc(v_a_2142_);
lean_dec_ref(v___x_2141_);
v___x_2143_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8(v_pre_2130_, v_post_2131_, v_usedLetOnly_2132_, v_skipConstInApp_2133_, v___x_2139_, v_input_2129_, v_a_2142_, v___y_2134_, v___y_2135_, v___y_2136_, v___y_2137_);
if (lean_obj_tag(v___x_2143_) == 0)
{
lean_object* v_a_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2148_; uint8_t v_isShared_2149_; uint8_t v_isSharedCheck_2153_; 
v_a_2144_ = lean_ctor_get(v___x_2143_, 0);
lean_inc(v_a_2144_);
lean_dec_ref_known(v___x_2143_, 1);
v___x_2145_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2145_, 0, lean_box(0));
lean_closure_set(v___x_2145_, 1, lean_box(0));
lean_closure_set(v___x_2145_, 2, v_a_2142_);
v___x_2146_ = l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___lam__0(lean_box(0), v___x_2145_, v___y_2134_, v___y_2135_, v___y_2136_, v___y_2137_);
v_isSharedCheck_2153_ = !lean_is_exclusive(v___x_2146_);
if (v_isSharedCheck_2153_ == 0)
{
lean_object* v_unused_2154_; 
v_unused_2154_ = lean_ctor_get(v___x_2146_, 0);
lean_dec(v_unused_2154_);
v___x_2148_ = v___x_2146_;
v_isShared_2149_ = v_isSharedCheck_2153_;
goto v_resetjp_2147_;
}
else
{
lean_dec(v___x_2146_);
v___x_2148_ = lean_box(0);
v_isShared_2149_ = v_isSharedCheck_2153_;
goto v_resetjp_2147_;
}
v_resetjp_2147_:
{
lean_object* v___x_2151_; 
if (v_isShared_2149_ == 0)
{
lean_ctor_set(v___x_2148_, 0, v_a_2144_);
v___x_2151_ = v___x_2148_;
goto v_reusejp_2150_;
}
else
{
lean_object* v_reuseFailAlloc_2152_; 
v_reuseFailAlloc_2152_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2152_, 0, v_a_2144_);
v___x_2151_ = v_reuseFailAlloc_2152_;
goto v_reusejp_2150_;
}
v_reusejp_2150_:
{
return v___x_2151_;
}
}
}
else
{
lean_dec(v_a_2142_);
return v___x_2143_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7___boxed(lean_object* v_input_2155_, lean_object* v_pre_2156_, lean_object* v_post_2157_, lean_object* v_usedLetOnly_2158_, lean_object* v_skipConstInApp_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_){
_start:
{
uint8_t v_usedLetOnly_boxed_2165_; uint8_t v_skipConstInApp_boxed_2166_; lean_object* v_res_2167_; 
v_usedLetOnly_boxed_2165_ = lean_unbox(v_usedLetOnly_2158_);
v_skipConstInApp_boxed_2166_ = lean_unbox(v_skipConstInApp_2159_);
v_res_2167_ = l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7(v_input_2155_, v_pre_2156_, v_post_2157_, v_usedLetOnly_boxed_2165_, v_skipConstInApp_boxed_2166_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_);
lean_dec(v___y_2163_);
lean_dec_ref(v___y_2162_);
lean_dec(v___y_2161_);
lean_dec_ref(v___y_2160_);
return v_res_2167_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Elab_getFixedParamsInfo_spec__3(lean_object* v___x_2168_, lean_object* v_as_2169_, lean_object* v_j_2170_){
_start:
{
lean_object* v___x_2171_; uint8_t v___x_2172_; 
v___x_2171_ = lean_array_get_size(v_as_2169_);
v___x_2172_ = lean_nat_dec_lt(v_j_2170_, v___x_2171_);
if (v___x_2172_ == 0)
{
lean_object* v___x_2173_; 
lean_dec(v_j_2170_);
v___x_2173_ = lean_box(0);
return v___x_2173_;
}
else
{
lean_object* v___x_2174_; lean_object* v_declName_2175_; uint8_t v___x_2176_; 
v___x_2174_ = lean_array_fget_borrowed(v_as_2169_, v_j_2170_);
v_declName_2175_ = lean_ctor_get(v___x_2174_, 3);
v___x_2176_ = lean_name_eq(v_declName_2175_, v___x_2168_);
if (v___x_2176_ == 0)
{
lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___x_2177_ = lean_unsigned_to_nat(1u);
v___x_2178_ = lean_nat_add(v_j_2170_, v___x_2177_);
lean_dec(v_j_2170_);
v_j_2170_ = v___x_2178_;
goto _start;
}
else
{
lean_object* v___x_2180_; 
v___x_2180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2180_, 0, v_j_2170_);
return v___x_2180_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00Lean_Elab_getFixedParamsInfo_spec__3___boxed(lean_object* v___x_2181_, lean_object* v_as_2182_, lean_object* v_j_2183_){
_start:
{
lean_object* v_res_2184_; 
v_res_2184_ = l_Array_findIdx_x3f_loop___at___00Lean_Elab_getFixedParamsInfo_spec__3(v___x_2181_, v_as_2182_, v_j_2183_);
lean_dec_ref(v_as_2182_);
lean_dec(v___x_2181_);
return v_res_2184_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2_spec__2(lean_object* v_msgData_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_){
_start:
{
lean_object* v___x_2191_; lean_object* v_env_2192_; uint8_t v___x_2193_; lean_object* v_env_2194_; lean_object* v___x_2195_; lean_object* v_toCold_2196_; lean_object* v_mctx_2197_; lean_object* v_lctx_2198_; lean_object* v_options_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; 
v___x_2191_ = lean_st_ref_get(v___y_2189_);
v_env_2192_ = lean_ctor_get(v___x_2191_, 0);
lean_inc_ref(v_env_2192_);
lean_dec(v___x_2191_);
v___x_2193_ = 0;
v_env_2194_ = l_Lean_Environment_setRecordingDeps(v_env_2192_, v___x_2193_);
v___x_2195_ = lean_st_ref_get(v___y_2187_);
v_toCold_2196_ = lean_ctor_get(v___y_2188_, 0);
v_mctx_2197_ = lean_ctor_get(v___x_2195_, 0);
lean_inc_ref(v_mctx_2197_);
lean_dec(v___x_2195_);
v_lctx_2198_ = lean_ctor_get(v___y_2186_, 2);
v_options_2199_ = lean_ctor_get(v_toCold_2196_, 2);
lean_inc_ref(v_options_2199_);
lean_inc_ref(v_lctx_2198_);
v___x_2200_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2200_, 0, v_env_2194_);
lean_ctor_set(v___x_2200_, 1, v_mctx_2197_);
lean_ctor_set(v___x_2200_, 2, v_lctx_2198_);
lean_ctor_set(v___x_2200_, 3, v_options_2199_);
v___x_2201_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2201_, 0, v___x_2200_);
lean_ctor_set(v___x_2201_, 1, v_msgData_2185_);
v___x_2202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2202_, 0, v___x_2201_);
return v___x_2202_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2_spec__2___boxed(lean_object* v_msgData_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_, lean_object* v___y_2208_){
_start:
{
lean_object* v_res_2209_; 
v_res_2209_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2_spec__2(v_msgData_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_);
lean_dec(v___y_2207_);
lean_dec_ref(v___y_2206_);
lean_dec(v___y_2205_);
lean_dec_ref(v___y_2204_);
return v_res_2209_;
}
}
static double _init_l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__0(void){
_start:
{
lean_object* v___x_2210_; double v___x_2211_; 
v___x_2210_ = lean_unsigned_to_nat(0u);
v___x_2211_ = lean_float_of_nat(v___x_2210_);
return v___x_2211_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(lean_object* v_cls_2215_, lean_object* v_msg_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_){
_start:
{
lean_object* v_ref_2222_; lean_object* v___x_2223_; lean_object* v_a_2224_; lean_object* v___x_2226_; uint8_t v_isShared_2227_; uint8_t v_isSharedCheck_2269_; 
v_ref_2222_ = lean_ctor_get(v___y_2219_, 2);
v___x_2223_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2_spec__2(v_msg_2216_, v___y_2217_, v___y_2218_, v___y_2219_, v___y_2220_);
v_a_2224_ = lean_ctor_get(v___x_2223_, 0);
v_isSharedCheck_2269_ = !lean_is_exclusive(v___x_2223_);
if (v_isSharedCheck_2269_ == 0)
{
v___x_2226_ = v___x_2223_;
v_isShared_2227_ = v_isSharedCheck_2269_;
goto v_resetjp_2225_;
}
else
{
lean_inc(v_a_2224_);
lean_dec(v___x_2223_);
v___x_2226_ = lean_box(0);
v_isShared_2227_ = v_isSharedCheck_2269_;
goto v_resetjp_2225_;
}
v_resetjp_2225_:
{
lean_object* v___x_2228_; lean_object* v_traceState_2229_; lean_object* v_env_2230_; lean_object* v_nextMacroScope_2231_; lean_object* v_ngen_2232_; lean_object* v_auxDeclNGen_2233_; lean_object* v_cache_2234_; lean_object* v_recordedDeps_2235_; lean_object* v_messages_2236_; lean_object* v_infoState_2237_; lean_object* v_snapshotTasks_2238_; lean_object* v___x_2240_; uint8_t v_isShared_2241_; uint8_t v_isSharedCheck_2268_; 
v___x_2228_ = lean_st_ref_take(v___y_2220_);
v_traceState_2229_ = lean_ctor_get(v___x_2228_, 4);
v_env_2230_ = lean_ctor_get(v___x_2228_, 0);
v_nextMacroScope_2231_ = lean_ctor_get(v___x_2228_, 1);
v_ngen_2232_ = lean_ctor_get(v___x_2228_, 2);
v_auxDeclNGen_2233_ = lean_ctor_get(v___x_2228_, 3);
v_cache_2234_ = lean_ctor_get(v___x_2228_, 5);
v_recordedDeps_2235_ = lean_ctor_get(v___x_2228_, 6);
v_messages_2236_ = lean_ctor_get(v___x_2228_, 7);
v_infoState_2237_ = lean_ctor_get(v___x_2228_, 8);
v_snapshotTasks_2238_ = lean_ctor_get(v___x_2228_, 9);
v_isSharedCheck_2268_ = !lean_is_exclusive(v___x_2228_);
if (v_isSharedCheck_2268_ == 0)
{
v___x_2240_ = v___x_2228_;
v_isShared_2241_ = v_isSharedCheck_2268_;
goto v_resetjp_2239_;
}
else
{
lean_inc(v_snapshotTasks_2238_);
lean_inc(v_infoState_2237_);
lean_inc(v_messages_2236_);
lean_inc(v_recordedDeps_2235_);
lean_inc(v_cache_2234_);
lean_inc(v_traceState_2229_);
lean_inc(v_auxDeclNGen_2233_);
lean_inc(v_ngen_2232_);
lean_inc(v_nextMacroScope_2231_);
lean_inc(v_env_2230_);
lean_dec(v___x_2228_);
v___x_2240_ = lean_box(0);
v_isShared_2241_ = v_isSharedCheck_2268_;
goto v_resetjp_2239_;
}
v_resetjp_2239_:
{
uint64_t v_tid_2242_; lean_object* v_traces_2243_; lean_object* v___x_2245_; uint8_t v_isShared_2246_; uint8_t v_isSharedCheck_2267_; 
v_tid_2242_ = lean_ctor_get_uint64(v_traceState_2229_, sizeof(void*)*1);
v_traces_2243_ = lean_ctor_get(v_traceState_2229_, 0);
v_isSharedCheck_2267_ = !lean_is_exclusive(v_traceState_2229_);
if (v_isSharedCheck_2267_ == 0)
{
v___x_2245_ = v_traceState_2229_;
v_isShared_2246_ = v_isSharedCheck_2267_;
goto v_resetjp_2244_;
}
else
{
lean_inc(v_traces_2243_);
lean_dec(v_traceState_2229_);
v___x_2245_ = lean_box(0);
v_isShared_2246_ = v_isSharedCheck_2267_;
goto v_resetjp_2244_;
}
v_resetjp_2244_:
{
lean_object* v___x_2247_; lean_object* v___x_2248_; double v___x_2249_; uint8_t v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2258_; 
v___x_2247_ = lean_box(0);
v___x_2248_ = lean_box(0);
v___x_2249_ = lean_float_once(&l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__0, &l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__0_once, _init_l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__0);
v___x_2250_ = 0;
v___x_2251_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__1));
v___x_2252_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2252_, 0, v_cls_2215_);
lean_ctor_set(v___x_2252_, 1, v___x_2248_);
lean_ctor_set(v___x_2252_, 2, v___x_2251_);
lean_ctor_set_float(v___x_2252_, sizeof(void*)*3, v___x_2249_);
lean_ctor_set_float(v___x_2252_, sizeof(void*)*3 + 8, v___x_2249_);
lean_ctor_set_uint8(v___x_2252_, sizeof(void*)*3 + 16, v___x_2250_);
v___x_2253_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___closed__2));
v___x_2254_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_2254_, 0, v___x_2252_);
lean_ctor_set(v___x_2254_, 1, v_a_2224_);
lean_ctor_set(v___x_2254_, 2, v___x_2253_);
lean_inc(v_ref_2222_);
v___x_2255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2255_, 0, v_ref_2222_);
lean_ctor_set(v___x_2255_, 1, v___x_2254_);
v___x_2256_ = l_Lean_PersistentArray_push___redArg(v_traces_2243_, v___x_2255_);
if (v_isShared_2246_ == 0)
{
lean_ctor_set(v___x_2245_, 0, v___x_2256_);
v___x_2258_ = v___x_2245_;
goto v_reusejp_2257_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v___x_2256_);
lean_ctor_set_uint64(v_reuseFailAlloc_2266_, sizeof(void*)*1, v_tid_2242_);
v___x_2258_ = v_reuseFailAlloc_2266_;
goto v_reusejp_2257_;
}
v_reusejp_2257_:
{
lean_object* v___x_2260_; 
if (v_isShared_2241_ == 0)
{
lean_ctor_set(v___x_2240_, 4, v___x_2258_);
v___x_2260_ = v___x_2240_;
goto v_reusejp_2259_;
}
else
{
lean_object* v_reuseFailAlloc_2265_; 
v_reuseFailAlloc_2265_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2265_, 0, v_env_2230_);
lean_ctor_set(v_reuseFailAlloc_2265_, 1, v_nextMacroScope_2231_);
lean_ctor_set(v_reuseFailAlloc_2265_, 2, v_ngen_2232_);
lean_ctor_set(v_reuseFailAlloc_2265_, 3, v_auxDeclNGen_2233_);
lean_ctor_set(v_reuseFailAlloc_2265_, 4, v___x_2258_);
lean_ctor_set(v_reuseFailAlloc_2265_, 5, v_cache_2234_);
lean_ctor_set(v_reuseFailAlloc_2265_, 6, v_recordedDeps_2235_);
lean_ctor_set(v_reuseFailAlloc_2265_, 7, v_messages_2236_);
lean_ctor_set(v_reuseFailAlloc_2265_, 8, v_infoState_2237_);
lean_ctor_set(v_reuseFailAlloc_2265_, 9, v_snapshotTasks_2238_);
v___x_2260_ = v_reuseFailAlloc_2265_;
goto v_reusejp_2259_;
}
v_reusejp_2259_:
{
lean_object* v___x_2261_; lean_object* v___x_2263_; 
v___x_2261_ = lean_st_ref_put(v___y_2220_, v___x_2260_);
if (v_isShared_2227_ == 0)
{
lean_ctor_set(v___x_2226_, 0, v___x_2247_);
v___x_2263_ = v___x_2226_;
goto v_reusejp_2262_;
}
else
{
lean_object* v_reuseFailAlloc_2264_; 
v_reuseFailAlloc_2264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2264_, 0, v___x_2247_);
v___x_2263_ = v_reuseFailAlloc_2264_;
goto v_reusejp_2262_;
}
v_reusejp_2262_:
{
return v___x_2263_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2___boxed(lean_object* v_cls_2270_, lean_object* v_msg_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_){
_start:
{
lean_object* v_res_2277_; 
v_res_2277_ = l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(v_cls_2270_, v_msg_2271_, v___y_2272_, v___y_2273_, v___y_2274_, v___y_2275_);
lean_dec(v___y_2275_);
lean_dec_ref(v___y_2274_);
lean_dec(v___y_2273_);
lean_dec_ref(v___y_2272_);
return v_res_2277_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0(lean_object* v_val_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_){
_start:
{
lean_object* v___x_2284_; lean_object* v___x_2285_; 
v___x_2284_ = lean_st_ref_get(v_val_2278_);
v___x_2285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2285_, 0, v___x_2284_);
return v___x_2285_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0___boxed(lean_object* v_val_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_){
_start:
{
lean_object* v_res_2292_; 
v_res_2292_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0(v_val_2286_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_);
lean_dec(v___y_2290_);
lean_dec_ref(v___y_2289_);
lean_dec(v___y_2288_);
lean_dec_ref(v___y_2287_);
lean_dec(v_val_2286_);
return v_res_2292_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(lean_object* v_val_2293_, lean_object* v_val_2294_, lean_object* v_a_2295_, lean_object* v___x_2296_, lean_object* v_____r_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_){
_start:
{
lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; 
v___x_2303_ = lean_st_ref_take(v_val_2293_);
v___x_2304_ = l_Lean_Elab_FixedParams_Info_setVarying(v_val_2294_, v_a_2295_, v___x_2303_);
v___x_2305_ = lean_st_ref_put(v_val_2293_, v___x_2304_);
v___x_2306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2306_, 0, v___x_2296_);
v___x_2307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2307_, 0, v___x_2306_);
return v___x_2307_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1___boxed(lean_object* v_val_2308_, lean_object* v_val_2309_, lean_object* v_a_2310_, lean_object* v___x_2311_, lean_object* v_____r_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_){
_start:
{
lean_object* v_res_2318_; 
v_res_2318_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2308_, v_val_2309_, v_a_2310_, v___x_2311_, v_____r_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_);
lean_dec(v___y_2316_);
lean_dec_ref(v___y_2315_);
lean_dec(v___y_2314_);
lean_dec_ref(v___y_2313_);
lean_dec(v_val_2309_);
lean_dec(v_val_2308_);
return v_res_2318_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg(lean_object* v_val_2319_, lean_object* v_val_2320_, lean_object* v_next_2321_, lean_object* v_next_2322_, lean_object* v___x_2323_, lean_object* v___x_2324_, lean_object* v_upperBound_2325_, lean_object* v_params_2326_, lean_object* v___x_2327_, lean_object* v_a_2328_, uint8_t v_b_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_){
_start:
{
uint8_t v_a_2336_; uint8_t v___x_2340_; 
v___x_2340_ = lean_nat_dec_lt(v_a_2328_, v_upperBound_2325_);
if (v___x_2340_ == 0)
{
lean_object* v___x_2341_; lean_object* v___x_2342_; 
lean_dec(v_a_2328_);
lean_dec_ref(v___x_2327_);
lean_dec(v_next_2321_);
v___x_2341_ = lean_box(v_b_2329_);
v___x_2342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2342_, 0, v___x_2341_);
return v___x_2342_;
}
else
{
uint8_t v___x_2343_; lean_object* v___y_2345_; lean_object* v___x_2359_; uint8_t v___x_2360_; 
v___x_2343_ = lean_nat_dec_eq(v___x_2323_, v___x_2324_);
v___x_2359_ = lean_st_ref_get(v_val_2319_);
v___x_2360_ = l_Lean_Elab_FixedParams_Info_mayBeFixed(v_next_2322_, v_a_2328_, v___x_2359_);
lean_dec(v___x_2359_);
if (v___x_2360_ == 0)
{
v_a_2336_ = v_b_2329_;
goto v___jp_2335_;
}
else
{
lean_object* v___x_2361_; uint8_t v_foApprox_2362_; uint8_t v_ctxApprox_2363_; uint8_t v_quasiPatternApprox_2364_; uint8_t v_constApprox_2365_; uint8_t v_isDefEqStuckEx_2366_; uint8_t v_unificationHints_2367_; uint8_t v_assignSyntheticOpaque_2368_; uint8_t v_offsetCnstrs_2369_; uint8_t v_transparency_2370_; uint8_t v_etaStruct_2371_; uint8_t v_univApprox_2372_; uint8_t v_iota_2373_; uint8_t v_beta_2374_; uint8_t v_proj_2375_; uint8_t v_zeta_2376_; uint8_t v_zetaDelta_2377_; uint8_t v_zetaUnused_2378_; uint8_t v_zetaHave_2379_; uint8_t v_canUnfoldPredicateConfig_2380_; uint8_t v_stringLitToCtor_2381_; lean_object* v___x_2383_; uint8_t v_isShared_2384_; uint8_t v_isSharedCheck_2411_; 
v___x_2361_ = l_Lean_Meta_Context_config(v___y_2330_);
v_foApprox_2362_ = lean_ctor_get_uint8(v___x_2361_, 0);
v_ctxApprox_2363_ = lean_ctor_get_uint8(v___x_2361_, 1);
v_quasiPatternApprox_2364_ = lean_ctor_get_uint8(v___x_2361_, 2);
v_constApprox_2365_ = lean_ctor_get_uint8(v___x_2361_, 3);
v_isDefEqStuckEx_2366_ = lean_ctor_get_uint8(v___x_2361_, 4);
v_unificationHints_2367_ = lean_ctor_get_uint8(v___x_2361_, 5);
v_assignSyntheticOpaque_2368_ = lean_ctor_get_uint8(v___x_2361_, 7);
v_offsetCnstrs_2369_ = lean_ctor_get_uint8(v___x_2361_, 8);
v_transparency_2370_ = lean_ctor_get_uint8(v___x_2361_, 9);
v_etaStruct_2371_ = lean_ctor_get_uint8(v___x_2361_, 10);
v_univApprox_2372_ = lean_ctor_get_uint8(v___x_2361_, 11);
v_iota_2373_ = lean_ctor_get_uint8(v___x_2361_, 12);
v_beta_2374_ = lean_ctor_get_uint8(v___x_2361_, 13);
v_proj_2375_ = lean_ctor_get_uint8(v___x_2361_, 14);
v_zeta_2376_ = lean_ctor_get_uint8(v___x_2361_, 15);
v_zetaDelta_2377_ = lean_ctor_get_uint8(v___x_2361_, 16);
v_zetaUnused_2378_ = lean_ctor_get_uint8(v___x_2361_, 17);
v_zetaHave_2379_ = lean_ctor_get_uint8(v___x_2361_, 18);
v_canUnfoldPredicateConfig_2380_ = lean_ctor_get_uint8(v___x_2361_, 19);
v_stringLitToCtor_2381_ = lean_ctor_get_uint8(v___x_2361_, 20);
v_isSharedCheck_2411_ = !lean_is_exclusive(v___x_2361_);
if (v_isSharedCheck_2411_ == 0)
{
v___x_2383_ = v___x_2361_;
v_isShared_2384_ = v_isSharedCheck_2411_;
goto v_resetjp_2382_;
}
else
{
lean_dec(v___x_2361_);
v___x_2383_ = lean_box(0);
v_isShared_2384_ = v_isSharedCheck_2411_;
goto v_resetjp_2382_;
}
v_resetjp_2382_:
{
uint8_t v_trackZetaDelta_2385_; lean_object* v_zetaDeltaSet_2386_; lean_object* v_lctx_2387_; lean_object* v_localInstances_2388_; lean_object* v_defEqCtx_x3f_2389_; lean_object* v_synthPendingDepth_2390_; lean_object* v_customCanUnfoldPredicate_x3f_2391_; uint8_t v_univApprox_2392_; uint8_t v_inTypeClassResolution_2393_; uint8_t v_cacheInferType_2394_; uint8_t v___x_2395_; lean_object* v___x_2397_; 
v_trackZetaDelta_2385_ = lean_ctor_get_uint8(v___y_2330_, sizeof(void*)*7);
v_zetaDeltaSet_2386_ = lean_ctor_get(v___y_2330_, 1);
v_lctx_2387_ = lean_ctor_get(v___y_2330_, 2);
v_localInstances_2388_ = lean_ctor_get(v___y_2330_, 3);
v_defEqCtx_x3f_2389_ = lean_ctor_get(v___y_2330_, 4);
v_synthPendingDepth_2390_ = lean_ctor_get(v___y_2330_, 5);
v_customCanUnfoldPredicate_x3f_2391_ = lean_ctor_get(v___y_2330_, 6);
v_univApprox_2392_ = lean_ctor_get_uint8(v___y_2330_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2393_ = lean_ctor_get_uint8(v___y_2330_, sizeof(void*)*7 + 2);
v_cacheInferType_2394_ = lean_ctor_get_uint8(v___y_2330_, sizeof(void*)*7 + 3);
v___x_2395_ = 0;
if (v_isShared_2384_ == 0)
{
v___x_2397_ = v___x_2383_;
goto v_reusejp_2396_;
}
else
{
lean_object* v_reuseFailAlloc_2410_; 
v_reuseFailAlloc_2410_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 0, v_foApprox_2362_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 1, v_ctxApprox_2363_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 2, v_quasiPatternApprox_2364_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 3, v_constApprox_2365_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 4, v_isDefEqStuckEx_2366_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 5, v_unificationHints_2367_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 7, v_assignSyntheticOpaque_2368_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 8, v_offsetCnstrs_2369_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 9, v_transparency_2370_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 10, v_etaStruct_2371_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 11, v_univApprox_2372_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 12, v_iota_2373_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 13, v_beta_2374_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 14, v_proj_2375_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 15, v_zeta_2376_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 16, v_zetaDelta_2377_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 17, v_zetaUnused_2378_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 18, v_zetaHave_2379_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 19, v_canUnfoldPredicateConfig_2380_);
lean_ctor_set_uint8(v_reuseFailAlloc_2410_, 20, v_stringLitToCtor_2381_);
v___x_2397_ = v_reuseFailAlloc_2410_;
goto v_reusejp_2396_;
}
v_reusejp_2396_:
{
uint64_t v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; uint8_t v_transparency_2402_; lean_object* v___x_2403_; uint8_t v___x_2404_; uint8_t v___x_2405_; 
lean_ctor_set_uint8(v___x_2397_, 6, v___x_2395_);
v___x_2398_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2397_);
v___x_2399_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2399_, 0, v___x_2397_);
lean_ctor_set_uint64(v___x_2399_, sizeof(void*)*1, v___x_2398_);
lean_inc(v_customCanUnfoldPredicate_x3f_2391_);
lean_inc(v_synthPendingDepth_2390_);
lean_inc(v_defEqCtx_x3f_2389_);
lean_inc_ref(v_localInstances_2388_);
lean_inc_ref(v_lctx_2387_);
lean_inc(v_zetaDeltaSet_2386_);
lean_inc_ref(v___x_2399_);
v___x_2400_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2400_, 0, v___x_2399_);
lean_ctor_set(v___x_2400_, 1, v_zetaDeltaSet_2386_);
lean_ctor_set(v___x_2400_, 2, v_lctx_2387_);
lean_ctor_set(v___x_2400_, 3, v_localInstances_2388_);
lean_ctor_set(v___x_2400_, 4, v_defEqCtx_x3f_2389_);
lean_ctor_set(v___x_2400_, 5, v_synthPendingDepth_2390_);
lean_ctor_set(v___x_2400_, 6, v_customCanUnfoldPredicate_x3f_2391_);
lean_ctor_set_uint8(v___x_2400_, sizeof(void*)*7, v_trackZetaDelta_2385_);
lean_ctor_set_uint8(v___x_2400_, sizeof(void*)*7 + 1, v_univApprox_2392_);
lean_ctor_set_uint8(v___x_2400_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2393_);
lean_ctor_set_uint8(v___x_2400_, sizeof(void*)*7 + 3, v_cacheInferType_2394_);
v___x_2401_ = l_Lean_Meta_Context_config(v___x_2400_);
v_transparency_2402_ = lean_ctor_get_uint8(v___x_2401_, 9);
lean_dec_ref(v___x_2401_);
v___x_2403_ = lean_array_fget_borrowed(v_params_2326_, v_a_2328_);
v___x_2404_ = 2;
v___x_2405_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2402_, v___x_2404_);
if (v___x_2405_ == 0)
{
lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; 
lean_dec_ref_known(v___x_2400_, 7);
v___x_2406_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2404_, v___x_2399_);
lean_inc(v_customCanUnfoldPredicate_x3f_2391_);
lean_inc(v_synthPendingDepth_2390_);
lean_inc(v_defEqCtx_x3f_2389_);
lean_inc_ref(v_localInstances_2388_);
lean_inc_ref(v_lctx_2387_);
lean_inc(v_zetaDeltaSet_2386_);
v___x_2407_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2407_, 0, v___x_2406_);
lean_ctor_set(v___x_2407_, 1, v_zetaDeltaSet_2386_);
lean_ctor_set(v___x_2407_, 2, v_lctx_2387_);
lean_ctor_set(v___x_2407_, 3, v_localInstances_2388_);
lean_ctor_set(v___x_2407_, 4, v_defEqCtx_x3f_2389_);
lean_ctor_set(v___x_2407_, 5, v_synthPendingDepth_2390_);
lean_ctor_set(v___x_2407_, 6, v_customCanUnfoldPredicate_x3f_2391_);
lean_ctor_set_uint8(v___x_2407_, sizeof(void*)*7, v_trackZetaDelta_2385_);
lean_ctor_set_uint8(v___x_2407_, sizeof(void*)*7 + 1, v_univApprox_2392_);
lean_ctor_set_uint8(v___x_2407_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2393_);
lean_ctor_set_uint8(v___x_2407_, sizeof(void*)*7 + 3, v_cacheInferType_2394_);
lean_inc_ref(v___x_2327_);
lean_inc(v___x_2403_);
v___x_2408_ = l_Lean_Meta_isExprDefEq(v___x_2403_, v___x_2327_, v___x_2407_, v___y_2331_, v___y_2332_, v___y_2333_);
lean_dec_ref_known(v___x_2407_, 7);
v___y_2345_ = v___x_2408_;
goto v___jp_2344_;
}
else
{
lean_object* v___x_2409_; 
lean_dec_ref_known(v___x_2399_, 1);
lean_inc_ref(v___x_2327_);
lean_inc(v___x_2403_);
v___x_2409_ = l_Lean_Meta_isExprDefEq(v___x_2403_, v___x_2327_, v___x_2400_, v___y_2331_, v___y_2332_, v___y_2333_);
lean_dec_ref_known(v___x_2400_, 7);
v___y_2345_ = v___x_2409_;
goto v___jp_2344_;
}
}
}
}
v___jp_2344_:
{
if (lean_obj_tag(v___y_2345_) == 0)
{
lean_object* v_a_2346_; uint8_t v___x_2347_; 
v_a_2346_ = lean_ctor_get(v___y_2345_, 0);
lean_inc(v_a_2346_);
lean_dec_ref_known(v___y_2345_, 1);
v___x_2347_ = lean_unbox(v_a_2346_);
lean_dec(v_a_2346_);
if (v___x_2347_ == 0)
{
v_a_2336_ = v_b_2329_;
goto v___jp_2335_;
}
else
{
lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; 
v___x_2348_ = lean_st_ref_take(v_val_2319_);
lean_inc(v_a_2328_);
lean_inc(v_next_2321_);
v___x_2349_ = l_Lean_Elab_FixedParams_Info_setCallerParam(v_val_2320_, v_next_2321_, v_next_2322_, v_a_2328_, v___x_2348_);
v___x_2350_ = lean_st_ref_put(v_val_2319_, v___x_2349_);
v_a_2336_ = v___x_2343_;
goto v___jp_2335_;
}
}
else
{
lean_object* v_a_2351_; lean_object* v___x_2353_; uint8_t v_isShared_2354_; uint8_t v_isSharedCheck_2358_; 
lean_dec(v_a_2328_);
lean_dec_ref(v___x_2327_);
lean_dec(v_next_2321_);
v_a_2351_ = lean_ctor_get(v___y_2345_, 0);
v_isSharedCheck_2358_ = !lean_is_exclusive(v___y_2345_);
if (v_isSharedCheck_2358_ == 0)
{
v___x_2353_ = v___y_2345_;
v_isShared_2354_ = v_isSharedCheck_2358_;
goto v_resetjp_2352_;
}
else
{
lean_inc(v_a_2351_);
lean_dec(v___y_2345_);
v___x_2353_ = lean_box(0);
v_isShared_2354_ = v_isSharedCheck_2358_;
goto v_resetjp_2352_;
}
v_resetjp_2352_:
{
lean_object* v___x_2356_; 
if (v_isShared_2354_ == 0)
{
v___x_2356_ = v___x_2353_;
goto v_reusejp_2355_;
}
else
{
lean_object* v_reuseFailAlloc_2357_; 
v_reuseFailAlloc_2357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2357_, 0, v_a_2351_);
v___x_2356_ = v_reuseFailAlloc_2357_;
goto v_reusejp_2355_;
}
v_reusejp_2355_:
{
return v___x_2356_;
}
}
}
}
}
v___jp_2335_:
{
lean_object* v___x_2337_; lean_object* v___x_2338_; 
v___x_2337_ = lean_unsigned_to_nat(1u);
v___x_2338_ = lean_nat_add(v_a_2328_, v___x_2337_);
lean_dec(v_a_2328_);
v_a_2328_ = v___x_2338_;
v_b_2329_ = v_a_2336_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg___boxed(lean_object* v_val_2412_, lean_object* v_val_2413_, lean_object* v_next_2414_, lean_object* v_next_2415_, lean_object* v___x_2416_, lean_object* v___x_2417_, lean_object* v_upperBound_2418_, lean_object* v_params_2419_, lean_object* v___x_2420_, lean_object* v_a_2421_, lean_object* v_b_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_, lean_object* v___y_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_){
_start:
{
uint8_t v_b_boxed_2428_; lean_object* v_res_2429_; 
v_b_boxed_2428_ = lean_unbox(v_b_2422_);
v_res_2429_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg(v_val_2412_, v_val_2413_, v_next_2414_, v_next_2415_, v___x_2416_, v___x_2417_, v_upperBound_2418_, v_params_2419_, v___x_2420_, v_a_2421_, v_b_boxed_2428_, v___y_2423_, v___y_2424_, v___y_2425_, v___y_2426_);
lean_dec(v___y_2426_);
lean_dec_ref(v___y_2425_);
lean_dec(v___y_2424_);
lean_dec_ref(v___y_2423_);
lean_dec_ref(v_params_2419_);
lean_dec(v_upperBound_2418_);
lean_dec(v___x_2417_);
lean_dec(v___x_2416_);
lean_dec(v_next_2415_);
lean_dec(v_val_2413_);
lean_dec(v_val_2412_);
return v_res_2429_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6(void){
_start:
{
lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; 
v___x_2440_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_2441_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__5));
v___x_2442_ = l_Lean_Name_append(v___x_2441_, v___x_2440_);
return v___x_2442_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8(void){
_start:
{
lean_object* v___x_2444_; lean_object* v___x_2445_; 
v___x_2444_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__7));
v___x_2445_ = l_Lean_stringToMessageData(v___x_2444_);
return v___x_2445_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9(void){
_start:
{
lean_object* v___x_2446_; lean_object* v___x_2447_; 
v___x_2446_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__2));
v___x_2447_ = l_Lean_stringToMessageData(v___x_2446_);
return v___x_2447_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11(void){
_start:
{
lean_object* v___x_2449_; lean_object* v___x_2450_; 
v___x_2449_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__10));
v___x_2450_ = l_Lean_stringToMessageData(v___x_2449_);
return v___x_2450_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__13(void){
_start:
{
lean_object* v___x_2452_; lean_object* v___x_2453_; 
v___x_2452_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__12));
v___x_2453_ = l_Lean_stringToMessageData(v___x_2452_);
return v___x_2453_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15(void){
_start:
{
lean_object* v___x_2455_; lean_object* v___x_2456_; 
v___x_2455_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__14));
v___x_2456_ = l_Lean_stringToMessageData(v___x_2455_);
return v___x_2456_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__17(void){
_start:
{
lean_object* v___x_2458_; lean_object* v___x_2459_; 
v___x_2458_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__16));
v___x_2459_ = l_Lean_stringToMessageData(v___x_2458_);
return v___x_2459_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__19(void){
_start:
{
lean_object* v___x_2461_; lean_object* v___x_2462_; 
v___x_2461_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__18));
v___x_2462_ = l_Lean_stringToMessageData(v___x_2461_);
return v___x_2462_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg(lean_object* v_val_2463_, lean_object* v_val_2464_, lean_object* v_upperBound_2465_, lean_object* v_args_2466_, lean_object* v_e_2467_, lean_object* v_next_2468_, lean_object* v_params_2469_, lean_object* v___x_2470_, lean_object* v___x_2471_, lean_object* v_a_2472_, lean_object* v_b_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_){
_start:
{
lean_object* v_a_2480_; lean_object* v___y_2485_; uint8_t v___x_2504_; 
v___x_2504_ = lean_nat_dec_lt(v_a_2472_, v_upperBound_2465_);
if (v___x_2504_ == 0)
{
lean_object* v___x_2505_; 
lean_dec(v_a_2472_);
lean_dec_ref(v_e_2467_);
v___x_2505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2505_, 0, v_b_2473_);
return v___x_2505_;
}
else
{
lean_object* v___x_2506_; lean_object* v___x_2513_; lean_object* v___x_2514_; 
v___x_2506_ = lean_box(0);
v___x_2513_ = l_Lean_instInhabitedExpr;
v___x_2514_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0(v_val_2463_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_);
if (lean_obj_tag(v___x_2514_) == 0)
{
lean_object* v_a_2515_; uint8_t v___x_2516_; 
v_a_2515_ = lean_ctor_get(v___x_2514_, 0);
lean_inc(v_a_2515_);
lean_dec_ref_known(v___x_2514_, 1);
v___x_2516_ = l_Lean_Elab_FixedParams_Info_mayBeFixed(v_val_2464_, v_a_2472_, v_a_2515_);
lean_dec(v_a_2515_);
if (v___x_2516_ == 0)
{
v_a_2480_ = v___x_2506_;
goto v___jp_2479_;
}
else
{
lean_object* v___x_2517_; uint8_t v___x_2518_; 
v___x_2517_ = lean_array_get_size(v_args_2466_);
v___x_2518_ = lean_nat_dec_lt(v_a_2472_, v___x_2517_);
if (v___x_2518_ == 0)
{
lean_object* v_toCold_2519_; lean_object* v_options_2520_; uint8_t v_hasTrace_2521_; 
v_toCold_2519_ = lean_ctor_get(v___y_2476_, 0);
v_options_2520_ = lean_ctor_get(v_toCold_2519_, 2);
v_hasTrace_2521_ = lean_ctor_get_uint8(v_options_2520_, sizeof(void*)*1);
if (v_hasTrace_2521_ == 0)
{
goto v___jp_2509_;
}
else
{
lean_object* v_inheritedTraceOptions_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; uint8_t v___x_2525_; 
v_inheritedTraceOptions_2522_ = lean_ctor_get(v_toCold_2519_, 11);
v___x_2523_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_2524_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6);
v___x_2525_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2522_, v_options_2520_, v___x_2524_);
if (v___x_2525_ == 0)
{
goto v___jp_2509_;
}
else
{
lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; 
v___x_2526_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8);
v___x_2527_ = l_Nat_reprFast(v_val_2464_);
v___x_2528_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2528_, 0, v___x_2527_);
v___x_2529_ = l_Lean_MessageData_ofFormat(v___x_2528_);
v___x_2530_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2530_, 0, v___x_2526_);
lean_ctor_set(v___x_2530_, 1, v___x_2529_);
v___x_2531_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9);
v___x_2532_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2532_, 0, v___x_2530_);
lean_ctor_set(v___x_2532_, 1, v___x_2531_);
v___x_2533_ = l_Nat_reprFast(v_a_2472_);
v___x_2534_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2534_, 0, v___x_2533_);
v___x_2535_ = l_Lean_MessageData_ofFormat(v___x_2534_);
lean_inc_ref(v___x_2535_);
v___x_2536_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2536_, 0, v___x_2532_);
lean_ctor_set(v___x_2536_, 1, v___x_2535_);
v___x_2537_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11);
v___x_2538_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2538_, 0, v___x_2536_);
lean_ctor_set(v___x_2538_, 1, v___x_2537_);
lean_inc_ref(v_e_2467_);
v___x_2539_ = l_Lean_MessageData_ofExpr(v_e_2467_);
v___x_2540_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2540_, 0, v___x_2538_);
lean_ctor_set(v___x_2540_, 1, v___x_2539_);
v___x_2541_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__13, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__13_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__13);
v___x_2542_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2542_, 0, v___x_2540_);
lean_ctor_set(v___x_2542_, 1, v___x_2541_);
v___x_2543_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2543_, 0, v___x_2542_);
lean_ctor_set(v___x_2543_, 1, v___x_2535_);
v___x_2544_ = l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(v___x_2523_, v___x_2543_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_);
if (lean_obj_tag(v___x_2544_) == 0)
{
lean_object* v_a_2545_; lean_object* v___x_2546_; 
v_a_2545_ = lean_ctor_get(v___x_2544_, 0);
lean_inc(v_a_2545_);
lean_dec_ref_known(v___x_2544_, 1);
lean_inc(v_a_2472_);
v___x_2546_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2463_, v_val_2464_, v_a_2472_, v___x_2506_, v_a_2545_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_);
v___y_2485_ = v___x_2546_;
goto v___jp_2484_;
}
else
{
lean_dec(v_a_2472_);
lean_dec_ref(v_e_2467_);
return v___x_2544_;
}
}
}
}
else
{
lean_object* v___x_2547_; lean_object* v___x_2548_; 
v___x_2547_ = lean_array_fget_borrowed(v_args_2466_, v_a_2472_);
v___x_2548_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__0(v_val_2463_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_);
if (lean_obj_tag(v___x_2548_) == 0)
{
lean_object* v_a_2549_; lean_object* v___x_2550_; 
v_a_2549_ = lean_ctor_get(v___x_2548_, 0);
lean_inc(v_a_2549_);
lean_dec_ref_known(v___x_2548_, 1);
v___x_2550_ = l_Lean_Elab_FixedParams_Info_getCallerParam_x3f(v_val_2464_, v_a_2472_, v_next_2468_, v_a_2549_);
lean_dec(v_a_2549_);
if (lean_obj_tag(v___x_2550_) == 1)
{
lean_object* v_val_2551_; lean_object* v___x_2553_; uint8_t v_isShared_2554_; uint8_t v_isSharedCheck_2653_; 
v_val_2551_ = lean_ctor_get(v___x_2550_, 0);
v_isSharedCheck_2653_ = !lean_is_exclusive(v___x_2550_);
if (v_isSharedCheck_2653_ == 0)
{
v___x_2553_ = v___x_2550_;
v_isShared_2554_ = v_isSharedCheck_2653_;
goto v_resetjp_2552_;
}
else
{
lean_inc(v_val_2551_);
lean_dec(v___x_2550_);
v___x_2553_ = lean_box(0);
v_isShared_2554_ = v_isSharedCheck_2653_;
goto v_resetjp_2552_;
}
v_resetjp_2552_:
{
lean_object* v___x_2555_; uint8_t v_foApprox_2556_; uint8_t v_ctxApprox_2557_; uint8_t v_quasiPatternApprox_2558_; uint8_t v_constApprox_2559_; uint8_t v_isDefEqStuckEx_2560_; uint8_t v_unificationHints_2561_; uint8_t v_assignSyntheticOpaque_2562_; uint8_t v_offsetCnstrs_2563_; uint8_t v_transparency_2564_; uint8_t v_etaStruct_2565_; uint8_t v_univApprox_2566_; uint8_t v_iota_2567_; uint8_t v_beta_2568_; uint8_t v_proj_2569_; uint8_t v_zeta_2570_; uint8_t v_zetaDelta_2571_; uint8_t v_zetaUnused_2572_; uint8_t v_zetaHave_2573_; uint8_t v_canUnfoldPredicateConfig_2574_; uint8_t v_stringLitToCtor_2575_; lean_object* v___x_2577_; uint8_t v_isShared_2578_; uint8_t v_isSharedCheck_2652_; 
v___x_2555_ = l_Lean_Meta_Context_config(v___y_2474_);
v_foApprox_2556_ = lean_ctor_get_uint8(v___x_2555_, 0);
v_ctxApprox_2557_ = lean_ctor_get_uint8(v___x_2555_, 1);
v_quasiPatternApprox_2558_ = lean_ctor_get_uint8(v___x_2555_, 2);
v_constApprox_2559_ = lean_ctor_get_uint8(v___x_2555_, 3);
v_isDefEqStuckEx_2560_ = lean_ctor_get_uint8(v___x_2555_, 4);
v_unificationHints_2561_ = lean_ctor_get_uint8(v___x_2555_, 5);
v_assignSyntheticOpaque_2562_ = lean_ctor_get_uint8(v___x_2555_, 7);
v_offsetCnstrs_2563_ = lean_ctor_get_uint8(v___x_2555_, 8);
v_transparency_2564_ = lean_ctor_get_uint8(v___x_2555_, 9);
v_etaStruct_2565_ = lean_ctor_get_uint8(v___x_2555_, 10);
v_univApprox_2566_ = lean_ctor_get_uint8(v___x_2555_, 11);
v_iota_2567_ = lean_ctor_get_uint8(v___x_2555_, 12);
v_beta_2568_ = lean_ctor_get_uint8(v___x_2555_, 13);
v_proj_2569_ = lean_ctor_get_uint8(v___x_2555_, 14);
v_zeta_2570_ = lean_ctor_get_uint8(v___x_2555_, 15);
v_zetaDelta_2571_ = lean_ctor_get_uint8(v___x_2555_, 16);
v_zetaUnused_2572_ = lean_ctor_get_uint8(v___x_2555_, 17);
v_zetaHave_2573_ = lean_ctor_get_uint8(v___x_2555_, 18);
v_canUnfoldPredicateConfig_2574_ = lean_ctor_get_uint8(v___x_2555_, 19);
v_stringLitToCtor_2575_ = lean_ctor_get_uint8(v___x_2555_, 20);
v_isSharedCheck_2652_ = !lean_is_exclusive(v___x_2555_);
if (v_isSharedCheck_2652_ == 0)
{
v___x_2577_ = v___x_2555_;
v_isShared_2578_ = v_isSharedCheck_2652_;
goto v_resetjp_2576_;
}
else
{
lean_dec(v___x_2555_);
v___x_2577_ = lean_box(0);
v_isShared_2578_ = v_isSharedCheck_2652_;
goto v_resetjp_2576_;
}
v_resetjp_2576_:
{
uint8_t v_trackZetaDelta_2579_; lean_object* v_zetaDeltaSet_2580_; lean_object* v_lctx_2581_; lean_object* v_localInstances_2582_; lean_object* v_defEqCtx_x3f_2583_; lean_object* v_synthPendingDepth_2584_; lean_object* v_customCanUnfoldPredicate_x3f_2585_; uint8_t v_univApprox_2586_; uint8_t v_inTypeClassResolution_2587_; uint8_t v_cacheInferType_2588_; uint8_t v___x_2589_; lean_object* v___x_2591_; 
v_trackZetaDelta_2579_ = lean_ctor_get_uint8(v___y_2474_, sizeof(void*)*7);
v_zetaDeltaSet_2580_ = lean_ctor_get(v___y_2474_, 1);
v_lctx_2581_ = lean_ctor_get(v___y_2474_, 2);
v_localInstances_2582_ = lean_ctor_get(v___y_2474_, 3);
v_defEqCtx_x3f_2583_ = lean_ctor_get(v___y_2474_, 4);
v_synthPendingDepth_2584_ = lean_ctor_get(v___y_2474_, 5);
v_customCanUnfoldPredicate_x3f_2585_ = lean_ctor_get(v___y_2474_, 6);
v_univApprox_2586_ = lean_ctor_get_uint8(v___y_2474_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2587_ = lean_ctor_get_uint8(v___y_2474_, sizeof(void*)*7 + 2);
v_cacheInferType_2588_ = lean_ctor_get_uint8(v___y_2474_, sizeof(void*)*7 + 3);
v___x_2589_ = 0;
if (v_isShared_2578_ == 0)
{
v___x_2591_ = v___x_2577_;
goto v_reusejp_2590_;
}
else
{
lean_object* v_reuseFailAlloc_2651_; 
v_reuseFailAlloc_2651_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 0, v_foApprox_2556_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 1, v_ctxApprox_2557_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 2, v_quasiPatternApprox_2558_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 3, v_constApprox_2559_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 4, v_isDefEqStuckEx_2560_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 5, v_unificationHints_2561_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 7, v_assignSyntheticOpaque_2562_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 8, v_offsetCnstrs_2563_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 9, v_transparency_2564_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 10, v_etaStruct_2565_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 11, v_univApprox_2566_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 12, v_iota_2567_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 13, v_beta_2568_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 14, v_proj_2569_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 15, v_zeta_2570_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 16, v_zetaDelta_2571_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 17, v_zetaUnused_2572_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 18, v_zetaHave_2573_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 19, v_canUnfoldPredicateConfig_2574_);
lean_ctor_set_uint8(v_reuseFailAlloc_2651_, 20, v_stringLitToCtor_2575_);
v___x_2591_ = v_reuseFailAlloc_2651_;
goto v_reusejp_2590_;
}
v_reusejp_2590_:
{
uint64_t v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; uint8_t v_transparency_2596_; lean_object* v___x_2597_; lean_object* v___y_2599_; uint8_t v___x_2645_; uint8_t v___x_2646_; 
lean_ctor_set_uint8(v___x_2591_, 6, v___x_2589_);
v___x_2592_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2591_);
v___x_2593_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2593_, 0, v___x_2591_);
lean_ctor_set_uint64(v___x_2593_, sizeof(void*)*1, v___x_2592_);
lean_inc(v_customCanUnfoldPredicate_x3f_2585_);
lean_inc(v_synthPendingDepth_2584_);
lean_inc(v_defEqCtx_x3f_2583_);
lean_inc_ref(v_localInstances_2582_);
lean_inc_ref(v_lctx_2581_);
lean_inc(v_zetaDeltaSet_2580_);
lean_inc_ref(v___x_2593_);
v___x_2594_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2594_, 0, v___x_2593_);
lean_ctor_set(v___x_2594_, 1, v_zetaDeltaSet_2580_);
lean_ctor_set(v___x_2594_, 2, v_lctx_2581_);
lean_ctor_set(v___x_2594_, 3, v_localInstances_2582_);
lean_ctor_set(v___x_2594_, 4, v_defEqCtx_x3f_2583_);
lean_ctor_set(v___x_2594_, 5, v_synthPendingDepth_2584_);
lean_ctor_set(v___x_2594_, 6, v_customCanUnfoldPredicate_x3f_2585_);
lean_ctor_set_uint8(v___x_2594_, sizeof(void*)*7, v_trackZetaDelta_2579_);
lean_ctor_set_uint8(v___x_2594_, sizeof(void*)*7 + 1, v_univApprox_2586_);
lean_ctor_set_uint8(v___x_2594_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2587_);
lean_ctor_set_uint8(v___x_2594_, sizeof(void*)*7 + 3, v_cacheInferType_2588_);
v___x_2595_ = l_Lean_Meta_Context_config(v___x_2594_);
v_transparency_2596_ = lean_ctor_get_uint8(v___x_2595_, 9);
lean_dec_ref(v___x_2595_);
v___x_2597_ = lean_array_get_borrowed(v___x_2513_, v_params_2469_, v_val_2551_);
lean_dec(v_val_2551_);
v___x_2645_ = 2;
v___x_2646_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2596_, v___x_2645_);
if (v___x_2646_ == 0)
{
lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; 
lean_dec_ref_known(v___x_2594_, 7);
v___x_2647_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2645_, v___x_2593_);
lean_inc(v_customCanUnfoldPredicate_x3f_2585_);
lean_inc(v_synthPendingDepth_2584_);
lean_inc(v_defEqCtx_x3f_2583_);
lean_inc_ref(v_localInstances_2582_);
lean_inc_ref(v_lctx_2581_);
lean_inc(v_zetaDeltaSet_2580_);
v___x_2648_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2648_, 0, v___x_2647_);
lean_ctor_set(v___x_2648_, 1, v_zetaDeltaSet_2580_);
lean_ctor_set(v___x_2648_, 2, v_lctx_2581_);
lean_ctor_set(v___x_2648_, 3, v_localInstances_2582_);
lean_ctor_set(v___x_2648_, 4, v_defEqCtx_x3f_2583_);
lean_ctor_set(v___x_2648_, 5, v_synthPendingDepth_2584_);
lean_ctor_set(v___x_2648_, 6, v_customCanUnfoldPredicate_x3f_2585_);
lean_ctor_set_uint8(v___x_2648_, sizeof(void*)*7, v_trackZetaDelta_2579_);
lean_ctor_set_uint8(v___x_2648_, sizeof(void*)*7 + 1, v_univApprox_2586_);
lean_ctor_set_uint8(v___x_2648_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2587_);
lean_ctor_set_uint8(v___x_2648_, sizeof(void*)*7 + 3, v_cacheInferType_2588_);
lean_inc(v___x_2547_);
lean_inc(v___x_2597_);
v___x_2649_ = l_Lean_Meta_isExprDefEq(v___x_2597_, v___x_2547_, v___x_2648_, v___y_2475_, v___y_2476_, v___y_2477_);
lean_dec_ref_known(v___x_2648_, 7);
v___y_2599_ = v___x_2649_;
goto v___jp_2598_;
}
else
{
lean_object* v___x_2650_; 
lean_dec_ref_known(v___x_2593_, 1);
lean_inc(v___x_2547_);
lean_inc(v___x_2597_);
v___x_2650_ = l_Lean_Meta_isExprDefEq(v___x_2597_, v___x_2547_, v___x_2594_, v___y_2475_, v___y_2476_, v___y_2477_);
lean_dec_ref_known(v___x_2594_, 7);
v___y_2599_ = v___x_2650_;
goto v___jp_2598_;
}
v___jp_2598_:
{
if (lean_obj_tag(v___y_2599_) == 0)
{
lean_object* v_a_2600_; uint8_t v___x_2601_; 
v_a_2600_ = lean_ctor_get(v___y_2599_, 0);
lean_inc(v_a_2600_);
lean_dec_ref_known(v___y_2599_, 1);
v___x_2601_ = lean_unbox(v_a_2600_);
lean_dec(v_a_2600_);
if (v___x_2601_ == 0)
{
lean_object* v_toCold_2602_; lean_object* v_options_2603_; uint8_t v_hasTrace_2604_; 
v_toCold_2602_ = lean_ctor_get(v___y_2476_, 0);
v_options_2603_ = lean_ctor_get(v_toCold_2602_, 2);
v_hasTrace_2604_ = lean_ctor_get_uint8(v_options_2603_, sizeof(void*)*1);
if (v_hasTrace_2604_ == 0)
{
lean_del_object(v___x_2553_);
goto v___jp_2511_;
}
else
{
lean_object* v_inheritedTraceOptions_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; uint8_t v___x_2608_; 
v_inheritedTraceOptions_2605_ = lean_ctor_get(v_toCold_2602_, 11);
v___x_2606_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_2607_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6);
v___x_2608_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2605_, v_options_2603_, v___x_2607_);
if (v___x_2608_ == 0)
{
lean_del_object(v___x_2553_);
goto v___jp_2511_;
}
else
{
lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2612_; 
v___x_2609_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8);
v___x_2610_ = l_Nat_reprFast(v_val_2464_);
if (v_isShared_2554_ == 0)
{
lean_ctor_set_tag(v___x_2553_, 3);
lean_ctor_set(v___x_2553_, 0, v___x_2610_);
v___x_2612_ = v___x_2553_;
goto v_reusejp_2611_;
}
else
{
lean_object* v_reuseFailAlloc_2636_; 
v_reuseFailAlloc_2636_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2636_, 0, v___x_2610_);
v___x_2612_ = v_reuseFailAlloc_2636_;
goto v_reusejp_2611_;
}
v_reusejp_2611_:
{
lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; 
v___x_2613_ = l_Lean_MessageData_ofFormat(v___x_2612_);
v___x_2614_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2614_, 0, v___x_2609_);
lean_ctor_set(v___x_2614_, 1, v___x_2613_);
v___x_2615_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9);
v___x_2616_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2616_, 0, v___x_2614_);
lean_ctor_set(v___x_2616_, 1, v___x_2615_);
v___x_2617_ = l_Nat_reprFast(v_a_2472_);
v___x_2618_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2618_, 0, v___x_2617_);
v___x_2619_ = l_Lean_MessageData_ofFormat(v___x_2618_);
v___x_2620_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2620_, 0, v___x_2616_);
lean_ctor_set(v___x_2620_, 1, v___x_2619_);
v___x_2621_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11);
v___x_2622_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2622_, 0, v___x_2620_);
lean_ctor_set(v___x_2622_, 1, v___x_2621_);
lean_inc_ref(v_e_2467_);
v___x_2623_ = l_Lean_MessageData_ofExpr(v_e_2467_);
v___x_2624_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2624_, 0, v___x_2622_);
lean_ctor_set(v___x_2624_, 1, v___x_2623_);
v___x_2625_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15);
v___x_2626_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2626_, 0, v___x_2624_);
lean_ctor_set(v___x_2626_, 1, v___x_2625_);
lean_inc(v___x_2597_);
v___x_2627_ = l_Lean_MessageData_ofExpr(v___x_2597_);
v___x_2628_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2628_, 0, v___x_2626_);
lean_ctor_set(v___x_2628_, 1, v___x_2627_);
v___x_2629_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__17, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__17_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__17);
v___x_2630_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2630_, 0, v___x_2628_);
lean_ctor_set(v___x_2630_, 1, v___x_2629_);
lean_inc(v___x_2547_);
v___x_2631_ = l_Lean_MessageData_ofExpr(v___x_2547_);
v___x_2632_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2632_, 0, v___x_2630_);
lean_ctor_set(v___x_2632_, 1, v___x_2631_);
v___x_2633_ = l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(v___x_2606_, v___x_2632_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_);
if (lean_obj_tag(v___x_2633_) == 0)
{
lean_object* v_a_2634_; lean_object* v___x_2635_; 
v_a_2634_ = lean_ctor_get(v___x_2633_, 0);
lean_inc(v_a_2634_);
lean_dec_ref_known(v___x_2633_, 1);
lean_inc(v_a_2472_);
v___x_2635_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2463_, v_val_2464_, v_a_2472_, v___x_2506_, v_a_2634_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_);
v___y_2485_ = v___x_2635_;
goto v___jp_2484_;
}
else
{
lean_dec(v_a_2472_);
lean_dec_ref(v_e_2467_);
return v___x_2633_;
}
}
}
}
}
else
{
lean_del_object(v___x_2553_);
v_a_2480_ = v___x_2506_;
goto v___jp_2479_;
}
}
else
{
lean_object* v_a_2637_; lean_object* v___x_2639_; uint8_t v_isShared_2640_; uint8_t v_isSharedCheck_2644_; 
lean_del_object(v___x_2553_);
lean_dec(v_a_2472_);
lean_dec_ref(v_e_2467_);
v_a_2637_ = lean_ctor_get(v___y_2599_, 0);
v_isSharedCheck_2644_ = !lean_is_exclusive(v___y_2599_);
if (v_isSharedCheck_2644_ == 0)
{
v___x_2639_ = v___y_2599_;
v_isShared_2640_ = v_isSharedCheck_2644_;
goto v_resetjp_2638_;
}
else
{
lean_inc(v_a_2637_);
lean_dec(v___y_2599_);
v___x_2639_ = lean_box(0);
v_isShared_2640_ = v_isSharedCheck_2644_;
goto v_resetjp_2638_;
}
v_resetjp_2638_:
{
lean_object* v___x_2642_; 
if (v_isShared_2640_ == 0)
{
v___x_2642_ = v___x_2639_;
goto v_reusejp_2641_;
}
else
{
lean_object* v_reuseFailAlloc_2643_; 
v_reuseFailAlloc_2643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2643_, 0, v_a_2637_);
v___x_2642_ = v_reuseFailAlloc_2643_;
goto v_reusejp_2641_;
}
v_reusejp_2641_:
{
return v___x_2642_;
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
lean_object* v___x_2654_; uint8_t v___x_2655_; lean_object* v___x_2656_; 
lean_dec(v___x_2550_);
v___x_2654_ = lean_unsigned_to_nat(0u);
v___x_2655_ = 0;
lean_inc(v___x_2547_);
lean_inc(v_a_2472_);
v___x_2656_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg(v_val_2463_, v_val_2464_, v_a_2472_, v_next_2468_, v___x_2470_, v___x_2471_, v___x_2470_, v_params_2469_, v___x_2547_, v___x_2654_, v___x_2655_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_);
if (lean_obj_tag(v___x_2656_) == 0)
{
lean_object* v_a_2657_; uint8_t v___x_2658_; 
v_a_2657_ = lean_ctor_get(v___x_2656_, 0);
lean_inc(v_a_2657_);
lean_dec_ref_known(v___x_2656_, 1);
v___x_2658_ = lean_unbox(v_a_2657_);
lean_dec(v_a_2657_);
if (v___x_2658_ == 0)
{
lean_object* v_toCold_2659_; lean_object* v_options_2660_; uint8_t v_hasTrace_2661_; 
v_toCold_2659_ = lean_ctor_get(v___y_2476_, 0);
v_options_2660_ = lean_ctor_get(v_toCold_2659_, 2);
v_hasTrace_2661_ = lean_ctor_get_uint8(v_options_2660_, sizeof(void*)*1);
if (v_hasTrace_2661_ == 0)
{
goto v___jp_2507_;
}
else
{
lean_object* v_inheritedTraceOptions_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; uint8_t v___x_2665_; 
v_inheritedTraceOptions_2662_ = lean_ctor_get(v_toCold_2659_, 11);
v___x_2663_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_2664_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6);
v___x_2665_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2662_, v_options_2660_, v___x_2664_);
if (v___x_2665_ == 0)
{
goto v___jp_2507_;
}
else
{
lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; 
v___x_2666_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__8);
v___x_2667_ = l_Nat_reprFast(v_val_2464_);
v___x_2668_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2668_, 0, v___x_2667_);
v___x_2669_ = l_Lean_MessageData_ofFormat(v___x_2668_);
v___x_2670_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2670_, 0, v___x_2666_);
lean_ctor_set(v___x_2670_, 1, v___x_2669_);
v___x_2671_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__9);
v___x_2672_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2672_, 0, v___x_2670_);
lean_ctor_set(v___x_2672_, 1, v___x_2671_);
v___x_2673_ = l_Nat_reprFast(v_a_2472_);
v___x_2674_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2674_, 0, v___x_2673_);
v___x_2675_ = l_Lean_MessageData_ofFormat(v___x_2674_);
v___x_2676_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2676_, 0, v___x_2672_);
lean_ctor_set(v___x_2676_, 1, v___x_2675_);
v___x_2677_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__11);
v___x_2678_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2678_, 0, v___x_2676_);
lean_ctor_set(v___x_2678_, 1, v___x_2677_);
lean_inc_ref(v_e_2467_);
v___x_2679_ = l_Lean_MessageData_ofExpr(v_e_2467_);
v___x_2680_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2680_, 0, v___x_2678_);
lean_ctor_set(v___x_2680_, 1, v___x_2679_);
v___x_2681_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__15);
v___x_2682_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2682_, 0, v___x_2680_);
lean_ctor_set(v___x_2682_, 1, v___x_2681_);
lean_inc(v___x_2547_);
v___x_2683_ = l_Lean_MessageData_ofExpr(v___x_2547_);
v___x_2684_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2684_, 0, v___x_2682_);
lean_ctor_set(v___x_2684_, 1, v___x_2683_);
v___x_2685_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__19, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__19_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__19);
v___x_2686_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2686_, 0, v___x_2684_);
lean_ctor_set(v___x_2686_, 1, v___x_2685_);
v___x_2687_ = l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(v___x_2663_, v___x_2686_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_);
if (lean_obj_tag(v___x_2687_) == 0)
{
lean_object* v_a_2688_; lean_object* v___x_2689_; 
v_a_2688_ = lean_ctor_get(v___x_2687_, 0);
lean_inc(v_a_2688_);
lean_dec_ref_known(v___x_2687_, 1);
lean_inc(v_a_2472_);
v___x_2689_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2463_, v_val_2464_, v_a_2472_, v___x_2506_, v_a_2688_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_);
v___y_2485_ = v___x_2689_;
goto v___jp_2484_;
}
else
{
lean_dec(v_a_2472_);
lean_dec_ref(v_e_2467_);
return v___x_2687_;
}
}
}
}
else
{
v_a_2480_ = v___x_2506_;
goto v___jp_2479_;
}
}
else
{
lean_object* v_a_2690_; lean_object* v___x_2692_; uint8_t v_isShared_2693_; uint8_t v_isSharedCheck_2697_; 
lean_dec(v_a_2472_);
lean_dec_ref(v_e_2467_);
v_a_2690_ = lean_ctor_get(v___x_2656_, 0);
v_isSharedCheck_2697_ = !lean_is_exclusive(v___x_2656_);
if (v_isSharedCheck_2697_ == 0)
{
v___x_2692_ = v___x_2656_;
v_isShared_2693_ = v_isSharedCheck_2697_;
goto v_resetjp_2691_;
}
else
{
lean_inc(v_a_2690_);
lean_dec(v___x_2656_);
v___x_2692_ = lean_box(0);
v_isShared_2693_ = v_isSharedCheck_2697_;
goto v_resetjp_2691_;
}
v_resetjp_2691_:
{
lean_object* v___x_2695_; 
if (v_isShared_2693_ == 0)
{
v___x_2695_ = v___x_2692_;
goto v_reusejp_2694_;
}
else
{
lean_object* v_reuseFailAlloc_2696_; 
v_reuseFailAlloc_2696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2696_, 0, v_a_2690_);
v___x_2695_ = v_reuseFailAlloc_2696_;
goto v_reusejp_2694_;
}
v_reusejp_2694_:
{
return v___x_2695_;
}
}
}
}
}
else
{
lean_object* v_a_2698_; lean_object* v___x_2700_; uint8_t v_isShared_2701_; uint8_t v_isSharedCheck_2705_; 
lean_dec(v_a_2472_);
lean_dec_ref(v_e_2467_);
v_a_2698_ = lean_ctor_get(v___x_2548_, 0);
v_isSharedCheck_2705_ = !lean_is_exclusive(v___x_2548_);
if (v_isSharedCheck_2705_ == 0)
{
v___x_2700_ = v___x_2548_;
v_isShared_2701_ = v_isSharedCheck_2705_;
goto v_resetjp_2699_;
}
else
{
lean_inc(v_a_2698_);
lean_dec(v___x_2548_);
v___x_2700_ = lean_box(0);
v_isShared_2701_ = v_isSharedCheck_2705_;
goto v_resetjp_2699_;
}
v_resetjp_2699_:
{
lean_object* v___x_2703_; 
if (v_isShared_2701_ == 0)
{
v___x_2703_ = v___x_2700_;
goto v_reusejp_2702_;
}
else
{
lean_object* v_reuseFailAlloc_2704_; 
v_reuseFailAlloc_2704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2704_, 0, v_a_2698_);
v___x_2703_ = v_reuseFailAlloc_2704_;
goto v_reusejp_2702_;
}
v_reusejp_2702_:
{
return v___x_2703_;
}
}
}
}
}
}
else
{
lean_object* v_a_2706_; lean_object* v___x_2708_; uint8_t v_isShared_2709_; uint8_t v_isSharedCheck_2713_; 
lean_dec(v_a_2472_);
lean_dec_ref(v_e_2467_);
v_a_2706_ = lean_ctor_get(v___x_2514_, 0);
v_isSharedCheck_2713_ = !lean_is_exclusive(v___x_2514_);
if (v_isSharedCheck_2713_ == 0)
{
v___x_2708_ = v___x_2514_;
v_isShared_2709_ = v_isSharedCheck_2713_;
goto v_resetjp_2707_;
}
else
{
lean_inc(v_a_2706_);
lean_dec(v___x_2514_);
v___x_2708_ = lean_box(0);
v_isShared_2709_ = v_isSharedCheck_2713_;
goto v_resetjp_2707_;
}
v_resetjp_2707_:
{
lean_object* v___x_2711_; 
if (v_isShared_2709_ == 0)
{
v___x_2711_ = v___x_2708_;
goto v_reusejp_2710_;
}
else
{
lean_object* v_reuseFailAlloc_2712_; 
v_reuseFailAlloc_2712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2712_, 0, v_a_2706_);
v___x_2711_ = v_reuseFailAlloc_2712_;
goto v_reusejp_2710_;
}
v_reusejp_2710_:
{
return v___x_2711_;
}
}
}
v___jp_2507_:
{
lean_object* v___x_2508_; 
lean_inc(v_a_2472_);
v___x_2508_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2463_, v_val_2464_, v_a_2472_, v___x_2506_, v___x_2506_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_);
v___y_2485_ = v___x_2508_;
goto v___jp_2484_;
}
v___jp_2509_:
{
lean_object* v___x_2510_; 
lean_inc(v_a_2472_);
v___x_2510_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2463_, v_val_2464_, v_a_2472_, v___x_2506_, v___x_2506_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_);
v___y_2485_ = v___x_2510_;
goto v___jp_2484_;
}
v___jp_2511_:
{
lean_object* v___x_2512_; 
lean_inc(v_a_2472_);
v___x_2512_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___lam__1(v_val_2463_, v_val_2464_, v_a_2472_, v___x_2506_, v___x_2506_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_);
v___y_2485_ = v___x_2512_;
goto v___jp_2484_;
}
}
v___jp_2479_:
{
lean_object* v___x_2481_; lean_object* v___x_2482_; 
v___x_2481_ = lean_unsigned_to_nat(1u);
v___x_2482_ = lean_nat_add(v_a_2472_, v___x_2481_);
lean_dec(v_a_2472_);
v_a_2472_ = v___x_2482_;
v_b_2473_ = v_a_2480_;
goto _start;
}
v___jp_2484_:
{
if (lean_obj_tag(v___y_2485_) == 0)
{
lean_object* v_a_2486_; lean_object* v___x_2488_; uint8_t v_isShared_2489_; uint8_t v_isSharedCheck_2495_; 
v_a_2486_ = lean_ctor_get(v___y_2485_, 0);
v_isSharedCheck_2495_ = !lean_is_exclusive(v___y_2485_);
if (v_isSharedCheck_2495_ == 0)
{
v___x_2488_ = v___y_2485_;
v_isShared_2489_ = v_isSharedCheck_2495_;
goto v_resetjp_2487_;
}
else
{
lean_inc(v_a_2486_);
lean_dec(v___y_2485_);
v___x_2488_ = lean_box(0);
v_isShared_2489_ = v_isSharedCheck_2495_;
goto v_resetjp_2487_;
}
v_resetjp_2487_:
{
if (lean_obj_tag(v_a_2486_) == 0)
{
lean_object* v_a_2490_; lean_object* v___x_2492_; 
lean_dec(v_a_2472_);
lean_dec_ref(v_e_2467_);
v_a_2490_ = lean_ctor_get(v_a_2486_, 0);
lean_inc(v_a_2490_);
lean_dec_ref_known(v_a_2486_, 1);
if (v_isShared_2489_ == 0)
{
lean_ctor_set(v___x_2488_, 0, v_a_2490_);
v___x_2492_ = v___x_2488_;
goto v_reusejp_2491_;
}
else
{
lean_object* v_reuseFailAlloc_2493_; 
v_reuseFailAlloc_2493_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2493_, 0, v_a_2490_);
v___x_2492_ = v_reuseFailAlloc_2493_;
goto v_reusejp_2491_;
}
v_reusejp_2491_:
{
return v___x_2492_;
}
}
else
{
lean_object* v_a_2494_; 
lean_del_object(v___x_2488_);
v_a_2494_ = lean_ctor_get(v_a_2486_, 0);
lean_inc(v_a_2494_);
lean_dec_ref_known(v_a_2486_, 1);
v_a_2480_ = v_a_2494_;
goto v___jp_2479_;
}
}
}
else
{
lean_object* v_a_2496_; lean_object* v___x_2498_; uint8_t v_isShared_2499_; uint8_t v_isSharedCheck_2503_; 
lean_dec(v_a_2472_);
lean_dec_ref(v_e_2467_);
v_a_2496_ = lean_ctor_get(v___y_2485_, 0);
v_isSharedCheck_2503_ = !lean_is_exclusive(v___y_2485_);
if (v_isSharedCheck_2503_ == 0)
{
v___x_2498_ = v___y_2485_;
v_isShared_2499_ = v_isSharedCheck_2503_;
goto v_resetjp_2497_;
}
else
{
lean_inc(v_a_2496_);
lean_dec(v___y_2485_);
v___x_2498_ = lean_box(0);
v_isShared_2499_ = v_isSharedCheck_2503_;
goto v_resetjp_2497_;
}
v_resetjp_2497_:
{
lean_object* v___x_2501_; 
if (v_isShared_2499_ == 0)
{
v___x_2501_ = v___x_2498_;
goto v_reusejp_2500_;
}
else
{
lean_object* v_reuseFailAlloc_2502_; 
v_reuseFailAlloc_2502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2502_, 0, v_a_2496_);
v___x_2501_ = v_reuseFailAlloc_2502_;
goto v_reusejp_2500_;
}
v_reusejp_2500_:
{
return v___x_2501_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___boxed(lean_object* v_val_2714_, lean_object* v_val_2715_, lean_object* v_upperBound_2716_, lean_object* v_args_2717_, lean_object* v_e_2718_, lean_object* v_next_2719_, lean_object* v_params_2720_, lean_object* v___x_2721_, lean_object* v___x_2722_, lean_object* v_a_2723_, lean_object* v_b_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_, lean_object* v___y_2729_){
_start:
{
lean_object* v_res_2730_; 
v_res_2730_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg(v_val_2714_, v_val_2715_, v_upperBound_2716_, v_args_2717_, v_e_2718_, v_next_2719_, v_params_2720_, v___x_2721_, v___x_2722_, v_a_2723_, v_b_2724_, v___y_2725_, v___y_2726_, v___y_2727_, v___y_2728_);
lean_dec(v___y_2728_);
lean_dec_ref(v___y_2727_);
lean_dec(v___y_2726_);
lean_dec_ref(v___y_2725_);
lean_dec(v___x_2722_);
lean_dec(v___x_2721_);
lean_dec_ref(v_params_2720_);
lean_dec(v_next_2719_);
lean_dec_ref(v_args_2717_);
lean_dec(v_upperBound_2716_);
lean_dec(v_val_2715_);
lean_dec(v_val_2714_);
return v_res_2730_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1(lean_object* v_preDefs_2733_, lean_object* v___x_2734_, lean_object* v___x_2735_, lean_object* v_val_2736_, lean_object* v_a_2737_, lean_object* v_params_2738_, lean_object* v___x_2739_, lean_object* v___x_2740_, lean_object* v___x_2741_, lean_object* v_e_2742_, lean_object* v___y_2743_, lean_object* v___y_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_){
_start:
{
lean_object* v_f_2749_; lean_object* v_args_2750_; lean_object* v___x_2779_; uint8_t v___x_2780_; 
v___x_2779_ = l_Lean_Expr_getAppFn(v_e_2742_);
v___x_2780_ = l_Lean_Expr_isApp(v_e_2742_);
if (v___x_2780_ == 0)
{
lean_object* v___x_2781_; 
v___x_2781_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8___lam__1___closed__0));
v_f_2749_ = v___x_2779_;
v_args_2750_ = v___x_2781_;
goto v___jp_2748_;
}
else
{
lean_object* v___x_2782_; lean_object* v___x_2783_; 
v___x_2782_ = l_Lean_Expr_getAppNumArgs(v_e_2742_);
v___x_2783_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2782_, v_e_2742_);
lean_dec(v___x_2782_);
v_f_2749_ = v___x_2779_;
v_args_2750_ = v___x_2783_;
goto v___jp_2748_;
}
v___jp_2748_:
{
uint8_t v___x_2751_; 
v___x_2751_ = l_Lean_Expr_isConst(v_f_2749_);
if (v___x_2751_ == 0)
{
lean_object* v___x_2752_; lean_object* v___x_2753_; 
lean_dec_ref(v_args_2750_);
lean_dec_ref(v_f_2749_);
lean_dec_ref(v_e_2742_);
v___x_2752_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___closed__0));
v___x_2753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2753_, 0, v___x_2752_);
return v___x_2753_;
}
else
{
lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; 
v___x_2754_ = l_Lean_Expr_constName_x21(v_f_2749_);
lean_dec_ref(v_f_2749_);
v___x_2755_ = lean_unsigned_to_nat(0u);
v___x_2756_ = l_Array_findIdx_x3f_loop___at___00Lean_Elab_getFixedParamsInfo_spec__3(v___x_2754_, v_preDefs_2733_, v___x_2755_);
lean_dec(v___x_2754_);
if (lean_obj_tag(v___x_2756_) == 1)
{
lean_object* v_val_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; 
v_val_2757_ = lean_ctor_get(v___x_2756_, 0);
lean_inc(v_val_2757_);
lean_dec_ref_known(v___x_2756_, 1);
v___x_2758_ = lean_array_get_borrowed(v___x_2734_, v___x_2735_, v_val_2757_);
v___x_2759_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg(v_val_2736_, v_val_2757_, v___x_2758_, v_args_2750_, v_e_2742_, v_a_2737_, v_params_2738_, v___x_2739_, v___x_2740_, v___x_2755_, v___x_2741_, v___y_2743_, v___y_2744_, v___y_2745_, v___y_2746_);
lean_dec_ref(v_args_2750_);
lean_dec(v_val_2757_);
if (lean_obj_tag(v___x_2759_) == 0)
{
lean_object* v___x_2761_; uint8_t v_isShared_2762_; uint8_t v_isSharedCheck_2767_; 
v_isSharedCheck_2767_ = !lean_is_exclusive(v___x_2759_);
if (v_isSharedCheck_2767_ == 0)
{
lean_object* v_unused_2768_; 
v_unused_2768_ = lean_ctor_get(v___x_2759_, 0);
lean_dec(v_unused_2768_);
v___x_2761_ = v___x_2759_;
v_isShared_2762_ = v_isSharedCheck_2767_;
goto v_resetjp_2760_;
}
else
{
lean_dec(v___x_2759_);
v___x_2761_ = lean_box(0);
v_isShared_2762_ = v_isSharedCheck_2767_;
goto v_resetjp_2760_;
}
v_resetjp_2760_:
{
lean_object* v___x_2763_; lean_object* v___x_2765_; 
v___x_2763_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___closed__0));
if (v_isShared_2762_ == 0)
{
lean_ctor_set(v___x_2761_, 0, v___x_2763_);
v___x_2765_ = v___x_2761_;
goto v_reusejp_2764_;
}
else
{
lean_object* v_reuseFailAlloc_2766_; 
v_reuseFailAlloc_2766_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2766_, 0, v___x_2763_);
v___x_2765_ = v_reuseFailAlloc_2766_;
goto v_reusejp_2764_;
}
v_reusejp_2764_:
{
return v___x_2765_;
}
}
}
else
{
lean_object* v_a_2769_; lean_object* v___x_2771_; uint8_t v_isShared_2772_; uint8_t v_isSharedCheck_2776_; 
v_a_2769_ = lean_ctor_get(v___x_2759_, 0);
v_isSharedCheck_2776_ = !lean_is_exclusive(v___x_2759_);
if (v_isSharedCheck_2776_ == 0)
{
v___x_2771_ = v___x_2759_;
v_isShared_2772_ = v_isSharedCheck_2776_;
goto v_resetjp_2770_;
}
else
{
lean_inc(v_a_2769_);
lean_dec(v___x_2759_);
v___x_2771_ = lean_box(0);
v_isShared_2772_ = v_isSharedCheck_2776_;
goto v_resetjp_2770_;
}
v_resetjp_2770_:
{
lean_object* v___x_2774_; 
if (v_isShared_2772_ == 0)
{
v___x_2774_ = v___x_2771_;
goto v_reusejp_2773_;
}
else
{
lean_object* v_reuseFailAlloc_2775_; 
v_reuseFailAlloc_2775_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2775_, 0, v_a_2769_);
v___x_2774_ = v_reuseFailAlloc_2775_;
goto v_reusejp_2773_;
}
v_reusejp_2773_:
{
return v___x_2774_;
}
}
}
}
else
{
lean_object* v___x_2777_; lean_object* v___x_2778_; 
lean_dec(v___x_2756_);
lean_dec_ref(v_args_2750_);
lean_dec_ref(v_e_2742_);
v___x_2777_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___closed__0));
v___x_2778_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2778_, 0, v___x_2777_);
return v___x_2778_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___boxed(lean_object* v_preDefs_2784_, lean_object* v___x_2785_, lean_object* v___x_2786_, lean_object* v_val_2787_, lean_object* v_a_2788_, lean_object* v_params_2789_, lean_object* v___x_2790_, lean_object* v___x_2791_, lean_object* v___x_2792_, lean_object* v_e_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_){
_start:
{
lean_object* v_res_2799_; 
v_res_2799_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1(v_preDefs_2784_, v___x_2785_, v___x_2786_, v_val_2787_, v_a_2788_, v_params_2789_, v___x_2790_, v___x_2791_, v___x_2792_, v_e_2793_, v___y_2794_, v___y_2795_, v___y_2796_, v___y_2797_);
lean_dec(v___y_2797_);
lean_dec_ref(v___y_2796_);
lean_dec(v___y_2795_);
lean_dec_ref(v___y_2794_);
lean_dec(v___x_2791_);
lean_dec(v___x_2790_);
lean_dec_ref(v_params_2789_);
lean_dec(v_a_2788_);
lean_dec(v_val_2787_);
lean_dec_ref(v___x_2786_);
lean_dec(v___x_2785_);
lean_dec_ref(v_preDefs_2784_);
return v_res_2799_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__3(void){
_start:
{
lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; 
v___x_2803_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__2));
v___x_2804_ = lean_unsigned_to_nat(6u);
v___x_2805_ = lean_unsigned_to_nat(201u);
v___x_2806_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__1));
v___x_2807_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_2808_ = l_mkPanicMessageWithDecl(v___x_2807_, v___x_2806_, v___x_2805_, v___x_2804_, v___x_2803_);
return v___x_2808_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2(lean_object* v___x_2809_, lean_object* v___x_2810_, lean_object* v_a_2811_, lean_object* v_preDefs_2812_, lean_object* v_val_2813_, lean_object* v___x_2814_, lean_object* v___f_2815_, lean_object* v_params_2816_, lean_object* v_body_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_){
_start:
{
lean_object* v___x_2823_; lean_object* v___x_2824_; uint8_t v___x_2825_; 
v___x_2823_ = lean_array_get_size(v_params_2816_);
v___x_2824_ = lean_array_get(v___x_2809_, v___x_2810_, v_a_2811_);
v___x_2825_ = lean_nat_dec_eq(v___x_2823_, v___x_2824_);
if (v___x_2825_ == 0)
{
lean_object* v___x_2826_; lean_object* v___x_2827_; 
lean_dec(v___x_2824_);
lean_dec_ref(v_body_2817_);
lean_dec_ref(v_params_2816_);
lean_dec_ref(v___f_2815_);
lean_dec(v_val_2813_);
lean_dec_ref(v_preDefs_2812_);
lean_dec(v_a_2811_);
lean_dec_ref(v___x_2810_);
lean_dec(v___x_2809_);
v___x_2826_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__3, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__3);
v___x_2827_ = l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6(v___x_2826_, v___y_2818_, v___y_2819_, v___y_2820_, v___y_2821_);
return v___x_2827_;
}
else
{
lean_object* v___f_2828_; uint8_t v___x_2829_; lean_object* v___x_2830_; 
v___f_2828_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__1___boxed), 15, 9);
lean_closure_set(v___f_2828_, 0, v_preDefs_2812_);
lean_closure_set(v___f_2828_, 1, v___x_2809_);
lean_closure_set(v___f_2828_, 2, v___x_2810_);
lean_closure_set(v___f_2828_, 3, v_val_2813_);
lean_closure_set(v___f_2828_, 4, v_a_2811_);
lean_closure_set(v___f_2828_, 5, v_params_2816_);
lean_closure_set(v___f_2828_, 6, v___x_2823_);
lean_closure_set(v___f_2828_, 7, v___x_2824_);
lean_closure_set(v___f_2828_, 8, v___x_2814_);
v___x_2829_ = 0;
v___x_2830_ = l_Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7(v_body_2817_, v___f_2828_, v___f_2815_, v___x_2829_, v___x_2825_, v___y_2818_, v___y_2819_, v___y_2820_, v___y_2821_);
if (lean_obj_tag(v___x_2830_) == 0)
{
lean_object* v___x_2832_; uint8_t v_isShared_2833_; uint8_t v_isSharedCheck_2837_; 
v_isSharedCheck_2837_ = !lean_is_exclusive(v___x_2830_);
if (v_isSharedCheck_2837_ == 0)
{
lean_object* v_unused_2838_; 
v_unused_2838_ = lean_ctor_get(v___x_2830_, 0);
lean_dec(v_unused_2838_);
v___x_2832_ = v___x_2830_;
v_isShared_2833_ = v_isSharedCheck_2837_;
goto v_resetjp_2831_;
}
else
{
lean_dec(v___x_2830_);
v___x_2832_ = lean_box(0);
v_isShared_2833_ = v_isSharedCheck_2837_;
goto v_resetjp_2831_;
}
v_resetjp_2831_:
{
lean_object* v___x_2835_; 
if (v_isShared_2833_ == 0)
{
lean_ctor_set(v___x_2832_, 0, v___x_2814_);
v___x_2835_ = v___x_2832_;
goto v_reusejp_2834_;
}
else
{
lean_object* v_reuseFailAlloc_2836_; 
v_reuseFailAlloc_2836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2836_, 0, v___x_2814_);
v___x_2835_ = v_reuseFailAlloc_2836_;
goto v_reusejp_2834_;
}
v_reusejp_2834_:
{
return v___x_2835_;
}
}
}
else
{
lean_object* v_a_2839_; lean_object* v___x_2841_; uint8_t v_isShared_2842_; uint8_t v_isSharedCheck_2846_; 
v_a_2839_ = lean_ctor_get(v___x_2830_, 0);
v_isSharedCheck_2846_ = !lean_is_exclusive(v___x_2830_);
if (v_isSharedCheck_2846_ == 0)
{
v___x_2841_ = v___x_2830_;
v_isShared_2842_ = v_isSharedCheck_2846_;
goto v_resetjp_2840_;
}
else
{
lean_inc(v_a_2839_);
lean_dec(v___x_2830_);
v___x_2841_ = lean_box(0);
v_isShared_2842_ = v_isSharedCheck_2846_;
goto v_resetjp_2840_;
}
v_resetjp_2840_:
{
lean_object* v___x_2844_; 
if (v_isShared_2842_ == 0)
{
v___x_2844_ = v___x_2841_;
goto v_reusejp_2843_;
}
else
{
lean_object* v_reuseFailAlloc_2845_; 
v_reuseFailAlloc_2845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2845_, 0, v_a_2839_);
v___x_2844_ = v_reuseFailAlloc_2845_;
goto v_reusejp_2843_;
}
v_reusejp_2843_:
{
return v___x_2844_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___boxed(lean_object* v___x_2847_, lean_object* v___x_2848_, lean_object* v_a_2849_, lean_object* v_preDefs_2850_, lean_object* v_val_2851_, lean_object* v___x_2852_, lean_object* v___f_2853_, lean_object* v_params_2854_, lean_object* v_body_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_){
_start:
{
lean_object* v_res_2861_; 
v_res_2861_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2(v___x_2847_, v___x_2848_, v_a_2849_, v_preDefs_2850_, v_val_2851_, v___x_2852_, v___f_2853_, v_params_2854_, v_body_2855_, v___y_2856_, v___y_2857_, v___y_2858_, v___y_2859_);
lean_dec(v___y_2859_);
lean_dec_ref(v___y_2858_);
lean_dec(v___y_2857_);
lean_dec_ref(v___y_2856_);
return v_res_2861_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg(lean_object* v___x_2863_, lean_object* v_preDefs_2864_, lean_object* v_val_2865_, lean_object* v_upperBound_2866_, lean_object* v_a_2867_, lean_object* v_b_2868_, lean_object* v___y_2869_, lean_object* v___y_2870_, lean_object* v___y_2871_, lean_object* v___y_2872_){
_start:
{
uint8_t v___x_2874_; 
v___x_2874_ = lean_nat_dec_lt(v_a_2867_, v_upperBound_2866_);
if (v___x_2874_ == 0)
{
lean_object* v___x_2875_; 
lean_dec(v_a_2867_);
lean_dec(v_val_2865_);
lean_dec_ref(v_preDefs_2864_);
lean_dec_ref(v___x_2863_);
v___x_2875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2875_, 0, v_b_2868_);
return v___x_2875_;
}
else
{
lean_object* v___x_2876_; lean_object* v_value_2877_; lean_object* v___f_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___f_2881_; uint8_t v___x_2882_; lean_object* v___x_2883_; 
v___x_2876_ = lean_array_fget_borrowed(v_preDefs_2864_, v_a_2867_);
v_value_2877_ = lean_ctor_get(v___x_2876_, 7);
v___f_2878_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___closed__0));
v___x_2879_ = lean_unsigned_to_nat(0u);
v___x_2880_ = lean_box(0);
lean_inc(v_val_2865_);
lean_inc_ref(v_preDefs_2864_);
lean_inc(v_a_2867_);
lean_inc_ref(v___x_2863_);
v___f_2881_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___boxed), 14, 7);
lean_closure_set(v___f_2881_, 0, v___x_2879_);
lean_closure_set(v___f_2881_, 1, v___x_2863_);
lean_closure_set(v___f_2881_, 2, v_a_2867_);
lean_closure_set(v___f_2881_, 3, v_preDefs_2864_);
lean_closure_set(v___f_2881_, 4, v_val_2865_);
lean_closure_set(v___f_2881_, 5, v___x_2880_);
lean_closure_set(v___f_2881_, 6, v___f_2878_);
v___x_2882_ = 0;
lean_inc_ref(v_value_2877_);
v___x_2883_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(v_value_2877_, v___f_2881_, v___x_2882_, v___y_2869_, v___y_2870_, v___y_2871_, v___y_2872_);
if (lean_obj_tag(v___x_2883_) == 0)
{
lean_object* v___x_2884_; lean_object* v___x_2885_; 
lean_dec_ref_known(v___x_2883_, 1);
v___x_2884_ = lean_unsigned_to_nat(1u);
v___x_2885_ = lean_nat_add(v_a_2867_, v___x_2884_);
lean_dec(v_a_2867_);
v_a_2867_ = v___x_2885_;
v_b_2868_ = v___x_2880_;
goto _start;
}
else
{
lean_dec(v_a_2867_);
lean_dec(v_val_2865_);
lean_dec_ref(v_preDefs_2864_);
lean_dec_ref(v___x_2863_);
return v___x_2883_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___boxed(lean_object* v___x_2887_, lean_object* v_preDefs_2888_, lean_object* v_val_2889_, lean_object* v_upperBound_2890_, lean_object* v_a_2891_, lean_object* v_b_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_){
_start:
{
lean_object* v_res_2898_; 
v_res_2898_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg(v___x_2887_, v_preDefs_2888_, v_val_2889_, v_upperBound_2890_, v_a_2891_, v_b_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_);
lean_dec(v___y_2896_);
lean_dec_ref(v___y_2895_);
lean_dec(v___y_2894_);
lean_dec_ref(v___y_2893_);
lean_dec(v_upperBound_2890_);
return v_res_2898_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__1(size_t v_sz_2899_, size_t v_i_2900_, lean_object* v_bs_2901_){
_start:
{
uint8_t v___x_2902_; 
v___x_2902_ = lean_usize_dec_lt(v_i_2900_, v_sz_2899_);
if (v___x_2902_ == 0)
{
return v_bs_2901_;
}
else
{
lean_object* v_v_2903_; lean_object* v___x_2904_; lean_object* v_bs_x27_2905_; lean_object* v___x_2906_; size_t v___x_2907_; size_t v___x_2908_; lean_object* v___x_2909_; 
v_v_2903_ = lean_array_uget(v_bs_2901_, v_i_2900_);
v___x_2904_ = lean_unsigned_to_nat(0u);
v_bs_x27_2905_ = lean_array_uset(v_bs_2901_, v_i_2900_, v___x_2904_);
v___x_2906_ = lean_array_get_size(v_v_2903_);
lean_dec(v_v_2903_);
v___x_2907_ = ((size_t)1ULL);
v___x_2908_ = lean_usize_add(v_i_2900_, v___x_2907_);
v___x_2909_ = lean_array_uset(v_bs_x27_2905_, v_i_2900_, v___x_2906_);
v_i_2900_ = v___x_2908_;
v_bs_2901_ = v___x_2909_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__1___boxed(lean_object* v_sz_2911_, lean_object* v_i_2912_, lean_object* v_bs_2913_){
_start:
{
size_t v_sz_boxed_2914_; size_t v_i_boxed_2915_; lean_object* v_res_2916_; 
v_sz_boxed_2914_ = lean_unbox_usize(v_sz_2911_);
lean_dec(v_sz_2911_);
v_i_boxed_2915_ = lean_unbox_usize(v_i_2912_);
lean_dec(v_i_2912_);
v_res_2916_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__1(v_sz_boxed_2914_, v_i_boxed_2915_, v_bs_2913_);
return v_res_2916_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__0(size_t v_sz_2917_, size_t v_i_2918_, lean_object* v_bs_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_){
_start:
{
uint8_t v___x_2925_; 
v___x_2925_ = lean_usize_dec_lt(v_i_2918_, v_sz_2917_);
if (v___x_2925_ == 0)
{
lean_object* v___x_2926_; 
v___x_2926_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2926_, 0, v_bs_2919_);
return v___x_2926_;
}
else
{
lean_object* v_v_2927_; lean_object* v_value_2928_; lean_object* v___x_2929_; lean_object* v_bs_x27_2930_; lean_object* v___x_2931_; 
v_v_2927_ = lean_array_uget_borrowed(v_bs_2919_, v_i_2918_);
v_value_2928_ = lean_ctor_get(v_v_2927_, 7);
lean_inc_ref(v_value_2928_);
v___x_2929_ = lean_unsigned_to_nat(0u);
v_bs_x27_2930_ = lean_array_uset(v_bs_2919_, v_i_2918_, v___x_2929_);
v___x_2931_ = l_Lean_Elab_getParamRevDeps(v_value_2928_, v___y_2920_, v___y_2921_, v___y_2922_, v___y_2923_);
if (lean_obj_tag(v___x_2931_) == 0)
{
lean_object* v_a_2932_; size_t v___x_2933_; size_t v___x_2934_; lean_object* v___x_2935_; 
v_a_2932_ = lean_ctor_get(v___x_2931_, 0);
lean_inc(v_a_2932_);
lean_dec_ref_known(v___x_2931_, 1);
v___x_2933_ = ((size_t)1ULL);
v___x_2934_ = lean_usize_add(v_i_2918_, v___x_2933_);
v___x_2935_ = lean_array_uset(v_bs_x27_2930_, v_i_2918_, v_a_2932_);
v_i_2918_ = v___x_2934_;
v_bs_2919_ = v___x_2935_;
goto _start;
}
else
{
lean_object* v_a_2937_; lean_object* v___x_2939_; uint8_t v_isShared_2940_; uint8_t v_isSharedCheck_2944_; 
lean_dec_ref(v_bs_x27_2930_);
v_a_2937_ = lean_ctor_get(v___x_2931_, 0);
v_isSharedCheck_2944_ = !lean_is_exclusive(v___x_2931_);
if (v_isSharedCheck_2944_ == 0)
{
v___x_2939_ = v___x_2931_;
v_isShared_2940_ = v_isSharedCheck_2944_;
goto v_resetjp_2938_;
}
else
{
lean_inc(v_a_2937_);
lean_dec(v___x_2931_);
v___x_2939_ = lean_box(0);
v_isShared_2940_ = v_isSharedCheck_2944_;
goto v_resetjp_2938_;
}
v_resetjp_2938_:
{
lean_object* v___x_2942_; 
if (v_isShared_2940_ == 0)
{
v___x_2942_ = v___x_2939_;
goto v_reusejp_2941_;
}
else
{
lean_object* v_reuseFailAlloc_2943_; 
v_reuseFailAlloc_2943_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2943_, 0, v_a_2937_);
v___x_2942_ = v_reuseFailAlloc_2943_;
goto v_reusejp_2941_;
}
v_reusejp_2941_:
{
return v___x_2942_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__0___boxed(lean_object* v_sz_2945_, lean_object* v_i_2946_, lean_object* v_bs_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_, lean_object* v___y_2952_){
_start:
{
size_t v_sz_boxed_2953_; size_t v_i_boxed_2954_; lean_object* v_res_2955_; 
v_sz_boxed_2953_ = lean_unbox_usize(v_sz_2945_);
lean_dec(v_sz_2945_);
v_i_boxed_2954_ = lean_unbox_usize(v_i_2946_);
lean_dec(v_i_2946_);
v_res_2955_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__0(v_sz_boxed_2953_, v_i_boxed_2954_, v_bs_2947_, v___y_2948_, v___y_2949_, v___y_2950_, v___y_2951_);
lean_dec(v___y_2951_);
lean_dec_ref(v___y_2950_);
lean_dec(v___y_2949_);
lean_dec_ref(v___y_2948_);
return v_res_2955_;
}
}
static lean_object* _init_l_Lean_Elab_getFixedParamsInfo___closed__1(void){
_start:
{
lean_object* v___x_2957_; lean_object* v___x_2958_; 
v___x_2957_ = ((lean_object*)(l_Lean_Elab_getFixedParamsInfo___closed__0));
v___x_2958_ = l_Lean_stringToMessageData(v___x_2957_);
return v___x_2958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamsInfo(lean_object* v_preDefs_2959_, lean_object* v_a_2960_, lean_object* v_a_2961_, lean_object* v_a_2962_, lean_object* v_a_2963_){
_start:
{
size_t v_sz_2965_; size_t v___x_2966_; lean_object* v___x_2967_; 
v_sz_2965_ = lean_array_size(v_preDefs_2959_);
v___x_2966_ = ((size_t)0ULL);
lean_inc_ref(v_preDefs_2959_);
v___x_2967_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__0(v_sz_2965_, v___x_2966_, v_preDefs_2959_, v_a_2960_, v_a_2961_, v_a_2962_, v_a_2963_);
if (lean_obj_tag(v___x_2967_) == 0)
{
lean_object* v_a_2968_; size_t v_sz_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2972_; lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; 
v_a_2968_ = lean_ctor_get(v___x_2967_, 0);
lean_inc_n(v_a_2968_, 2);
lean_dec_ref_known(v___x_2967_, 1);
v_sz_2969_ = lean_array_size(v_a_2968_);
v___x_2970_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_getFixedParamsInfo_spec__1(v_sz_2969_, v___x_2966_, v_a_2968_);
v___x_2971_ = l_Lean_Elab_FixedParams_Info_init(v_a_2968_);
v___x_2972_ = lean_st_mk_ref(v___x_2971_);
v___x_2973_ = lean_st_ref_take(v___x_2972_);
v___x_2974_ = l_Lean_Elab_FixedParams_Info_addSelfCalls(v___x_2973_);
v___x_2975_ = lean_st_ref_put(v___x_2972_, v___x_2974_);
v___x_2976_ = lean_array_get_size(v_preDefs_2959_);
v___x_2977_ = lean_unsigned_to_nat(0u);
v___x_2978_ = lean_box(0);
lean_inc(v___x_2972_);
v___x_2979_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg(v___x_2970_, v_preDefs_2959_, v___x_2972_, v___x_2976_, v___x_2977_, v___x_2978_, v_a_2960_, v_a_2961_, v_a_2962_, v_a_2963_);
if (lean_obj_tag(v___x_2979_) == 0)
{
lean_object* v___x_2981_; uint8_t v_isShared_2982_; uint8_t v_isSharedCheck_3019_; 
v_isSharedCheck_3019_ = !lean_is_exclusive(v___x_2979_);
if (v_isSharedCheck_3019_ == 0)
{
lean_object* v_unused_3020_; 
v_unused_3020_ = lean_ctor_get(v___x_2979_, 0);
lean_dec(v_unused_3020_);
v___x_2981_ = v___x_2979_;
v_isShared_2982_ = v_isSharedCheck_3019_;
goto v_resetjp_2980_;
}
else
{
lean_dec(v___x_2979_);
v___x_2981_ = lean_box(0);
v_isShared_2982_ = v_isSharedCheck_3019_;
goto v_resetjp_2980_;
}
v_resetjp_2980_:
{
lean_object* v___x_2983_; lean_object* v_toCold_2984_; lean_object* v_options_2985_; uint8_t v_hasTrace_2986_; 
v___x_2983_ = lean_st_ref_get(v___x_2972_);
lean_dec(v___x_2972_);
v_toCold_2984_ = lean_ctor_get(v_a_2962_, 0);
v_options_2985_ = lean_ctor_get(v_toCold_2984_, 2);
v_hasTrace_2986_ = lean_ctor_get_uint8(v_options_2985_, sizeof(void*)*1);
if (v_hasTrace_2986_ == 0)
{
lean_object* v___x_2988_; 
if (v_isShared_2982_ == 0)
{
lean_ctor_set(v___x_2981_, 0, v___x_2983_);
v___x_2988_ = v___x_2981_;
goto v_reusejp_2987_;
}
else
{
lean_object* v_reuseFailAlloc_2989_; 
v_reuseFailAlloc_2989_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2989_, 0, v___x_2983_);
v___x_2988_ = v_reuseFailAlloc_2989_;
goto v_reusejp_2987_;
}
v_reusejp_2987_:
{
return v___x_2988_;
}
}
else
{
lean_object* v_inheritedTraceOptions_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; uint8_t v___x_2993_; 
v_inheritedTraceOptions_2990_ = lean_ctor_get(v_toCold_2984_, 11);
v___x_2991_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_2992_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__6);
v___x_2993_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2990_, v_options_2985_, v___x_2992_);
if (v___x_2993_ == 0)
{
lean_object* v___x_2995_; 
if (v_isShared_2982_ == 0)
{
lean_ctor_set(v___x_2981_, 0, v___x_2983_);
v___x_2995_ = v___x_2981_;
goto v_reusejp_2994_;
}
else
{
lean_object* v_reuseFailAlloc_2996_; 
v_reuseFailAlloc_2996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2996_, 0, v___x_2983_);
v___x_2995_ = v_reuseFailAlloc_2996_;
goto v_reusejp_2994_;
}
v_reusejp_2994_:
{
return v___x_2995_;
}
}
else
{
lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; 
lean_del_object(v___x_2981_);
v___x_2997_ = lean_obj_once(&l_Lean_Elab_getFixedParamsInfo___closed__1, &l_Lean_Elab_getFixedParamsInfo___closed__1_once, _init_l_Lean_Elab_getFixedParamsInfo___closed__1);
lean_inc(v___x_2983_);
v___x_2998_ = l_Lean_Elab_FixedParams_Info_format(v___x_2983_);
v___x_2999_ = l_Std_Format_indentD(v___x_2998_);
v___x_3000_ = l_Lean_MessageData_ofFormat(v___x_2999_);
v___x_3001_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3001_, 0, v___x_2997_);
lean_ctor_set(v___x_3001_, 1, v___x_3000_);
v___x_3002_ = l_Lean_addTrace___at___00Lean_Elab_getFixedParamsInfo_spec__2(v___x_2991_, v___x_3001_, v_a_2960_, v_a_2961_, v_a_2962_, v_a_2963_);
if (lean_obj_tag(v___x_3002_) == 0)
{
lean_object* v___x_3004_; uint8_t v_isShared_3005_; uint8_t v_isSharedCheck_3009_; 
v_isSharedCheck_3009_ = !lean_is_exclusive(v___x_3002_);
if (v_isSharedCheck_3009_ == 0)
{
lean_object* v_unused_3010_; 
v_unused_3010_ = lean_ctor_get(v___x_3002_, 0);
lean_dec(v_unused_3010_);
v___x_3004_ = v___x_3002_;
v_isShared_3005_ = v_isSharedCheck_3009_;
goto v_resetjp_3003_;
}
else
{
lean_dec(v___x_3002_);
v___x_3004_ = lean_box(0);
v_isShared_3005_ = v_isSharedCheck_3009_;
goto v_resetjp_3003_;
}
v_resetjp_3003_:
{
lean_object* v___x_3007_; 
if (v_isShared_3005_ == 0)
{
lean_ctor_set(v___x_3004_, 0, v___x_2983_);
v___x_3007_ = v___x_3004_;
goto v_reusejp_3006_;
}
else
{
lean_object* v_reuseFailAlloc_3008_; 
v_reuseFailAlloc_3008_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3008_, 0, v___x_2983_);
v___x_3007_ = v_reuseFailAlloc_3008_;
goto v_reusejp_3006_;
}
v_reusejp_3006_:
{
return v___x_3007_;
}
}
}
else
{
lean_object* v_a_3011_; lean_object* v___x_3013_; uint8_t v_isShared_3014_; uint8_t v_isSharedCheck_3018_; 
lean_dec(v___x_2983_);
v_a_3011_ = lean_ctor_get(v___x_3002_, 0);
v_isSharedCheck_3018_ = !lean_is_exclusive(v___x_3002_);
if (v_isSharedCheck_3018_ == 0)
{
v___x_3013_ = v___x_3002_;
v_isShared_3014_ = v_isSharedCheck_3018_;
goto v_resetjp_3012_;
}
else
{
lean_inc(v_a_3011_);
lean_dec(v___x_3002_);
v___x_3013_ = lean_box(0);
v_isShared_3014_ = v_isSharedCheck_3018_;
goto v_resetjp_3012_;
}
v_resetjp_3012_:
{
lean_object* v___x_3016_; 
if (v_isShared_3014_ == 0)
{
v___x_3016_ = v___x_3013_;
goto v_reusejp_3015_;
}
else
{
lean_object* v_reuseFailAlloc_3017_; 
v_reuseFailAlloc_3017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3017_, 0, v_a_3011_);
v___x_3016_ = v_reuseFailAlloc_3017_;
goto v_reusejp_3015_;
}
v_reusejp_3015_:
{
return v___x_3016_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3021_; lean_object* v___x_3023_; uint8_t v_isShared_3024_; uint8_t v_isSharedCheck_3028_; 
lean_dec(v___x_2972_);
v_a_3021_ = lean_ctor_get(v___x_2979_, 0);
v_isSharedCheck_3028_ = !lean_is_exclusive(v___x_2979_);
if (v_isSharedCheck_3028_ == 0)
{
v___x_3023_ = v___x_2979_;
v_isShared_3024_ = v_isSharedCheck_3028_;
goto v_resetjp_3022_;
}
else
{
lean_inc(v_a_3021_);
lean_dec(v___x_2979_);
v___x_3023_ = lean_box(0);
v_isShared_3024_ = v_isSharedCheck_3028_;
goto v_resetjp_3022_;
}
v_resetjp_3022_:
{
lean_object* v___x_3026_; 
if (v_isShared_3024_ == 0)
{
v___x_3026_ = v___x_3023_;
goto v_reusejp_3025_;
}
else
{
lean_object* v_reuseFailAlloc_3027_; 
v_reuseFailAlloc_3027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3027_, 0, v_a_3021_);
v___x_3026_ = v_reuseFailAlloc_3027_;
goto v_reusejp_3025_;
}
v_reusejp_3025_:
{
return v___x_3026_;
}
}
}
}
else
{
lean_object* v_a_3029_; lean_object* v___x_3031_; uint8_t v_isShared_3032_; uint8_t v_isSharedCheck_3036_; 
lean_dec_ref(v_preDefs_2959_);
v_a_3029_ = lean_ctor_get(v___x_2967_, 0);
v_isSharedCheck_3036_ = !lean_is_exclusive(v___x_2967_);
if (v_isSharedCheck_3036_ == 0)
{
v___x_3031_ = v___x_2967_;
v_isShared_3032_ = v_isSharedCheck_3036_;
goto v_resetjp_3030_;
}
else
{
lean_inc(v_a_3029_);
lean_dec(v___x_2967_);
v___x_3031_ = lean_box(0);
v_isShared_3032_ = v_isSharedCheck_3036_;
goto v_resetjp_3030_;
}
v_resetjp_3030_:
{
lean_object* v___x_3034_; 
if (v_isShared_3032_ == 0)
{
v___x_3034_ = v___x_3031_;
goto v_reusejp_3033_;
}
else
{
lean_object* v_reuseFailAlloc_3035_; 
v_reuseFailAlloc_3035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3035_, 0, v_a_3029_);
v___x_3034_ = v_reuseFailAlloc_3035_;
goto v_reusejp_3033_;
}
v_reusejp_3033_:
{
return v___x_3034_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamsInfo___boxed(lean_object* v_preDefs_3037_, lean_object* v_a_3038_, lean_object* v_a_3039_, lean_object* v_a_3040_, lean_object* v_a_3041_, lean_object* v_a_3042_){
_start:
{
lean_object* v_res_3043_; 
v_res_3043_ = l_Lean_Elab_getFixedParamsInfo(v_preDefs_3037_, v_a_3038_, v_a_3039_, v_a_3040_, v_a_3041_);
lean_dec(v_a_3041_);
lean_dec_ref(v_a_3040_);
lean_dec(v_a_3039_);
lean_dec_ref(v_a_3038_);
return v_res_3043_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4(lean_object* v_val_3044_, lean_object* v_val_3045_, lean_object* v_next_3046_, lean_object* v_next_3047_, lean_object* v___x_3048_, lean_object* v___x_3049_, lean_object* v_upperBound_3050_, lean_object* v_params_3051_, lean_object* v___x_3052_, lean_object* v_inst_3053_, lean_object* v_R_3054_, lean_object* v_a_3055_, uint8_t v_b_3056_, lean_object* v_c_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_, lean_object* v___y_3060_, lean_object* v___y_3061_){
_start:
{
lean_object* v___x_3063_; 
v___x_3063_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___redArg(v_val_3044_, v_val_3045_, v_next_3046_, v_next_3047_, v___x_3048_, v___x_3049_, v_upperBound_3050_, v_params_3051_, v___x_3052_, v_a_3055_, v_b_3056_, v___y_3058_, v___y_3059_, v___y_3060_, v___y_3061_);
return v___x_3063_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4___boxed(lean_object** _args){
lean_object* v_val_3064_ = _args[0];
lean_object* v_val_3065_ = _args[1];
lean_object* v_next_3066_ = _args[2];
lean_object* v_next_3067_ = _args[3];
lean_object* v___x_3068_ = _args[4];
lean_object* v___x_3069_ = _args[5];
lean_object* v_upperBound_3070_ = _args[6];
lean_object* v_params_3071_ = _args[7];
lean_object* v___x_3072_ = _args[8];
lean_object* v_inst_3073_ = _args[9];
lean_object* v_R_3074_ = _args[10];
lean_object* v_a_3075_ = _args[11];
lean_object* v_b_3076_ = _args[12];
lean_object* v_c_3077_ = _args[13];
lean_object* v___y_3078_ = _args[14];
lean_object* v___y_3079_ = _args[15];
lean_object* v___y_3080_ = _args[16];
lean_object* v___y_3081_ = _args[17];
lean_object* v___y_3082_ = _args[18];
_start:
{
uint8_t v_b_boxed_3083_; lean_object* v_res_3084_; 
v_b_boxed_3083_ = lean_unbox(v_b_3076_);
v_res_3084_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__4(v_val_3064_, v_val_3065_, v_next_3066_, v_next_3067_, v___x_3068_, v___x_3069_, v_upperBound_3070_, v_params_3071_, v___x_3072_, v_inst_3073_, v_R_3074_, v_a_3075_, v_b_boxed_3083_, v_c_3077_, v___y_3078_, v___y_3079_, v___y_3080_, v___y_3081_);
lean_dec(v___y_3081_);
lean_dec_ref(v___y_3080_);
lean_dec(v___y_3079_);
lean_dec_ref(v___y_3078_);
lean_dec_ref(v_params_3071_);
lean_dec(v_upperBound_3070_);
lean_dec(v___x_3069_);
lean_dec(v___x_3068_);
lean_dec(v_next_3067_);
lean_dec(v_val_3065_);
lean_dec(v_val_3064_);
return v_res_3084_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5(lean_object* v_val_3085_, lean_object* v_val_3086_, lean_object* v_upperBound_3087_, lean_object* v_args_3088_, lean_object* v_e_3089_, lean_object* v_next_3090_, lean_object* v_params_3091_, lean_object* v___x_3092_, lean_object* v___x_3093_, lean_object* v_inst_3094_, lean_object* v_R_3095_, lean_object* v_a_3096_, lean_object* v_b_3097_, lean_object* v_c_3098_, lean_object* v___y_3099_, lean_object* v___y_3100_, lean_object* v___y_3101_, lean_object* v___y_3102_){
_start:
{
lean_object* v___x_3104_; 
v___x_3104_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg(v_val_3085_, v_val_3086_, v_upperBound_3087_, v_args_3088_, v_e_3089_, v_next_3090_, v_params_3091_, v___x_3092_, v___x_3093_, v_a_3096_, v_b_3097_, v___y_3099_, v___y_3100_, v___y_3101_, v___y_3102_);
return v___x_3104_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___boxed(lean_object** _args){
lean_object* v_val_3105_ = _args[0];
lean_object* v_val_3106_ = _args[1];
lean_object* v_upperBound_3107_ = _args[2];
lean_object* v_args_3108_ = _args[3];
lean_object* v_e_3109_ = _args[4];
lean_object* v_next_3110_ = _args[5];
lean_object* v_params_3111_ = _args[6];
lean_object* v___x_3112_ = _args[7];
lean_object* v___x_3113_ = _args[8];
lean_object* v_inst_3114_ = _args[9];
lean_object* v_R_3115_ = _args[10];
lean_object* v_a_3116_ = _args[11];
lean_object* v_b_3117_ = _args[12];
lean_object* v_c_3118_ = _args[13];
lean_object* v___y_3119_ = _args[14];
lean_object* v___y_3120_ = _args[15];
lean_object* v___y_3121_ = _args[16];
lean_object* v___y_3122_ = _args[17];
lean_object* v___y_3123_ = _args[18];
_start:
{
lean_object* v_res_3124_; 
v_res_3124_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5(v_val_3105_, v_val_3106_, v_upperBound_3107_, v_args_3108_, v_e_3109_, v_next_3110_, v_params_3111_, v___x_3112_, v___x_3113_, v_inst_3114_, v_R_3115_, v_a_3116_, v_b_3117_, v_c_3118_, v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_);
lean_dec(v___y_3122_);
lean_dec_ref(v___y_3121_);
lean_dec(v___y_3120_);
lean_dec_ref(v___y_3119_);
lean_dec(v___x_3113_);
lean_dec(v___x_3112_);
lean_dec_ref(v_params_3111_);
lean_dec(v_next_3110_);
lean_dec_ref(v_args_3108_);
lean_dec(v_upperBound_3107_);
lean_dec(v_val_3106_);
lean_dec(v_val_3105_);
return v_res_3124_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8(lean_object* v___x_3125_, lean_object* v_preDefs_3126_, lean_object* v_val_3127_, lean_object* v_upperBound_3128_, lean_object* v_inst_3129_, lean_object* v_R_3130_, lean_object* v_a_3131_, lean_object* v_b_3132_, lean_object* v_c_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_){
_start:
{
lean_object* v___x_3139_; 
v___x_3139_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg(v___x_3125_, v_preDefs_3126_, v_val_3127_, v_upperBound_3128_, v_a_3131_, v_b_3132_, v___y_3134_, v___y_3135_, v___y_3136_, v___y_3137_);
return v___x_3139_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___boxed(lean_object* v___x_3140_, lean_object* v_preDefs_3141_, lean_object* v_val_3142_, lean_object* v_upperBound_3143_, lean_object* v_inst_3144_, lean_object* v_R_3145_, lean_object* v_a_3146_, lean_object* v_b_3147_, lean_object* v_c_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_){
_start:
{
lean_object* v_res_3154_; 
v_res_3154_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8(v___x_3140_, v_preDefs_3141_, v_val_3142_, v_upperBound_3143_, v_inst_3144_, v_R_3145_, v_a_3146_, v_b_3147_, v_c_3148_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_);
lean_dec(v___y_3152_);
lean_dec_ref(v___y_3151_);
lean_dec(v___y_3150_);
lean_dec_ref(v___y_3149_);
lean_dec(v_upperBound_3143_);
return v_res_3154_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9(lean_object* v_00_u03b2_3155_, lean_object* v_m_3156_, lean_object* v_a_3157_){
_start:
{
lean_object* v___x_3158_; 
v___x_3158_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___redArg(v_m_3156_, v_a_3157_);
return v___x_3158_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9___boxed(lean_object* v_00_u03b2_3159_, lean_object* v_m_3160_, lean_object* v_a_3161_){
_start:
{
lean_object* v_res_3162_; 
v_res_3162_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9(v_00_u03b2_3159_, v_m_3160_, v_a_3161_);
lean_dec_ref(v_a_3161_);
lean_dec_ref(v_m_3160_);
return v_res_3162_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12(lean_object* v_upperBound_3163_, lean_object* v___x_3164_, lean_object* v_pre_3165_, lean_object* v_post_3166_, uint8_t v_usedLetOnly_3167_, uint8_t v_skipConstInApp_3168_, uint8_t v_skipInstances_3169_, lean_object* v___x_3170_, lean_object* v_inst_3171_, lean_object* v_R_3172_, lean_object* v_a_3173_, lean_object* v_b_3174_, lean_object* v_c_3175_, lean_object* v___y_3176_, lean_object* v___y_3177_, lean_object* v___y_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_){
_start:
{
lean_object* v___x_3182_; 
v___x_3182_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___redArg(v_upperBound_3163_, v___x_3164_, v_pre_3165_, v_post_3166_, v_usedLetOnly_3167_, v_skipConstInApp_3168_, v_skipInstances_3169_, v_a_3173_, v_b_3174_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_);
return v___x_3182_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12___boxed(lean_object** _args){
lean_object* v_upperBound_3183_ = _args[0];
lean_object* v___x_3184_ = _args[1];
lean_object* v_pre_3185_ = _args[2];
lean_object* v_post_3186_ = _args[3];
lean_object* v_usedLetOnly_3187_ = _args[4];
lean_object* v_skipConstInApp_3188_ = _args[5];
lean_object* v_skipInstances_3189_ = _args[6];
lean_object* v___x_3190_ = _args[7];
lean_object* v_inst_3191_ = _args[8];
lean_object* v_R_3192_ = _args[9];
lean_object* v_a_3193_ = _args[10];
lean_object* v_b_3194_ = _args[11];
lean_object* v_c_3195_ = _args[12];
lean_object* v___y_3196_ = _args[13];
lean_object* v___y_3197_ = _args[14];
lean_object* v___y_3198_ = _args[15];
lean_object* v___y_3199_ = _args[16];
lean_object* v___y_3200_ = _args[17];
lean_object* v___y_3201_ = _args[18];
_start:
{
uint8_t v_usedLetOnly_boxed_3202_; uint8_t v_skipConstInApp_boxed_3203_; uint8_t v_skipInstances_boxed_3204_; lean_object* v_res_3205_; 
v_usedLetOnly_boxed_3202_ = lean_unbox(v_usedLetOnly_3187_);
v_skipConstInApp_boxed_3203_ = lean_unbox(v_skipConstInApp_3188_);
v_skipInstances_boxed_3204_ = lean_unbox(v_skipInstances_3189_);
v_res_3205_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__12(v_upperBound_3183_, v___x_3184_, v_pre_3185_, v_post_3186_, v_usedLetOnly_boxed_3202_, v_skipConstInApp_boxed_3203_, v_skipInstances_boxed_3204_, v___x_3190_, v_inst_3191_, v_R_3192_, v_a_3193_, v_b_3194_, v_c_3195_, v___y_3196_, v___y_3197_, v___y_3198_, v___y_3199_, v___y_3200_);
lean_dec(v___y_3200_);
lean_dec_ref(v___y_3199_);
lean_dec(v___y_3198_);
lean_dec_ref(v___y_3197_);
lean_dec(v___y_3196_);
lean_dec(v___x_3190_);
lean_dec_ref(v___x_3184_);
lean_dec(v_upperBound_3183_);
return v_res_3205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16(lean_object* v_00_u03b1_3206_, lean_object* v_name_3207_, uint8_t v_bi_3208_, lean_object* v_type_3209_, lean_object* v_k_3210_, uint8_t v_kind_3211_, lean_object* v___y_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_){
_start:
{
lean_object* v___x_3218_; 
v___x_3218_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___redArg(v_name_3207_, v_bi_3208_, v_type_3209_, v_k_3210_, v_kind_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_, v___y_3216_);
return v___x_3218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16___boxed(lean_object* v_00_u03b1_3219_, lean_object* v_name_3220_, lean_object* v_bi_3221_, lean_object* v_type_3222_, lean_object* v_k_3223_, lean_object* v_kind_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_){
_start:
{
uint8_t v_bi_boxed_3231_; uint8_t v_kind_boxed_3232_; lean_object* v_res_3233_; 
v_bi_boxed_3231_ = lean_unbox(v_bi_3221_);
v_kind_boxed_3232_ = lean_unbox(v_kind_3224_);
v_res_3233_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__13_spec__16(v_00_u03b1_3219_, v_name_3220_, v_bi_boxed_3231_, v_type_3222_, v_k_3223_, v_kind_boxed_3232_, v___y_3225_, v___y_3226_, v___y_3227_, v___y_3228_, v___y_3229_);
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3228_);
lean_dec(v___y_3227_);
lean_dec_ref(v___y_3226_);
lean_dec(v___y_3225_);
return v_res_3233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19(lean_object* v_00_u03b1_3234_, lean_object* v_name_3235_, lean_object* v_type_3236_, lean_object* v_val_3237_, lean_object* v_k_3238_, uint8_t v_nondep_3239_, uint8_t v_kind_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_){
_start:
{
lean_object* v___x_3247_; 
v___x_3247_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___redArg(v_name_3235_, v_type_3236_, v_val_3237_, v_k_3238_, v_nondep_3239_, v_kind_3240_, v___y_3241_, v___y_3242_, v___y_3243_, v___y_3244_, v___y_3245_);
return v___x_3247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19___boxed(lean_object* v_00_u03b1_3248_, lean_object* v_name_3249_, lean_object* v_type_3250_, lean_object* v_val_3251_, lean_object* v_k_3252_, lean_object* v_nondep_3253_, lean_object* v_kind_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_){
_start:
{
uint8_t v_nondep_boxed_3261_; uint8_t v_kind_boxed_3262_; lean_object* v_res_3263_; 
v_nondep_boxed_3261_ = lean_unbox(v_nondep_3253_);
v_kind_boxed_3262_ = lean_unbox(v_kind_3254_);
v_res_3263_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__15_spec__19(v_00_u03b1_3248_, v_name_3249_, v_type_3250_, v_val_3251_, v_k_3252_, v_nondep_boxed_3261_, v_kind_boxed_3262_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_);
lean_dec(v___y_3259_);
lean_dec_ref(v___y_3258_);
lean_dec(v___y_3257_);
lean_dec_ref(v___y_3256_);
lean_dec(v___y_3255_);
return v_res_3263_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21(lean_object* v_00_u03b1_3264_, lean_object* v_ref_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_){
_start:
{
lean_object* v___x_3271_; 
v___x_3271_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___redArg(v_ref_3265_);
return v___x_3271_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21___boxed(lean_object* v_00_u03b1_3272_, lean_object* v_ref_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_){
_start:
{
lean_object* v_res_3279_; 
v_res_3279_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16_spec__21(v_00_u03b1_3272_, v_ref_3273_, v___y_3274_, v___y_3275_, v___y_3276_, v___y_3277_);
lean_dec(v___y_3277_);
lean_dec_ref(v___y_3276_);
lean_dec(v___y_3275_);
lean_dec_ref(v___y_3274_);
return v_res_3279_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16(lean_object* v_00_u03b1_3280_, lean_object* v_x_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_){
_start:
{
lean_object* v___x_3288_; 
v___x_3288_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___redArg(v_x_3281_, v___y_3282_, v___y_3283_, v___y_3284_, v___y_3285_, v___y_3286_);
return v___x_3288_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16___boxed(lean_object* v_00_u03b1_3289_, lean_object* v_x_3290_, lean_object* v___y_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_){
_start:
{
lean_object* v_res_3297_; 
v_res_3297_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__16(v_00_u03b1_3289_, v_x_3290_, v___y_3291_, v___y_3292_, v___y_3293_, v___y_3294_, v___y_3295_);
lean_dec(v___y_3295_);
lean_dec_ref(v___y_3294_);
lean_dec(v___y_3293_);
lean_dec_ref(v___y_3292_);
lean_dec(v___y_3291_);
return v_res_3297_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17(lean_object* v_00_u03b2_3298_, lean_object* v_m_3299_, lean_object* v_a_3300_, lean_object* v_b_3301_){
_start:
{
lean_object* v___x_3302_; 
v___x_3302_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17___redArg(v_m_3299_, v_a_3300_, v_b_3301_);
return v___x_3302_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11(lean_object* v_00_u03b2_3303_, lean_object* v_a_3304_, lean_object* v_x_3305_){
_start:
{
lean_object* v___x_3306_; 
v___x_3306_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___redArg(v_a_3304_, v_x_3305_);
return v___x_3306_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11___boxed(lean_object* v_00_u03b2_3307_, lean_object* v_a_3308_, lean_object* v_x_3309_){
_start:
{
lean_object* v_res_3310_; 
v_res_3310_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__9_spec__11(v_00_u03b2_3307_, v_a_3308_, v_x_3309_);
lean_dec(v_x_3309_);
lean_dec_ref(v_a_3308_);
return v_res_3310_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23(lean_object* v_00_u03b2_3311_, lean_object* v_a_3312_, lean_object* v_x_3313_){
_start:
{
uint8_t v___x_3314_; 
v___x_3314_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___redArg(v_a_3312_, v_x_3313_);
return v___x_3314_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23___boxed(lean_object* v_00_u03b2_3315_, lean_object* v_a_3316_, lean_object* v_x_3317_){
_start:
{
uint8_t v_res_3318_; lean_object* v_r_3319_; 
v_res_3318_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__23(v_00_u03b2_3315_, v_a_3316_, v_x_3317_);
lean_dec(v_x_3317_);
lean_dec_ref(v_a_3316_);
v_r_3319_ = lean_box(v_res_3318_);
return v_r_3319_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24(lean_object* v_00_u03b2_3320_, lean_object* v_data_3321_){
_start:
{
lean_object* v___x_3322_; 
v___x_3322_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24___redArg(v_data_3321_);
return v___x_3322_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25(lean_object* v_00_u03b2_3323_, lean_object* v_a_3324_, lean_object* v_b_3325_, lean_object* v_x_3326_){
_start:
{
lean_object* v___x_3327_; 
v___x_3327_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__25___redArg(v_a_3324_, v_b_3325_, v_x_3326_);
return v___x_3327_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25(lean_object* v_00_u03b2_3328_, lean_object* v_i_3329_, lean_object* v_source_3330_, lean_object* v_target_3331_){
_start:
{
lean_object* v___x_3332_; 
v___x_3332_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25___redArg(v_i_3329_, v_source_3330_, v_target_3331_);
return v___x_3332_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25_spec__26(lean_object* v_00_u03b2_3333_, lean_object* v_x_3334_, lean_object* v_x_3335_){
_start:
{
lean_object* v___x_3336_; 
v___x_3336_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Elab_getFixedParamsInfo_spec__7_spec__8_spec__17_spec__24_spec__25_spec__26___redArg(v_x_3334_, v_x_3335_);
return v___x_3336_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1(lean_object* v_x_3350_, lean_object* v_x_3351_){
_start:
{
if (lean_obj_tag(v_x_3350_) == 0)
{
lean_object* v___x_3352_; 
v___x_3352_ = ((lean_object*)(l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__1));
return v___x_3352_;
}
else
{
lean_object* v_val_3353_; lean_object* v___x_3355_; uint8_t v_isShared_3356_; uint8_t v_isSharedCheck_3364_; 
v_val_3353_ = lean_ctor_get(v_x_3350_, 0);
v_isSharedCheck_3364_ = !lean_is_exclusive(v_x_3350_);
if (v_isSharedCheck_3364_ == 0)
{
v___x_3355_ = v_x_3350_;
v_isShared_3356_ = v_isSharedCheck_3364_;
goto v_resetjp_3354_;
}
else
{
lean_inc(v_val_3353_);
lean_dec(v_x_3350_);
v___x_3355_ = lean_box(0);
v_isShared_3356_ = v_isSharedCheck_3364_;
goto v_resetjp_3354_;
}
v_resetjp_3354_:
{
lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3360_; 
v___x_3357_ = ((lean_object*)(l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___closed__3));
v___x_3358_ = l_Nat_reprFast(v_val_3353_);
lean_dec(v_val_3353_);
if (v_isShared_3356_ == 0)
{
lean_ctor_set_tag(v___x_3355_, 3);
lean_ctor_set(v___x_3355_, 0, v___x_3358_);
v___x_3360_ = v___x_3355_;
goto v_reusejp_3359_;
}
else
{
lean_object* v_reuseFailAlloc_3363_; 
v_reuseFailAlloc_3363_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3363_, 0, v___x_3358_);
v___x_3360_ = v_reuseFailAlloc_3363_;
goto v_reusejp_3359_;
}
v_reusejp_3359_:
{
lean_object* v___x_3361_; lean_object* v___x_3362_; 
v___x_3361_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3361_, 0, v___x_3357_);
lean_ctor_set(v___x_3361_, 1, v___x_3360_);
v___x_3362_ = l_Repr_addAppParen(v___x_3361_, v_x_3351_);
return v___x_3362_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1___boxed(lean_object* v_x_3365_, lean_object* v_x_3366_){
_start:
{
lean_object* v_res_3367_; 
v_res_3367_ = l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1(v_x_3365_, v_x_3366_);
lean_dec(v_x_3366_);
return v_res_3367_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2_spec__4_spec__8(lean_object* v_x_3368_, lean_object* v_x_3369_, lean_object* v_x_3370_){
_start:
{
if (lean_obj_tag(v_x_3370_) == 0)
{
lean_dec(v_x_3368_);
return v_x_3369_;
}
else
{
lean_object* v_head_3371_; lean_object* v_tail_3372_; lean_object* v___x_3374_; uint8_t v_isShared_3375_; uint8_t v_isSharedCheck_3383_; 
v_head_3371_ = lean_ctor_get(v_x_3370_, 0);
v_tail_3372_ = lean_ctor_get(v_x_3370_, 1);
v_isSharedCheck_3383_ = !lean_is_exclusive(v_x_3370_);
if (v_isSharedCheck_3383_ == 0)
{
v___x_3374_ = v_x_3370_;
v_isShared_3375_ = v_isSharedCheck_3383_;
goto v_resetjp_3373_;
}
else
{
lean_inc(v_tail_3372_);
lean_inc(v_head_3371_);
lean_dec(v_x_3370_);
v___x_3374_ = lean_box(0);
v_isShared_3375_ = v_isSharedCheck_3383_;
goto v_resetjp_3373_;
}
v_resetjp_3373_:
{
lean_object* v___x_3377_; 
lean_inc(v_x_3368_);
if (v_isShared_3375_ == 0)
{
lean_ctor_set_tag(v___x_3374_, 5);
lean_ctor_set(v___x_3374_, 1, v_x_3368_);
lean_ctor_set(v___x_3374_, 0, v_x_3369_);
v___x_3377_ = v___x_3374_;
goto v_reusejp_3376_;
}
else
{
lean_object* v_reuseFailAlloc_3382_; 
v_reuseFailAlloc_3382_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3382_, 0, v_x_3369_);
lean_ctor_set(v_reuseFailAlloc_3382_, 1, v_x_3368_);
v___x_3377_ = v_reuseFailAlloc_3382_;
goto v_reusejp_3376_;
}
v_reusejp_3376_:
{
lean_object* v___x_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; 
v___x_3378_ = lean_unsigned_to_nat(0u);
v___x_3379_ = l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1(v_head_3371_, v___x_3378_);
v___x_3380_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3380_, 0, v___x_3377_);
lean_ctor_set(v___x_3380_, 1, v___x_3379_);
v_x_3369_ = v___x_3380_;
v_x_3370_ = v_tail_3372_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2_spec__4(lean_object* v_x_3384_, lean_object* v_x_3385_, lean_object* v_x_3386_){
_start:
{
if (lean_obj_tag(v_x_3386_) == 0)
{
lean_dec(v_x_3384_);
return v_x_3385_;
}
else
{
lean_object* v_head_3387_; lean_object* v_tail_3388_; lean_object* v___x_3390_; uint8_t v_isShared_3391_; uint8_t v_isSharedCheck_3399_; 
v_head_3387_ = lean_ctor_get(v_x_3386_, 0);
v_tail_3388_ = lean_ctor_get(v_x_3386_, 1);
v_isSharedCheck_3399_ = !lean_is_exclusive(v_x_3386_);
if (v_isSharedCheck_3399_ == 0)
{
v___x_3390_ = v_x_3386_;
v_isShared_3391_ = v_isSharedCheck_3399_;
goto v_resetjp_3389_;
}
else
{
lean_inc(v_tail_3388_);
lean_inc(v_head_3387_);
lean_dec(v_x_3386_);
v___x_3390_ = lean_box(0);
v_isShared_3391_ = v_isSharedCheck_3399_;
goto v_resetjp_3389_;
}
v_resetjp_3389_:
{
lean_object* v___x_3393_; 
lean_inc(v_x_3384_);
if (v_isShared_3391_ == 0)
{
lean_ctor_set_tag(v___x_3390_, 5);
lean_ctor_set(v___x_3390_, 1, v_x_3384_);
lean_ctor_set(v___x_3390_, 0, v_x_3385_);
v___x_3393_ = v___x_3390_;
goto v_reusejp_3392_;
}
else
{
lean_object* v_reuseFailAlloc_3398_; 
v_reuseFailAlloc_3398_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3398_, 0, v_x_3385_);
lean_ctor_set(v_reuseFailAlloc_3398_, 1, v_x_3384_);
v___x_3393_ = v_reuseFailAlloc_3398_;
goto v_reusejp_3392_;
}
v_reusejp_3392_:
{
lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; 
v___x_3394_ = lean_unsigned_to_nat(0u);
v___x_3395_ = l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1(v_head_3387_, v___x_3394_);
v___x_3396_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3396_, 0, v___x_3393_);
lean_ctor_set(v___x_3396_, 1, v___x_3395_);
v___x_3397_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2_spec__4_spec__8(v_x_3384_, v___x_3396_, v_tail_3388_);
return v___x_3397_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2___lam__0(lean_object* v___y_3400_){
_start:
{
lean_object* v___x_3401_; lean_object* v___x_3402_; 
v___x_3401_ = lean_unsigned_to_nat(0u);
v___x_3402_ = l_Option_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__1(v___y_3400_, v___x_3401_);
return v___x_3402_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2(lean_object* v_x_3403_, lean_object* v_x_3404_){
_start:
{
if (lean_obj_tag(v_x_3403_) == 0)
{
lean_object* v___x_3405_; 
lean_dec(v_x_3404_);
v___x_3405_ = lean_box(0);
return v___x_3405_;
}
else
{
lean_object* v_tail_3406_; 
v_tail_3406_ = lean_ctor_get(v_x_3403_, 1);
if (lean_obj_tag(v_tail_3406_) == 0)
{
lean_object* v_head_3407_; lean_object* v___x_3408_; 
lean_dec(v_x_3404_);
v_head_3407_ = lean_ctor_get(v_x_3403_, 0);
lean_inc(v_head_3407_);
lean_dec_ref_known(v_x_3403_, 2);
v___x_3408_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2___lam__0(v_head_3407_);
return v___x_3408_;
}
else
{
lean_object* v_head_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; 
lean_inc_ref(v_tail_3406_);
v_head_3409_ = lean_ctor_get(v_x_3403_, 0);
lean_inc(v_head_3409_);
lean_dec_ref_known(v_x_3403_, 2);
v___x_3410_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2___lam__0(v_head_3409_);
v___x_3411_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2_spec__4(v_x_3404_, v___x_3410_, v_tail_3406_);
return v___x_3411_;
}
}
}
}
static lean_object* _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_3419_; lean_object* v___x_3420_; 
v___x_3419_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__0));
v___x_3420_ = lean_string_length(v___x_3419_);
return v___x_3420_;
}
}
static lean_object* _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_3421_; lean_object* v___x_3422_; 
v___x_3421_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__4, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__4_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__4);
v___x_3422_ = lean_nat_to_int(v___x_3421_);
return v___x_3422_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0(lean_object* v_xs_3428_){
_start:
{
lean_object* v___x_3429_; lean_object* v___x_3430_; uint8_t v___x_3431_; 
v___x_3429_ = lean_array_get_size(v_xs_3428_);
v___x_3430_ = lean_unsigned_to_nat(0u);
v___x_3431_ = lean_nat_dec_eq(v___x_3429_, v___x_3430_);
if (v___x_3431_ == 0)
{
lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; lean_object* v___x_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; 
v___x_3432_ = lean_array_to_list(v_xs_3428_);
v___x_3433_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3));
v___x_3434_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0_spec__2(v___x_3432_, v___x_3433_);
v___x_3435_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5);
v___x_3436_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6));
v___x_3437_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3437_, 0, v___x_3436_);
lean_ctor_set(v___x_3437_, 1, v___x_3434_);
v___x_3438_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_3439_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3439_, 0, v___x_3437_);
lean_ctor_set(v___x_3439_, 1, v___x_3438_);
v___x_3440_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3440_, 0, v___x_3435_);
lean_ctor_set(v___x_3440_, 1, v___x_3439_);
v___x_3441_ = l_Std_Format_fill(v___x_3440_);
return v___x_3441_;
}
else
{
lean_object* v___x_3442_; 
lean_dec_ref(v_xs_3428_);
v___x_3442_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8));
return v___x_3442_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__1_spec__4(lean_object* v_x_3443_, lean_object* v_x_3444_, lean_object* v_x_3445_){
_start:
{
if (lean_obj_tag(v_x_3445_) == 0)
{
lean_dec(v_x_3443_);
return v_x_3444_;
}
else
{
lean_object* v_head_3446_; lean_object* v_tail_3447_; lean_object* v___x_3449_; uint8_t v_isShared_3450_; uint8_t v_isSharedCheck_3457_; 
v_head_3446_ = lean_ctor_get(v_x_3445_, 0);
v_tail_3447_ = lean_ctor_get(v_x_3445_, 1);
v_isSharedCheck_3457_ = !lean_is_exclusive(v_x_3445_);
if (v_isSharedCheck_3457_ == 0)
{
v___x_3449_ = v_x_3445_;
v_isShared_3450_ = v_isSharedCheck_3457_;
goto v_resetjp_3448_;
}
else
{
lean_inc(v_tail_3447_);
lean_inc(v_head_3446_);
lean_dec(v_x_3445_);
v___x_3449_ = lean_box(0);
v_isShared_3450_ = v_isSharedCheck_3457_;
goto v_resetjp_3448_;
}
v_resetjp_3448_:
{
lean_object* v___x_3452_; 
lean_inc(v_x_3443_);
if (v_isShared_3450_ == 0)
{
lean_ctor_set_tag(v___x_3449_, 5);
lean_ctor_set(v___x_3449_, 1, v_x_3443_);
lean_ctor_set(v___x_3449_, 0, v_x_3444_);
v___x_3452_ = v___x_3449_;
goto v_reusejp_3451_;
}
else
{
lean_object* v_reuseFailAlloc_3456_; 
v_reuseFailAlloc_3456_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3456_, 0, v_x_3444_);
lean_ctor_set(v_reuseFailAlloc_3456_, 1, v_x_3443_);
v___x_3452_ = v_reuseFailAlloc_3456_;
goto v_reusejp_3451_;
}
v_reusejp_3451_:
{
lean_object* v___x_3453_; lean_object* v___x_3454_; 
v___x_3453_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0(v_head_3446_);
v___x_3454_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3454_, 0, v___x_3452_);
lean_ctor_set(v___x_3454_, 1, v___x_3453_);
v_x_3444_ = v___x_3454_;
v_x_3445_ = v_tail_3447_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__1(lean_object* v_x_3458_, lean_object* v_x_3459_){
_start:
{
if (lean_obj_tag(v_x_3458_) == 0)
{
lean_object* v___x_3460_; 
lean_dec(v_x_3459_);
v___x_3460_ = lean_box(0);
return v___x_3460_;
}
else
{
lean_object* v_tail_3461_; 
v_tail_3461_ = lean_ctor_get(v_x_3458_, 1);
if (lean_obj_tag(v_tail_3461_) == 0)
{
lean_object* v_head_3462_; lean_object* v___x_3463_; 
lean_dec(v_x_3459_);
v_head_3462_ = lean_ctor_get(v_x_3458_, 0);
lean_inc(v_head_3462_);
lean_dec_ref_known(v_x_3458_, 2);
v___x_3463_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0(v_head_3462_);
return v___x_3463_;
}
else
{
lean_object* v_head_3464_; lean_object* v___x_3465_; lean_object* v___x_3466_; 
lean_inc_ref(v_tail_3461_);
v_head_3464_ = lean_ctor_get(v_x_3458_, 0);
lean_inc(v_head_3464_);
lean_dec_ref_known(v_x_3458_, 2);
v___x_3465_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0(v_head_3464_);
v___x_3466_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__1_spec__4(v_x_3459_, v___x_3465_, v_tail_3461_);
return v___x_3466_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0(lean_object* v_xs_3467_){
_start:
{
lean_object* v___x_3468_; lean_object* v___x_3469_; uint8_t v___x_3470_; 
v___x_3468_ = lean_array_get_size(v_xs_3467_);
v___x_3469_ = lean_unsigned_to_nat(0u);
v___x_3470_ = lean_nat_dec_eq(v___x_3468_, v___x_3469_);
if (v___x_3470_ == 0)
{
lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; 
v___x_3471_ = lean_array_to_list(v_xs_3467_);
v___x_3472_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3));
v___x_3473_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__1(v___x_3471_, v___x_3472_);
v___x_3474_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5);
v___x_3475_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6));
v___x_3476_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3476_, 0, v___x_3475_);
lean_ctor_set(v___x_3476_, 1, v___x_3473_);
v___x_3477_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_3478_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3478_, 0, v___x_3476_);
lean_ctor_set(v___x_3478_, 1, v___x_3477_);
v___x_3479_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3479_, 0, v___x_3474_);
lean_ctor_set(v___x_3479_, 1, v___x_3478_);
v___x_3480_ = l_Std_Format_fill(v___x_3479_);
return v___x_3480_;
}
else
{
lean_object* v___x_3481_; 
lean_dec_ref(v_xs_3467_);
v___x_3481_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8));
return v___x_3481_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9_spec__12_spec__15(lean_object* v_x_3482_, lean_object* v_x_3483_, lean_object* v_x_3484_){
_start:
{
if (lean_obj_tag(v_x_3484_) == 0)
{
lean_dec(v_x_3482_);
return v_x_3483_;
}
else
{
lean_object* v_head_3485_; lean_object* v_tail_3486_; lean_object* v___x_3488_; uint8_t v_isShared_3489_; uint8_t v_isSharedCheck_3497_; 
v_head_3485_ = lean_ctor_get(v_x_3484_, 0);
v_tail_3486_ = lean_ctor_get(v_x_3484_, 1);
v_isSharedCheck_3497_ = !lean_is_exclusive(v_x_3484_);
if (v_isSharedCheck_3497_ == 0)
{
v___x_3488_ = v_x_3484_;
v_isShared_3489_ = v_isSharedCheck_3497_;
goto v_resetjp_3487_;
}
else
{
lean_inc(v_tail_3486_);
lean_inc(v_head_3485_);
lean_dec(v_x_3484_);
v___x_3488_ = lean_box(0);
v_isShared_3489_ = v_isSharedCheck_3497_;
goto v_resetjp_3487_;
}
v_resetjp_3487_:
{
lean_object* v___x_3491_; 
lean_inc(v_x_3482_);
if (v_isShared_3489_ == 0)
{
lean_ctor_set_tag(v___x_3488_, 5);
lean_ctor_set(v___x_3488_, 1, v_x_3482_);
lean_ctor_set(v___x_3488_, 0, v_x_3483_);
v___x_3491_ = v___x_3488_;
goto v_reusejp_3490_;
}
else
{
lean_object* v_reuseFailAlloc_3496_; 
v_reuseFailAlloc_3496_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3496_, 0, v_x_3483_);
lean_ctor_set(v_reuseFailAlloc_3496_, 1, v_x_3482_);
v___x_3491_ = v_reuseFailAlloc_3496_;
goto v_reusejp_3490_;
}
v_reusejp_3490_:
{
lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; 
v___x_3492_ = l_Nat_reprFast(v_head_3485_);
lean_dec(v_head_3485_);
v___x_3493_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3493_, 0, v___x_3492_);
v___x_3494_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3494_, 0, v___x_3491_);
lean_ctor_set(v___x_3494_, 1, v___x_3493_);
v_x_3483_ = v___x_3494_;
v_x_3484_ = v_tail_3486_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9_spec__12(lean_object* v_x_3498_, lean_object* v_x_3499_, lean_object* v_x_3500_){
_start:
{
if (lean_obj_tag(v_x_3500_) == 0)
{
lean_dec(v_x_3498_);
return v_x_3499_;
}
else
{
lean_object* v_head_3501_; lean_object* v_tail_3502_; lean_object* v___x_3504_; uint8_t v_isShared_3505_; uint8_t v_isSharedCheck_3513_; 
v_head_3501_ = lean_ctor_get(v_x_3500_, 0);
v_tail_3502_ = lean_ctor_get(v_x_3500_, 1);
v_isSharedCheck_3513_ = !lean_is_exclusive(v_x_3500_);
if (v_isSharedCheck_3513_ == 0)
{
v___x_3504_ = v_x_3500_;
v_isShared_3505_ = v_isSharedCheck_3513_;
goto v_resetjp_3503_;
}
else
{
lean_inc(v_tail_3502_);
lean_inc(v_head_3501_);
lean_dec(v_x_3500_);
v___x_3504_ = lean_box(0);
v_isShared_3505_ = v_isSharedCheck_3513_;
goto v_resetjp_3503_;
}
v_resetjp_3503_:
{
lean_object* v___x_3507_; 
lean_inc(v_x_3498_);
if (v_isShared_3505_ == 0)
{
lean_ctor_set_tag(v___x_3504_, 5);
lean_ctor_set(v___x_3504_, 1, v_x_3498_);
lean_ctor_set(v___x_3504_, 0, v_x_3499_);
v___x_3507_ = v___x_3504_;
goto v_reusejp_3506_;
}
else
{
lean_object* v_reuseFailAlloc_3512_; 
v_reuseFailAlloc_3512_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3512_, 0, v_x_3499_);
lean_ctor_set(v_reuseFailAlloc_3512_, 1, v_x_3498_);
v___x_3507_ = v_reuseFailAlloc_3512_;
goto v_reusejp_3506_;
}
v_reusejp_3506_:
{
lean_object* v___x_3508_; lean_object* v___x_3509_; lean_object* v___x_3510_; lean_object* v___x_3511_; 
v___x_3508_ = l_Nat_reprFast(v_head_3501_);
lean_dec(v_head_3501_);
v___x_3509_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3509_, 0, v___x_3508_);
v___x_3510_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3510_, 0, v___x_3507_);
lean_ctor_set(v___x_3510_, 1, v___x_3509_);
v___x_3511_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9_spec__12_spec__15(v_x_3498_, v___x_3510_, v_tail_3502_);
return v___x_3511_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0(lean_object* v___y_3514_){
_start:
{
lean_object* v___x_3515_; lean_object* v___x_3516_; 
v___x_3515_ = l_Nat_reprFast(v___y_3514_);
v___x_3516_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3516_, 0, v___x_3515_);
return v___x_3516_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0___boxed(lean_object* v___y_3517_){
_start:
{
lean_object* v_res_3518_; 
v_res_3518_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0(v___y_3517_);
lean_dec(v___y_3517_);
return v_res_3518_;
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9(lean_object* v_x_3519_, lean_object* v_x_3520_){
_start:
{
if (lean_obj_tag(v_x_3519_) == 0)
{
lean_object* v___x_3521_; 
lean_dec(v_x_3520_);
v___x_3521_ = lean_box(0);
return v___x_3521_;
}
else
{
lean_object* v_tail_3522_; 
v_tail_3522_ = lean_ctor_get(v_x_3519_, 1);
if (lean_obj_tag(v_tail_3522_) == 0)
{
lean_object* v_head_3523_; lean_object* v___x_3524_; 
lean_dec(v_x_3520_);
v_head_3523_ = lean_ctor_get(v_x_3519_, 0);
lean_inc(v_head_3523_);
lean_dec_ref_known(v_x_3519_, 2);
v___x_3524_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0(v_head_3523_);
lean_dec(v_head_3523_);
return v___x_3524_;
}
else
{
lean_object* v_head_3525_; lean_object* v___x_3526_; lean_object* v___x_3527_; 
lean_inc_ref(v_tail_3522_);
v_head_3525_ = lean_ctor_get(v_x_3519_, 0);
lean_inc(v_head_3525_);
lean_dec_ref_known(v_x_3519_, 2);
v___x_3526_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9___lam__0(v_head_3525_);
lean_dec(v_head_3525_);
v___x_3527_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9_spec__12(v_x_3520_, v___x_3526_, v_tail_3522_);
return v___x_3527_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7(lean_object* v_xs_3528_){
_start:
{
lean_object* v___x_3529_; lean_object* v___x_3530_; uint8_t v___x_3531_; 
v___x_3529_ = lean_array_get_size(v_xs_3528_);
v___x_3530_ = lean_unsigned_to_nat(0u);
v___x_3531_ = lean_nat_dec_eq(v___x_3529_, v___x_3530_);
if (v___x_3531_ == 0)
{
lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; 
v___x_3532_ = lean_array_to_list(v_xs_3528_);
v___x_3533_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3));
v___x_3534_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7_spec__9(v___x_3532_, v___x_3533_);
v___x_3535_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5);
v___x_3536_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6));
v___x_3537_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3537_, 0, v___x_3536_);
lean_ctor_set(v___x_3537_, 1, v___x_3534_);
v___x_3538_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_3539_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3539_, 0, v___x_3537_);
lean_ctor_set(v___x_3539_, 1, v___x_3538_);
v___x_3540_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3540_, 0, v___x_3535_);
lean_ctor_set(v___x_3540_, 1, v___x_3539_);
v___x_3541_ = l_Std_Format_fill(v___x_3540_);
return v___x_3541_;
}
else
{
lean_object* v___x_3542_; 
lean_dec_ref(v_xs_3528_);
v___x_3542_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8));
return v___x_3542_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__8_spec__11(lean_object* v_x_3543_, lean_object* v_x_3544_, lean_object* v_x_3545_){
_start:
{
if (lean_obj_tag(v_x_3545_) == 0)
{
lean_dec(v_x_3543_);
return v_x_3544_;
}
else
{
lean_object* v_head_3546_; lean_object* v_tail_3547_; lean_object* v___x_3549_; uint8_t v_isShared_3550_; uint8_t v_isSharedCheck_3557_; 
v_head_3546_ = lean_ctor_get(v_x_3545_, 0);
v_tail_3547_ = lean_ctor_get(v_x_3545_, 1);
v_isSharedCheck_3557_ = !lean_is_exclusive(v_x_3545_);
if (v_isSharedCheck_3557_ == 0)
{
v___x_3549_ = v_x_3545_;
v_isShared_3550_ = v_isSharedCheck_3557_;
goto v_resetjp_3548_;
}
else
{
lean_inc(v_tail_3547_);
lean_inc(v_head_3546_);
lean_dec(v_x_3545_);
v___x_3549_ = lean_box(0);
v_isShared_3550_ = v_isSharedCheck_3557_;
goto v_resetjp_3548_;
}
v_resetjp_3548_:
{
lean_object* v___x_3552_; 
lean_inc(v_x_3543_);
if (v_isShared_3550_ == 0)
{
lean_ctor_set_tag(v___x_3549_, 5);
lean_ctor_set(v___x_3549_, 1, v_x_3543_);
lean_ctor_set(v___x_3549_, 0, v_x_3544_);
v___x_3552_ = v___x_3549_;
goto v_reusejp_3551_;
}
else
{
lean_object* v_reuseFailAlloc_3556_; 
v_reuseFailAlloc_3556_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3556_, 0, v_x_3544_);
lean_ctor_set(v_reuseFailAlloc_3556_, 1, v_x_3543_);
v___x_3552_ = v_reuseFailAlloc_3556_;
goto v_reusejp_3551_;
}
v_reusejp_3551_:
{
lean_object* v___x_3553_; lean_object* v___x_3554_; 
v___x_3553_ = l_Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7(v_head_3546_);
v___x_3554_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3554_, 0, v___x_3552_);
lean_ctor_set(v___x_3554_, 1, v___x_3553_);
v_x_3544_ = v___x_3554_;
v_x_3545_ = v_tail_3547_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__8(lean_object* v_x_3558_, lean_object* v_x_3559_){
_start:
{
if (lean_obj_tag(v_x_3558_) == 0)
{
lean_object* v___x_3560_; 
lean_dec(v_x_3559_);
v___x_3560_ = lean_box(0);
return v___x_3560_;
}
else
{
lean_object* v_tail_3561_; 
v_tail_3561_ = lean_ctor_get(v_x_3558_, 1);
if (lean_obj_tag(v_tail_3561_) == 0)
{
lean_object* v_head_3562_; lean_object* v___x_3563_; 
lean_dec(v_x_3559_);
v_head_3562_ = lean_ctor_get(v_x_3558_, 0);
lean_inc(v_head_3562_);
lean_dec_ref_known(v_x_3558_, 2);
v___x_3563_ = l_Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7(v_head_3562_);
return v___x_3563_;
}
else
{
lean_object* v_head_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; 
lean_inc_ref(v_tail_3561_);
v_head_3564_ = lean_ctor_get(v_x_3558_, 0);
lean_inc(v_head_3564_);
lean_dec_ref_known(v_x_3558_, 2);
v___x_3565_ = l_Array_repr___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__7(v_head_3564_);
v___x_3566_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__8_spec__11(v_x_3559_, v___x_3565_, v_tail_3561_);
return v___x_3566_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3(lean_object* v_xs_3567_){
_start:
{
lean_object* v___x_3568_; lean_object* v___x_3569_; uint8_t v___x_3570_; 
v___x_3568_ = lean_array_get_size(v_xs_3567_);
v___x_3569_ = lean_unsigned_to_nat(0u);
v___x_3570_ = lean_nat_dec_eq(v___x_3568_, v___x_3569_);
if (v___x_3570_ == 0)
{
lean_object* v___x_3571_; lean_object* v___x_3572_; lean_object* v___x_3573_; lean_object* v___x_3574_; lean_object* v___x_3575_; lean_object* v___x_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; 
v___x_3571_ = lean_array_to_list(v_xs_3567_);
v___x_3572_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3));
v___x_3573_ = l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3_spec__8(v___x_3571_, v___x_3572_);
v___x_3574_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5);
v___x_3575_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6));
v___x_3576_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3576_, 0, v___x_3575_);
lean_ctor_set(v___x_3576_, 1, v___x_3573_);
v___x_3577_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_3578_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3578_, 0, v___x_3576_);
lean_ctor_set(v___x_3578_, 1, v___x_3577_);
v___x_3579_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3579_, 0, v___x_3574_);
lean_ctor_set(v___x_3579_, 1, v___x_3578_);
v___x_3580_ = l_Std_Format_fill(v___x_3579_);
return v___x_3580_;
}
else
{
lean_object* v___x_3581_; 
lean_dec_ref(v_xs_3567_);
v___x_3581_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8));
return v___x_3581_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__4_spec__10(lean_object* v_x_3582_, lean_object* v_x_3583_, lean_object* v_x_3584_){
_start:
{
if (lean_obj_tag(v_x_3584_) == 0)
{
lean_dec(v_x_3582_);
return v_x_3583_;
}
else
{
lean_object* v_head_3585_; lean_object* v_tail_3586_; lean_object* v___x_3588_; uint8_t v_isShared_3589_; uint8_t v_isSharedCheck_3596_; 
v_head_3585_ = lean_ctor_get(v_x_3584_, 0);
v_tail_3586_ = lean_ctor_get(v_x_3584_, 1);
v_isSharedCheck_3596_ = !lean_is_exclusive(v_x_3584_);
if (v_isSharedCheck_3596_ == 0)
{
v___x_3588_ = v_x_3584_;
v_isShared_3589_ = v_isSharedCheck_3596_;
goto v_resetjp_3587_;
}
else
{
lean_inc(v_tail_3586_);
lean_inc(v_head_3585_);
lean_dec(v_x_3584_);
v___x_3588_ = lean_box(0);
v_isShared_3589_ = v_isSharedCheck_3596_;
goto v_resetjp_3587_;
}
v_resetjp_3587_:
{
lean_object* v___x_3591_; 
lean_inc(v_x_3582_);
if (v_isShared_3589_ == 0)
{
lean_ctor_set_tag(v___x_3588_, 5);
lean_ctor_set(v___x_3588_, 1, v_x_3582_);
lean_ctor_set(v___x_3588_, 0, v_x_3583_);
v___x_3591_ = v___x_3588_;
goto v_reusejp_3590_;
}
else
{
lean_object* v_reuseFailAlloc_3595_; 
v_reuseFailAlloc_3595_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3595_, 0, v_x_3583_);
lean_ctor_set(v_reuseFailAlloc_3595_, 1, v_x_3582_);
v___x_3591_ = v_reuseFailAlloc_3595_;
goto v_reusejp_3590_;
}
v_reusejp_3590_:
{
lean_object* v___x_3592_; lean_object* v___x_3593_; 
v___x_3592_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3(v_head_3585_);
v___x_3593_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3593_, 0, v___x_3591_);
lean_ctor_set(v___x_3593_, 1, v___x_3592_);
v_x_3583_ = v___x_3593_;
v_x_3584_ = v_tail_3586_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__4(lean_object* v_x_3597_, lean_object* v_x_3598_){
_start:
{
if (lean_obj_tag(v_x_3597_) == 0)
{
lean_object* v___x_3599_; 
lean_dec(v_x_3598_);
v___x_3599_ = lean_box(0);
return v___x_3599_;
}
else
{
lean_object* v_tail_3600_; 
v_tail_3600_ = lean_ctor_get(v_x_3597_, 1);
if (lean_obj_tag(v_tail_3600_) == 0)
{
lean_object* v_head_3601_; lean_object* v___x_3602_; 
lean_dec(v_x_3598_);
v_head_3601_ = lean_ctor_get(v_x_3597_, 0);
lean_inc(v_head_3601_);
lean_dec_ref_known(v_x_3597_, 2);
v___x_3602_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3(v_head_3601_);
return v___x_3602_;
}
else
{
lean_object* v_head_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; 
lean_inc_ref(v_tail_3600_);
v_head_3603_ = lean_ctor_get(v_x_3597_, 0);
lean_inc(v_head_3603_);
lean_dec_ref_known(v_x_3597_, 2);
v___x_3604_ = l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__3(v_head_3603_);
v___x_3605_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__4_spec__10(v_x_3598_, v___x_3604_, v_tail_3600_);
return v___x_3605_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1(lean_object* v_xs_3606_){
_start:
{
lean_object* v___x_3607_; lean_object* v___x_3608_; uint8_t v___x_3609_; 
v___x_3607_ = lean_array_get_size(v_xs_3606_);
v___x_3608_ = lean_unsigned_to_nat(0u);
v___x_3609_ = lean_nat_dec_eq(v___x_3607_, v___x_3608_);
if (v___x_3609_ == 0)
{
lean_object* v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; 
v___x_3610_ = lean_array_to_list(v_xs_3606_);
v___x_3611_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__3));
v___x_3612_ = l_Std_Format_joinSep___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1_spec__4(v___x_3610_, v___x_3611_);
v___x_3613_ = lean_obj_once(&l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5, &l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5_once, _init_l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__5);
v___x_3614_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__6));
v___x_3615_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3615_, 0, v___x_3614_);
lean_ctor_set(v___x_3615_, 1, v___x_3612_);
v___x_3616_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_FixedParams_Info_format_spec__3___closed__9));
v___x_3617_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3617_, 0, v___x_3615_);
lean_ctor_set(v___x_3617_, 1, v___x_3616_);
v___x_3618_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3618_, 0, v___x_3613_);
lean_ctor_set(v___x_3618_, 1, v___x_3617_);
v___x_3619_ = l_Std_Format_fill(v___x_3618_);
return v___x_3619_;
}
else
{
lean_object* v___x_3620_; 
lean_dec_ref(v_xs_3606_);
v___x_3620_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__8));
return v___x_3620_;
}
}
}
static lean_object* _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_3634_; lean_object* v___x_3635_; 
v___x_3634_ = lean_unsigned_to_nat(12u);
v___x_3635_ = lean_nat_to_int(v___x_3634_);
return v___x_3635_;
}
}
static lean_object* _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_3639_; lean_object* v___x_3640_; 
v___x_3639_ = lean_unsigned_to_nat(9u);
v___x_3640_ = lean_nat_to_int(v___x_3639_);
return v___x_3640_;
}
}
static lean_object* _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__13(void){
_start:
{
lean_object* v___x_3644_; lean_object* v___x_3645_; 
v___x_3644_ = lean_unsigned_to_nat(11u);
v___x_3645_ = lean_nat_to_int(v___x_3644_);
return v___x_3645_;
}
}
static lean_object* _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_3647_; lean_object* v___x_3648_; 
v___x_3647_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__0));
v___x_3648_ = lean_string_length(v___x_3647_);
return v___x_3648_;
}
}
static lean_object* _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__16(void){
_start:
{
lean_object* v___x_3649_; lean_object* v___x_3650_; 
v___x_3649_ = lean_obj_once(&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__15, &l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__15_once, _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__15);
v___x_3650_ = lean_nat_to_int(v___x_3649_);
return v___x_3650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___redArg(lean_object* v_x_3655_){
_start:
{
lean_object* v_numFixed_3656_; lean_object* v_perms_3657_; lean_object* v_revDeps_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; uint8_t v___x_3665_; lean_object* v___x_3666_; lean_object* v___x_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v___x_3677_; lean_object* v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; lean_object* v___x_3695_; lean_object* v___x_3696_; 
v_numFixed_3656_ = lean_ctor_get(v_x_3655_, 0);
lean_inc(v_numFixed_3656_);
v_perms_3657_ = lean_ctor_get(v_x_3655_, 1);
lean_inc_ref(v_perms_3657_);
v_revDeps_3658_ = lean_ctor_get(v_x_3655_, 2);
lean_inc_ref(v_revDeps_3658_);
lean_dec_ref(v_x_3655_);
v___x_3659_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__5));
v___x_3660_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__6));
v___x_3661_ = lean_obj_once(&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__7, &l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__7_once, _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__7);
v___x_3662_ = l_Nat_reprFast(v_numFixed_3656_);
lean_dec(v_numFixed_3656_);
v___x_3663_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3663_, 0, v___x_3662_);
v___x_3664_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3664_, 0, v___x_3661_);
lean_ctor_set(v___x_3664_, 1, v___x_3663_);
v___x_3665_ = 0;
v___x_3666_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3666_, 0, v___x_3664_);
lean_ctor_set_uint8(v___x_3666_, sizeof(void*)*1, v___x_3665_);
v___x_3667_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3667_, 0, v___x_3660_);
lean_ctor_set(v___x_3667_, 1, v___x_3666_);
v___x_3668_ = ((lean_object*)(l_Array_repr___at___00Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0_spec__0___closed__2));
v___x_3669_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3669_, 0, v___x_3667_);
lean_ctor_set(v___x_3669_, 1, v___x_3668_);
v___x_3670_ = lean_box(1);
v___x_3671_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3671_, 0, v___x_3669_);
lean_ctor_set(v___x_3671_, 1, v___x_3670_);
v___x_3672_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__9));
v___x_3673_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3673_, 0, v___x_3671_);
lean_ctor_set(v___x_3673_, 1, v___x_3672_);
v___x_3674_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3674_, 0, v___x_3673_);
lean_ctor_set(v___x_3674_, 1, v___x_3659_);
v___x_3675_ = lean_obj_once(&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__10, &l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__10_once, _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__10);
v___x_3676_ = l_Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__0(v_perms_3657_);
v___x_3677_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3677_, 0, v___x_3675_);
lean_ctor_set(v___x_3677_, 1, v___x_3676_);
v___x_3678_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3678_, 0, v___x_3677_);
lean_ctor_set_uint8(v___x_3678_, sizeof(void*)*1, v___x_3665_);
v___x_3679_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3679_, 0, v___x_3674_);
lean_ctor_set(v___x_3679_, 1, v___x_3678_);
v___x_3680_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3680_, 0, v___x_3679_);
lean_ctor_set(v___x_3680_, 1, v___x_3668_);
v___x_3681_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3681_, 0, v___x_3680_);
lean_ctor_set(v___x_3681_, 1, v___x_3670_);
v___x_3682_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__12));
v___x_3683_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3683_, 0, v___x_3681_);
lean_ctor_set(v___x_3683_, 1, v___x_3682_);
v___x_3684_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3684_, 0, v___x_3683_);
lean_ctor_set(v___x_3684_, 1, v___x_3659_);
v___x_3685_ = lean_obj_once(&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__13, &l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__13_once, _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__13);
v___x_3686_ = l_Array_repr___at___00Lean_Elab_instReprFixedParamPerms_repr_spec__1(v_revDeps_3658_);
v___x_3687_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3687_, 0, v___x_3685_);
lean_ctor_set(v___x_3687_, 1, v___x_3686_);
v___x_3688_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3688_, 0, v___x_3687_);
lean_ctor_set_uint8(v___x_3688_, sizeof(void*)*1, v___x_3665_);
v___x_3689_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3689_, 0, v___x_3684_);
lean_ctor_set(v___x_3689_, 1, v___x_3688_);
v___x_3690_ = lean_obj_once(&l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__16, &l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__16_once, _init_l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__16);
v___x_3691_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__17));
v___x_3692_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3692_, 0, v___x_3691_);
lean_ctor_set(v___x_3692_, 1, v___x_3689_);
v___x_3693_ = ((lean_object*)(l_Lean_Elab_instReprFixedParamPerms_repr___redArg___closed__18));
v___x_3694_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_3694_, 0, v___x_3692_);
lean_ctor_set(v___x_3694_, 1, v___x_3693_);
v___x_3695_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3695_, 0, v___x_3690_);
lean_ctor_set(v___x_3695_, 1, v___x_3694_);
v___x_3696_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_3696_, 0, v___x_3695_);
lean_ctor_set_uint8(v___x_3696_, sizeof(void*)*1, v___x_3665_);
return v___x_3696_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instReprFixedParamPerms_repr(lean_object* v_x_3697_, lean_object* v_prec_3698_){
_start:
{
lean_object* v___x_3699_; 
v___x_3699_ = l_Lean_Elab_instReprFixedParamPerms_repr___redArg(v_x_3697_);
return v___x_3699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_instReprFixedParamPerms_repr___boxed(lean_object* v_x_3700_, lean_object* v_prec_3701_){
_start:
{
lean_object* v_res_3702_; 
v_res_3702_ = l_Lean_Elab_instReprFixedParamPerms_repr(v_x_3700_, v_prec_3701_);
lean_dec(v_prec_3701_);
return v_res_3702_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__0(lean_object* v_msg_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_){
_start:
{
lean_object* v___f_3711_; lean_object* v___x_5728__overap_3712_; lean_object* v___x_3713_; 
v___f_3711_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_5728__overap_3712_ = lean_panic_fn_borrowed(v___f_3711_, v_msg_3705_);
lean_inc(v___y_3709_);
lean_inc_ref(v___y_3708_);
lean_inc(v___y_3707_);
lean_inc_ref(v___y_3706_);
v___x_3713_ = lean_apply_5(v___x_5728__overap_3712_, v___y_3706_, v___y_3707_, v___y_3708_, v___y_3709_, lean_box(0));
return v___x_3713_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__0___boxed(lean_object* v_msg_3714_, lean_object* v___y_3715_, lean_object* v___y_3716_, lean_object* v___y_3717_, lean_object* v___y_3718_, lean_object* v___y_3719_){
_start:
{
lean_object* v_res_3720_; 
v_res_3720_ = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__0(v_msg_3714_, v___y_3715_, v___y_3716_, v___y_3717_, v___y_3718_);
lean_dec(v___y_3718_);
lean_dec_ref(v___y_3717_);
lean_dec(v___y_3716_);
lean_dec_ref(v___y_3715_);
return v_res_3720_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__1(lean_object* v_msg_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_){
_start:
{
lean_object* v___f_3727_; lean_object* v___x_5738__overap_3728_; lean_object* v___x_3729_; 
v___f_3727_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_5738__overap_3728_ = lean_panic_fn_borrowed(v___f_3727_, v_msg_3721_);
lean_inc(v___y_3725_);
lean_inc_ref(v___y_3724_);
lean_inc(v___y_3723_);
lean_inc_ref(v___y_3722_);
v___x_3729_ = lean_apply_5(v___x_5738__overap_3728_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_, lean_box(0));
return v___x_3729_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__1___boxed(lean_object* v_msg_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_, lean_object* v___y_3733_, lean_object* v___y_3734_, lean_object* v___y_3735_){
_start:
{
lean_object* v_res_3736_; 
v_res_3736_ = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__1(v_msg_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_);
lean_dec(v___y_3734_);
lean_dec_ref(v___y_3733_);
lean_dec(v___y_3732_);
lean_dec_ref(v___y_3731_);
return v_res_3736_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__2(lean_object* v_msg_3737_, lean_object* v___y_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_){
_start:
{
lean_object* v___f_3743_; lean_object* v___x_5748__overap_3744_; lean_object* v___x_3745_; 
v___f_3743_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_5748__overap_3744_ = lean_panic_fn_borrowed(v___f_3743_, v_msg_3737_);
lean_inc(v___y_3741_);
lean_inc_ref(v___y_3740_);
lean_inc(v___y_3739_);
lean_inc_ref(v___y_3738_);
v___x_3745_ = lean_apply_5(v___x_5748__overap_3744_, v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_, lean_box(0));
return v___x_3745_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_getFixedParamPerms_spec__2___boxed(lean_object* v_msg_3746_, lean_object* v___y_3747_, lean_object* v___y_3748_, lean_object* v___y_3749_, lean_object* v___y_3750_, lean_object* v___y_3751_){
_start:
{
lean_object* v_res_3752_; 
v_res_3752_ = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__2(v_msg_3746_, v___y_3747_, v___y_3748_, v___y_3749_, v___y_3750_);
lean_dec(v___y_3750_);
lean_dec_ref(v___y_3749_);
lean_dec(v___y_3748_);
lean_dec_ref(v___y_3747_);
return v_res_3752_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__2(void){
_start:
{
lean_object* v___x_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; 
v___x_3755_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__1));
v___x_3756_ = lean_unsigned_to_nat(12u);
v___x_3757_ = lean_unsigned_to_nat(294u);
v___x_3758_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__0));
v___x_3759_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_3760_ = l_mkPanicMessageWithDecl(v___x_3759_, v___x_3758_, v___x_3757_, v___x_3756_, v___x_3755_);
return v___x_3760_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__4(void){
_start:
{
lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; 
v___x_3762_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__3));
v___x_3763_ = lean_unsigned_to_nat(12u);
v___x_3764_ = lean_unsigned_to_nat(297u);
v___x_3765_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__0));
v___x_3766_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_3767_ = l_mkPanicMessageWithDecl(v___x_3766_, v___x_3765_, v___x_3764_, v___x_3763_, v___x_3762_);
return v___x_3767_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3(lean_object* v___x_3768_, lean_object* v_as_3769_, size_t v_sz_3770_, size_t v_i_3771_, lean_object* v_b_3772_, lean_object* v___y_3773_, lean_object* v___y_3774_, lean_object* v___y_3775_, lean_object* v___y_3776_){
_start:
{
lean_object* v_a_3779_; uint8_t v___x_3783_; 
v___x_3783_ = lean_usize_dec_lt(v_i_3771_, v_sz_3770_);
if (v___x_3783_ == 0)
{
lean_object* v___x_3784_; 
v___x_3784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3784_, 0, v_b_3772_);
return v___x_3784_;
}
else
{
lean_object* v_a_3785_; 
v_a_3785_ = lean_array_uget_borrowed(v_as_3769_, v_i_3771_);
if (lean_obj_tag(v_a_3785_) == 1)
{
lean_object* v_val_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; 
v_val_3786_ = lean_ctor_get(v_a_3785_, 0);
v___x_3787_ = lean_box(0);
v___x_3788_ = lean_unsigned_to_nat(0u);
v___x_3789_ = lean_array_get_borrowed(v___x_3787_, v_val_3786_, v___x_3788_);
if (lean_obj_tag(v___x_3789_) == 1)
{
lean_object* v_val_3790_; lean_object* v___x_3791_; 
v_val_3790_ = lean_ctor_get(v___x_3789_, 0);
v___x_3791_ = lean_array_get_borrowed(v___x_3787_, v___x_3768_, v_val_3790_);
if (lean_obj_tag(v___x_3791_) == 0)
{
lean_object* v___x_3792_; lean_object* v___x_3793_; 
lean_dec_ref(v_b_3772_);
v___x_3792_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__2);
v___x_3793_ = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__2(v___x_3792_, v___y_3773_, v___y_3774_, v___y_3775_, v___y_3776_);
if (lean_obj_tag(v___x_3793_) == 0)
{
lean_object* v_a_3794_; lean_object* v___x_3796_; uint8_t v_isShared_3797_; uint8_t v_isSharedCheck_3803_; 
v_a_3794_ = lean_ctor_get(v___x_3793_, 0);
v_isSharedCheck_3803_ = !lean_is_exclusive(v___x_3793_);
if (v_isSharedCheck_3803_ == 0)
{
v___x_3796_ = v___x_3793_;
v_isShared_3797_ = v_isSharedCheck_3803_;
goto v_resetjp_3795_;
}
else
{
lean_inc(v_a_3794_);
lean_dec(v___x_3793_);
v___x_3796_ = lean_box(0);
v_isShared_3797_ = v_isSharedCheck_3803_;
goto v_resetjp_3795_;
}
v_resetjp_3795_:
{
if (lean_obj_tag(v_a_3794_) == 0)
{
lean_object* v_a_3798_; lean_object* v___x_3800_; 
v_a_3798_ = lean_ctor_get(v_a_3794_, 0);
lean_inc(v_a_3798_);
lean_dec_ref_known(v_a_3794_, 1);
if (v_isShared_3797_ == 0)
{
lean_ctor_set(v___x_3796_, 0, v_a_3798_);
v___x_3800_ = v___x_3796_;
goto v_reusejp_3799_;
}
else
{
lean_object* v_reuseFailAlloc_3801_; 
v_reuseFailAlloc_3801_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3801_, 0, v_a_3798_);
v___x_3800_ = v_reuseFailAlloc_3801_;
goto v_reusejp_3799_;
}
v_reusejp_3799_:
{
return v___x_3800_;
}
}
else
{
lean_object* v_a_3802_; 
lean_del_object(v___x_3796_);
v_a_3802_ = lean_ctor_get(v_a_3794_, 0);
lean_inc(v_a_3802_);
lean_dec_ref_known(v_a_3794_, 1);
v_a_3779_ = v_a_3802_;
goto v___jp_3778_;
}
}
}
else
{
lean_object* v_a_3804_; lean_object* v___x_3806_; uint8_t v_isShared_3807_; uint8_t v_isSharedCheck_3811_; 
v_a_3804_ = lean_ctor_get(v___x_3793_, 0);
v_isSharedCheck_3811_ = !lean_is_exclusive(v___x_3793_);
if (v_isSharedCheck_3811_ == 0)
{
v___x_3806_ = v___x_3793_;
v_isShared_3807_ = v_isSharedCheck_3811_;
goto v_resetjp_3805_;
}
else
{
lean_inc(v_a_3804_);
lean_dec(v___x_3793_);
v___x_3806_ = lean_box(0);
v_isShared_3807_ = v_isSharedCheck_3811_;
goto v_resetjp_3805_;
}
v_resetjp_3805_:
{
lean_object* v___x_3809_; 
if (v_isShared_3807_ == 0)
{
v___x_3809_ = v___x_3806_;
goto v_reusejp_3808_;
}
else
{
lean_object* v_reuseFailAlloc_3810_; 
v_reuseFailAlloc_3810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3810_, 0, v_a_3804_);
v___x_3809_ = v_reuseFailAlloc_3810_;
goto v_reusejp_3808_;
}
v_reusejp_3808_:
{
return v___x_3809_;
}
}
}
}
else
{
lean_object* v___x_3812_; 
lean_inc_ref(v___x_3791_);
v___x_3812_ = lean_array_push(v_b_3772_, v___x_3791_);
v_a_3779_ = v___x_3812_;
goto v___jp_3778_;
}
}
else
{
lean_object* v___x_3813_; lean_object* v___x_3814_; 
v___x_3813_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__4);
v___x_3814_ = l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6(v___x_3813_, v___y_3773_, v___y_3774_, v___y_3775_, v___y_3776_);
if (lean_obj_tag(v___x_3814_) == 0)
{
lean_dec_ref_known(v___x_3814_, 1);
v_a_3779_ = v_b_3772_;
goto v___jp_3778_;
}
else
{
lean_object* v_a_3815_; lean_object* v___x_3817_; uint8_t v_isShared_3818_; uint8_t v_isSharedCheck_3822_; 
lean_dec_ref(v_b_3772_);
v_a_3815_ = lean_ctor_get(v___x_3814_, 0);
v_isSharedCheck_3822_ = !lean_is_exclusive(v___x_3814_);
if (v_isSharedCheck_3822_ == 0)
{
v___x_3817_ = v___x_3814_;
v_isShared_3818_ = v_isSharedCheck_3822_;
goto v_resetjp_3816_;
}
else
{
lean_inc(v_a_3815_);
lean_dec(v___x_3814_);
v___x_3817_ = lean_box(0);
v_isShared_3818_ = v_isSharedCheck_3822_;
goto v_resetjp_3816_;
}
v_resetjp_3816_:
{
lean_object* v___x_3820_; 
if (v_isShared_3818_ == 0)
{
v___x_3820_ = v___x_3817_;
goto v_reusejp_3819_;
}
else
{
lean_object* v_reuseFailAlloc_3821_; 
v_reuseFailAlloc_3821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3821_, 0, v_a_3815_);
v___x_3820_ = v_reuseFailAlloc_3821_;
goto v_reusejp_3819_;
}
v_reusejp_3819_:
{
return v___x_3820_;
}
}
}
}
}
else
{
lean_object* v___x_3823_; lean_object* v___x_3824_; 
v___x_3823_ = lean_box(0);
v___x_3824_ = lean_array_push(v_b_3772_, v___x_3823_);
v_a_3779_ = v___x_3824_;
goto v___jp_3778_;
}
}
v___jp_3778_:
{
size_t v___x_3780_; size_t v___x_3781_; 
v___x_3780_ = ((size_t)1ULL);
v___x_3781_ = lean_usize_add(v_i_3771_, v___x_3780_);
v_i_3771_ = v___x_3781_;
v_b_3772_ = v_a_3779_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___boxed(lean_object* v___x_3825_, lean_object* v_as_3826_, lean_object* v_sz_3827_, lean_object* v_i_3828_, lean_object* v_b_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_, lean_object* v___y_3832_, lean_object* v___y_3833_, lean_object* v___y_3834_){
_start:
{
size_t v_sz_boxed_3835_; size_t v_i_boxed_3836_; lean_object* v_res_3837_; 
v_sz_boxed_3835_ = lean_unbox_usize(v_sz_3827_);
lean_dec(v_sz_3827_);
v_i_boxed_3836_ = lean_unbox_usize(v_i_3828_);
lean_dec(v_i_3828_);
v_res_3837_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3(v___x_3825_, v_as_3826_, v_sz_boxed_3835_, v_i_boxed_3836_, v_b_3829_, v___y_3830_, v___y_3831_, v___y_3832_, v___y_3833_);
lean_dec(v___y_3833_);
lean_dec_ref(v___y_3832_);
lean_dec(v___y_3831_);
lean_dec_ref(v___y_3830_);
lean_dec_ref(v_as_3826_);
lean_dec_ref(v___x_3825_);
return v_res_3837_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg(lean_object* v_upperBound_3840_, lean_object* v___x_3841_, lean_object* v___x_3842_, lean_object* v_a_3843_, lean_object* v_b_3844_, lean_object* v___y_3845_, lean_object* v___y_3846_, lean_object* v___y_3847_, lean_object* v___y_3848_){
_start:
{
uint8_t v___x_3850_; 
v___x_3850_ = lean_nat_dec_lt(v_a_3843_, v_upperBound_3840_);
if (v___x_3850_ == 0)
{
lean_object* v___x_3851_; 
lean_dec(v_a_3843_);
v___x_3851_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3851_, 0, v_b_3844_);
return v___x_3851_;
}
else
{
lean_object* v___x_3852_; lean_object* v___x_3853_; size_t v_sz_3854_; size_t v___x_3855_; lean_object* v___x_3856_; 
v___x_3852_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___closed__0));
v___x_3853_ = lean_array_fget_borrowed(v___x_3841_, v_a_3843_);
v_sz_3854_ = lean_array_size(v___x_3853_);
v___x_3855_ = ((size_t)0ULL);
v___x_3856_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3(v___x_3842_, v___x_3853_, v_sz_3854_, v___x_3855_, v___x_3852_, v___y_3845_, v___y_3846_, v___y_3847_, v___y_3848_);
if (lean_obj_tag(v___x_3856_) == 0)
{
lean_object* v_a_3857_; lean_object* v___x_3858_; lean_object* v___x_3859_; lean_object* v___x_3860_; 
v_a_3857_ = lean_ctor_get(v___x_3856_, 0);
lean_inc(v_a_3857_);
lean_dec_ref_known(v___x_3856_, 1);
v___x_3858_ = lean_array_push(v_b_3844_, v_a_3857_);
v___x_3859_ = lean_unsigned_to_nat(1u);
v___x_3860_ = lean_nat_add(v_a_3843_, v___x_3859_);
lean_dec(v_a_3843_);
v_a_3843_ = v___x_3860_;
v_b_3844_ = v___x_3858_;
goto _start;
}
else
{
lean_object* v_a_3862_; lean_object* v___x_3864_; uint8_t v_isShared_3865_; uint8_t v_isSharedCheck_3869_; 
lean_dec_ref(v_b_3844_);
lean_dec(v_a_3843_);
v_a_3862_ = lean_ctor_get(v___x_3856_, 0);
v_isSharedCheck_3869_ = !lean_is_exclusive(v___x_3856_);
if (v_isSharedCheck_3869_ == 0)
{
v___x_3864_ = v___x_3856_;
v_isShared_3865_ = v_isSharedCheck_3869_;
goto v_resetjp_3863_;
}
else
{
lean_inc(v_a_3862_);
lean_dec(v___x_3856_);
v___x_3864_ = lean_box(0);
v_isShared_3865_ = v_isSharedCheck_3869_;
goto v_resetjp_3863_;
}
v_resetjp_3863_:
{
lean_object* v___x_3867_; 
if (v_isShared_3865_ == 0)
{
v___x_3867_ = v___x_3864_;
goto v_reusejp_3866_;
}
else
{
lean_object* v_reuseFailAlloc_3868_; 
v_reuseFailAlloc_3868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3868_, 0, v_a_3862_);
v___x_3867_ = v_reuseFailAlloc_3868_;
goto v_reusejp_3866_;
}
v_reusejp_3866_:
{
return v___x_3867_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___boxed(lean_object* v_upperBound_3870_, lean_object* v___x_3871_, lean_object* v___x_3872_, lean_object* v_a_3873_, lean_object* v_b_3874_, lean_object* v___y_3875_, lean_object* v___y_3876_, lean_object* v___y_3877_, lean_object* v___y_3878_, lean_object* v___y_3879_){
_start:
{
lean_object* v_res_3880_; 
v_res_3880_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg(v_upperBound_3870_, v___x_3871_, v___x_3872_, v_a_3873_, v_b_3874_, v___y_3875_, v___y_3876_, v___y_3877_, v___y_3878_);
lean_dec(v___y_3878_);
lean_dec_ref(v___y_3877_);
lean_dec(v___y_3876_);
lean_dec_ref(v___y_3875_);
lean_dec_ref(v___x_3872_);
lean_dec_ref(v___x_3871_);
lean_dec(v_upperBound_3870_);
return v_res_3880_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; lean_object* v___x_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; 
v___x_3882_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__0));
v___x_3883_ = lean_unsigned_to_nat(8u);
v___x_3884_ = lean_unsigned_to_nat(281u);
v___x_3885_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__0));
v___x_3886_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_3887_ = l_mkPanicMessageWithDecl(v___x_3886_, v___x_3885_, v___x_3884_, v___x_3883_, v___x_3882_);
return v___x_3887_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg(lean_object* v_upperBound_3888_, lean_object* v_a_3889_, lean_object* v_b_3890_, lean_object* v___y_3891_, lean_object* v___y_3892_, lean_object* v___y_3893_, lean_object* v___y_3894_){
_start:
{
lean_object* v_a_3897_; uint8_t v___x_3901_; 
v___x_3901_ = lean_nat_dec_lt(v_a_3889_, v_upperBound_3888_);
if (v___x_3901_ == 0)
{
lean_object* v___x_3902_; 
lean_dec(v_a_3889_);
v___x_3902_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3902_, 0, v_b_3890_);
return v___x_3902_;
}
else
{
lean_object* v_snd_3903_; lean_object* v_snd_3904_; lean_object* v_snd_3905_; lean_object* v_fst_3906_; lean_object* v___x_3908_; uint8_t v_isShared_3909_; uint8_t v_isSharedCheck_4030_; 
v_snd_3903_ = lean_ctor_get(v_b_3890_, 1);
lean_inc(v_snd_3903_);
v_snd_3904_ = lean_ctor_get(v_snd_3903_, 1);
lean_inc(v_snd_3904_);
v_snd_3905_ = lean_ctor_get(v_snd_3904_, 1);
lean_inc(v_snd_3905_);
v_fst_3906_ = lean_ctor_get(v_b_3890_, 0);
v_isSharedCheck_4030_ = !lean_is_exclusive(v_b_3890_);
if (v_isSharedCheck_4030_ == 0)
{
lean_object* v_unused_4031_; 
v_unused_4031_ = lean_ctor_get(v_b_3890_, 1);
lean_dec(v_unused_4031_);
v___x_3908_ = v_b_3890_;
v_isShared_3909_ = v_isSharedCheck_4030_;
goto v_resetjp_3907_;
}
else
{
lean_inc(v_fst_3906_);
lean_dec(v_b_3890_);
v___x_3908_ = lean_box(0);
v_isShared_3909_ = v_isSharedCheck_4030_;
goto v_resetjp_3907_;
}
v_resetjp_3907_:
{
lean_object* v_fst_3910_; lean_object* v___x_3912_; uint8_t v_isShared_3913_; uint8_t v_isSharedCheck_4028_; 
v_fst_3910_ = lean_ctor_get(v_snd_3903_, 0);
v_isSharedCheck_4028_ = !lean_is_exclusive(v_snd_3903_);
if (v_isSharedCheck_4028_ == 0)
{
lean_object* v_unused_4029_; 
v_unused_4029_ = lean_ctor_get(v_snd_3903_, 1);
lean_dec(v_unused_4029_);
v___x_3912_ = v_snd_3903_;
v_isShared_3913_ = v_isSharedCheck_4028_;
goto v_resetjp_3911_;
}
else
{
lean_inc(v_fst_3910_);
lean_dec(v_snd_3903_);
v___x_3912_ = lean_box(0);
v_isShared_3913_ = v_isSharedCheck_4028_;
goto v_resetjp_3911_;
}
v_resetjp_3911_:
{
lean_object* v_fst_3914_; lean_object* v___x_3916_; uint8_t v_isShared_3917_; uint8_t v_isSharedCheck_4026_; 
v_fst_3914_ = lean_ctor_get(v_snd_3904_, 0);
v_isSharedCheck_4026_ = !lean_is_exclusive(v_snd_3904_);
if (v_isSharedCheck_4026_ == 0)
{
lean_object* v_unused_4027_; 
v_unused_4027_ = lean_ctor_get(v_snd_3904_, 1);
lean_dec(v_unused_4027_);
v___x_3916_ = v_snd_3904_;
v_isShared_3917_ = v_isSharedCheck_4026_;
goto v_resetjp_3915_;
}
else
{
lean_inc(v_fst_3914_);
lean_dec(v_snd_3904_);
v___x_3916_ = lean_box(0);
v_isShared_3917_ = v_isSharedCheck_4026_;
goto v_resetjp_3915_;
}
v_resetjp_3915_:
{
lean_object* v_array_3918_; lean_object* v_start_3919_; lean_object* v_stop_3920_; uint8_t v___x_3921_; 
v_array_3918_ = lean_ctor_get(v_snd_3905_, 0);
v_start_3919_ = lean_ctor_get(v_snd_3905_, 1);
v_stop_3920_ = lean_ctor_get(v_snd_3905_, 2);
v___x_3921_ = lean_nat_dec_lt(v_start_3919_, v_stop_3920_);
if (v___x_3921_ == 0)
{
lean_object* v___x_3923_; 
lean_dec(v_a_3889_);
if (v_isShared_3917_ == 0)
{
v___x_3923_ = v___x_3916_;
goto v_reusejp_3922_;
}
else
{
lean_object* v_reuseFailAlloc_3931_; 
v_reuseFailAlloc_3931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3931_, 0, v_fst_3914_);
lean_ctor_set(v_reuseFailAlloc_3931_, 1, v_snd_3905_);
v___x_3923_ = v_reuseFailAlloc_3931_;
goto v_reusejp_3922_;
}
v_reusejp_3922_:
{
lean_object* v___x_3925_; 
if (v_isShared_3913_ == 0)
{
lean_ctor_set(v___x_3912_, 1, v___x_3923_);
v___x_3925_ = v___x_3912_;
goto v_reusejp_3924_;
}
else
{
lean_object* v_reuseFailAlloc_3930_; 
v_reuseFailAlloc_3930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3930_, 0, v_fst_3910_);
lean_ctor_set(v_reuseFailAlloc_3930_, 1, v___x_3923_);
v___x_3925_ = v_reuseFailAlloc_3930_;
goto v_reusejp_3924_;
}
v_reusejp_3924_:
{
lean_object* v___x_3927_; 
if (v_isShared_3909_ == 0)
{
lean_ctor_set(v___x_3908_, 1, v___x_3925_);
v___x_3927_ = v___x_3908_;
goto v_reusejp_3926_;
}
else
{
lean_object* v_reuseFailAlloc_3929_; 
v_reuseFailAlloc_3929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3929_, 0, v_fst_3906_);
lean_ctor_set(v_reuseFailAlloc_3929_, 1, v___x_3925_);
v___x_3927_ = v_reuseFailAlloc_3929_;
goto v_reusejp_3926_;
}
v_reusejp_3926_:
{
lean_object* v___x_3928_; 
v___x_3928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3928_, 0, v___x_3927_);
return v___x_3928_;
}
}
}
}
else
{
lean_object* v___x_3933_; uint8_t v_isShared_3934_; uint8_t v_isSharedCheck_4022_; 
lean_inc(v_stop_3920_);
lean_inc(v_start_3919_);
lean_inc_ref(v_array_3918_);
v_isSharedCheck_4022_ = !lean_is_exclusive(v_snd_3905_);
if (v_isSharedCheck_4022_ == 0)
{
lean_object* v_unused_4023_; lean_object* v_unused_4024_; lean_object* v_unused_4025_; 
v_unused_4023_ = lean_ctor_get(v_snd_3905_, 2);
lean_dec(v_unused_4023_);
v_unused_4024_ = lean_ctor_get(v_snd_3905_, 1);
lean_dec(v_unused_4024_);
v_unused_4025_ = lean_ctor_get(v_snd_3905_, 0);
lean_dec(v_unused_4025_);
v___x_3933_ = v_snd_3905_;
v_isShared_3934_ = v_isSharedCheck_4022_;
goto v_resetjp_3932_;
}
else
{
lean_dec(v_snd_3905_);
v___x_3933_ = lean_box(0);
v_isShared_3934_ = v_isSharedCheck_4022_;
goto v_resetjp_3932_;
}
v_resetjp_3932_:
{
lean_object* v_array_3935_; lean_object* v_start_3936_; lean_object* v_stop_3937_; lean_object* v___x_3938_; lean_object* v___x_3939_; lean_object* v___x_3940_; lean_object* v___x_3942_; 
v_array_3935_ = lean_ctor_get(v_fst_3914_, 0);
v_start_3936_ = lean_ctor_get(v_fst_3914_, 1);
v_stop_3937_ = lean_ctor_get(v_fst_3914_, 2);
v___x_3938_ = lean_array_fget(v_array_3918_, v_start_3919_);
v___x_3939_ = lean_unsigned_to_nat(1u);
v___x_3940_ = lean_nat_add(v_start_3919_, v___x_3939_);
lean_dec(v_start_3919_);
if (v_isShared_3934_ == 0)
{
lean_ctor_set(v___x_3933_, 1, v___x_3940_);
v___x_3942_ = v___x_3933_;
goto v_reusejp_3941_;
}
else
{
lean_object* v_reuseFailAlloc_4021_; 
v_reuseFailAlloc_4021_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4021_, 0, v_array_3918_);
lean_ctor_set(v_reuseFailAlloc_4021_, 1, v___x_3940_);
lean_ctor_set(v_reuseFailAlloc_4021_, 2, v_stop_3920_);
v___x_3942_ = v_reuseFailAlloc_4021_;
goto v_reusejp_3941_;
}
v_reusejp_3941_:
{
uint8_t v___x_3943_; 
v___x_3943_ = lean_nat_dec_lt(v_start_3936_, v_stop_3937_);
if (v___x_3943_ == 0)
{
lean_object* v___x_3945_; 
lean_dec(v___x_3938_);
lean_dec(v_a_3889_);
if (v_isShared_3917_ == 0)
{
lean_ctor_set(v___x_3916_, 1, v___x_3942_);
v___x_3945_ = v___x_3916_;
goto v_reusejp_3944_;
}
else
{
lean_object* v_reuseFailAlloc_3953_; 
v_reuseFailAlloc_3953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3953_, 0, v_fst_3914_);
lean_ctor_set(v_reuseFailAlloc_3953_, 1, v___x_3942_);
v___x_3945_ = v_reuseFailAlloc_3953_;
goto v_reusejp_3944_;
}
v_reusejp_3944_:
{
lean_object* v___x_3947_; 
if (v_isShared_3913_ == 0)
{
lean_ctor_set(v___x_3912_, 1, v___x_3945_);
v___x_3947_ = v___x_3912_;
goto v_reusejp_3946_;
}
else
{
lean_object* v_reuseFailAlloc_3952_; 
v_reuseFailAlloc_3952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3952_, 0, v_fst_3910_);
lean_ctor_set(v_reuseFailAlloc_3952_, 1, v___x_3945_);
v___x_3947_ = v_reuseFailAlloc_3952_;
goto v_reusejp_3946_;
}
v_reusejp_3946_:
{
lean_object* v___x_3949_; 
if (v_isShared_3909_ == 0)
{
lean_ctor_set(v___x_3908_, 1, v___x_3947_);
v___x_3949_ = v___x_3908_;
goto v_reusejp_3948_;
}
else
{
lean_object* v_reuseFailAlloc_3951_; 
v_reuseFailAlloc_3951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3951_, 0, v_fst_3906_);
lean_ctor_set(v_reuseFailAlloc_3951_, 1, v___x_3947_);
v___x_3949_ = v_reuseFailAlloc_3951_;
goto v_reusejp_3948_;
}
v_reusejp_3948_:
{
lean_object* v___x_3950_; 
v___x_3950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3950_, 0, v___x_3949_);
return v___x_3950_;
}
}
}
}
else
{
lean_object* v___x_3955_; uint8_t v_isShared_3956_; uint8_t v_isSharedCheck_4017_; 
lean_inc(v_stop_3937_);
lean_inc(v_start_3936_);
lean_inc_ref(v_array_3935_);
v_isSharedCheck_4017_ = !lean_is_exclusive(v_fst_3914_);
if (v_isSharedCheck_4017_ == 0)
{
lean_object* v_unused_4018_; lean_object* v_unused_4019_; lean_object* v_unused_4020_; 
v_unused_4018_ = lean_ctor_get(v_fst_3914_, 2);
lean_dec(v_unused_4018_);
v_unused_4019_ = lean_ctor_get(v_fst_3914_, 1);
lean_dec(v_unused_4019_);
v_unused_4020_ = lean_ctor_get(v_fst_3914_, 0);
lean_dec(v_unused_4020_);
v___x_3955_ = v_fst_3914_;
v_isShared_3956_ = v_isSharedCheck_4017_;
goto v_resetjp_3954_;
}
else
{
lean_dec(v_fst_3914_);
v___x_3955_ = lean_box(0);
v_isShared_3956_ = v_isSharedCheck_4017_;
goto v_resetjp_3954_;
}
v_resetjp_3954_:
{
lean_object* v___x_3957_; lean_object* v___x_3959_; 
v___x_3957_ = lean_nat_add(v_start_3936_, v___x_3939_);
lean_dec(v_start_3936_);
if (v_isShared_3956_ == 0)
{
lean_ctor_set(v___x_3955_, 1, v___x_3957_);
v___x_3959_ = v___x_3955_;
goto v_reusejp_3958_;
}
else
{
lean_object* v_reuseFailAlloc_4016_; 
v_reuseFailAlloc_4016_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4016_, 0, v_array_3935_);
lean_ctor_set(v_reuseFailAlloc_4016_, 1, v___x_3957_);
lean_ctor_set(v_reuseFailAlloc_4016_, 2, v_stop_3937_);
v___x_3959_ = v_reuseFailAlloc_4016_;
goto v_reusejp_3958_;
}
v_reusejp_3958_:
{
if (lean_obj_tag(v___x_3938_) == 1)
{
lean_object* v_val_3960_; lean_object* v___x_3962_; uint8_t v_isShared_3963_; uint8_t v_isSharedCheck_4004_; 
v_val_3960_ = lean_ctor_get(v___x_3938_, 0);
v_isSharedCheck_4004_ = !lean_is_exclusive(v___x_3938_);
if (v_isSharedCheck_4004_ == 0)
{
v___x_3962_ = v___x_3938_;
v_isShared_3963_ = v_isSharedCheck_4004_;
goto v_resetjp_3961_;
}
else
{
lean_inc(v_val_3960_);
lean_dec(v___x_3938_);
v___x_3962_ = lean_box(0);
v_isShared_3963_ = v_isSharedCheck_4004_;
goto v_resetjp_3961_;
}
v_resetjp_3961_:
{
lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3969_; 
v___x_3964_ = lean_box(0);
v___x_3965_ = lean_unsigned_to_nat(0u);
v___x_3966_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___x_3967_ = lean_array_get(v___x_3964_, v_val_3960_, v___x_3965_);
lean_dec(v_val_3960_);
lean_inc(v_a_3889_);
if (v_isShared_3963_ == 0)
{
lean_ctor_set(v___x_3962_, 0, v_a_3889_);
v___x_3969_ = v___x_3962_;
goto v_reusejp_3968_;
}
else
{
lean_object* v_reuseFailAlloc_4003_; 
v_reuseFailAlloc_4003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4003_, 0, v_a_3889_);
v___x_3969_ = v_reuseFailAlloc_4003_;
goto v_reusejp_3968_;
}
v_reusejp_3968_:
{
uint8_t v___x_3970_; 
v___x_3970_ = l_Option_instDecidableEq___redArg(v___x_3966_, v___x_3967_, v___x_3969_);
if (v___x_3970_ == 0)
{
lean_object* v___x_3971_; lean_object* v___x_3972_; 
lean_dec_ref(v___x_3959_);
lean_dec_ref(v___x_3942_);
lean_del_object(v___x_3916_);
lean_del_object(v___x_3912_);
lean_dec(v_fst_3910_);
lean_del_object(v___x_3908_);
lean_dec(v_fst_3906_);
v___x_3971_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___closed__1);
v___x_3972_ = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__1(v___x_3971_, v___y_3891_, v___y_3892_, v___y_3893_, v___y_3894_);
if (lean_obj_tag(v___x_3972_) == 0)
{
lean_object* v_a_3973_; lean_object* v___x_3975_; uint8_t v_isShared_3976_; uint8_t v_isSharedCheck_3982_; 
v_a_3973_ = lean_ctor_get(v___x_3972_, 0);
v_isSharedCheck_3982_ = !lean_is_exclusive(v___x_3972_);
if (v_isSharedCheck_3982_ == 0)
{
v___x_3975_ = v___x_3972_;
v_isShared_3976_ = v_isSharedCheck_3982_;
goto v_resetjp_3974_;
}
else
{
lean_inc(v_a_3973_);
lean_dec(v___x_3972_);
v___x_3975_ = lean_box(0);
v_isShared_3976_ = v_isSharedCheck_3982_;
goto v_resetjp_3974_;
}
v_resetjp_3974_:
{
if (lean_obj_tag(v_a_3973_) == 0)
{
lean_object* v_a_3977_; lean_object* v___x_3979_; 
lean_dec(v_a_3889_);
v_a_3977_ = lean_ctor_get(v_a_3973_, 0);
lean_inc(v_a_3977_);
lean_dec_ref_known(v_a_3973_, 1);
if (v_isShared_3976_ == 0)
{
lean_ctor_set(v___x_3975_, 0, v_a_3977_);
v___x_3979_ = v___x_3975_;
goto v_reusejp_3978_;
}
else
{
lean_object* v_reuseFailAlloc_3980_; 
v_reuseFailAlloc_3980_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3980_, 0, v_a_3977_);
v___x_3979_ = v_reuseFailAlloc_3980_;
goto v_reusejp_3978_;
}
v_reusejp_3978_:
{
return v___x_3979_;
}
}
else
{
lean_object* v_a_3981_; 
lean_del_object(v___x_3975_);
v_a_3981_ = lean_ctor_get(v_a_3973_, 0);
lean_inc(v_a_3981_);
lean_dec_ref_known(v_a_3973_, 1);
v_a_3897_ = v_a_3981_;
goto v___jp_3896_;
}
}
}
else
{
lean_object* v_a_3983_; lean_object* v___x_3985_; uint8_t v_isShared_3986_; uint8_t v_isSharedCheck_3990_; 
lean_dec(v_a_3889_);
v_a_3983_ = lean_ctor_get(v___x_3972_, 0);
v_isSharedCheck_3990_ = !lean_is_exclusive(v___x_3972_);
if (v_isSharedCheck_3990_ == 0)
{
v___x_3985_ = v___x_3972_;
v_isShared_3986_ = v_isSharedCheck_3990_;
goto v_resetjp_3984_;
}
else
{
lean_inc(v_a_3983_);
lean_dec(v___x_3972_);
v___x_3985_ = lean_box(0);
v_isShared_3986_ = v_isSharedCheck_3990_;
goto v_resetjp_3984_;
}
v_resetjp_3984_:
{
lean_object* v___x_3988_; 
if (v_isShared_3986_ == 0)
{
v___x_3988_ = v___x_3985_;
goto v_reusejp_3987_;
}
else
{
lean_object* v_reuseFailAlloc_3989_; 
v_reuseFailAlloc_3989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3989_, 0, v_a_3983_);
v___x_3988_ = v_reuseFailAlloc_3989_;
goto v_reusejp_3987_;
}
v_reusejp_3987_:
{
return v___x_3988_;
}
}
}
}
else
{
lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; lean_object* v___x_3995_; 
lean_inc(v_fst_3910_);
v___x_3991_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3991_, 0, v_fst_3910_);
v___x_3992_ = lean_array_push(v_fst_3906_, v___x_3991_);
v___x_3993_ = lean_nat_add(v_fst_3910_, v___x_3939_);
lean_dec(v_fst_3910_);
if (v_isShared_3917_ == 0)
{
lean_ctor_set(v___x_3916_, 1, v___x_3942_);
lean_ctor_set(v___x_3916_, 0, v___x_3959_);
v___x_3995_ = v___x_3916_;
goto v_reusejp_3994_;
}
else
{
lean_object* v_reuseFailAlloc_4002_; 
v_reuseFailAlloc_4002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4002_, 0, v___x_3959_);
lean_ctor_set(v_reuseFailAlloc_4002_, 1, v___x_3942_);
v___x_3995_ = v_reuseFailAlloc_4002_;
goto v_reusejp_3994_;
}
v_reusejp_3994_:
{
lean_object* v___x_3997_; 
if (v_isShared_3913_ == 0)
{
lean_ctor_set(v___x_3912_, 1, v___x_3995_);
lean_ctor_set(v___x_3912_, 0, v___x_3993_);
v___x_3997_ = v___x_3912_;
goto v_reusejp_3996_;
}
else
{
lean_object* v_reuseFailAlloc_4001_; 
v_reuseFailAlloc_4001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4001_, 0, v___x_3993_);
lean_ctor_set(v_reuseFailAlloc_4001_, 1, v___x_3995_);
v___x_3997_ = v_reuseFailAlloc_4001_;
goto v_reusejp_3996_;
}
v_reusejp_3996_:
{
lean_object* v___x_3999_; 
if (v_isShared_3909_ == 0)
{
lean_ctor_set(v___x_3908_, 1, v___x_3997_);
lean_ctor_set(v___x_3908_, 0, v___x_3992_);
v___x_3999_ = v___x_3908_;
goto v_reusejp_3998_;
}
else
{
lean_object* v_reuseFailAlloc_4000_; 
v_reuseFailAlloc_4000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4000_, 0, v___x_3992_);
lean_ctor_set(v_reuseFailAlloc_4000_, 1, v___x_3997_);
v___x_3999_ = v_reuseFailAlloc_4000_;
goto v_reusejp_3998_;
}
v_reusejp_3998_:
{
v_a_3897_ = v___x_3999_;
goto v___jp_3896_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v___x_4008_; 
lean_dec(v___x_3938_);
v___x_4005_ = lean_box(0);
v___x_4006_ = lean_array_push(v_fst_3906_, v___x_4005_);
if (v_isShared_3917_ == 0)
{
lean_ctor_set(v___x_3916_, 1, v___x_3942_);
lean_ctor_set(v___x_3916_, 0, v___x_3959_);
v___x_4008_ = v___x_3916_;
goto v_reusejp_4007_;
}
else
{
lean_object* v_reuseFailAlloc_4015_; 
v_reuseFailAlloc_4015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4015_, 0, v___x_3959_);
lean_ctor_set(v_reuseFailAlloc_4015_, 1, v___x_3942_);
v___x_4008_ = v_reuseFailAlloc_4015_;
goto v_reusejp_4007_;
}
v_reusejp_4007_:
{
lean_object* v___x_4010_; 
if (v_isShared_3913_ == 0)
{
lean_ctor_set(v___x_3912_, 1, v___x_4008_);
v___x_4010_ = v___x_3912_;
goto v_reusejp_4009_;
}
else
{
lean_object* v_reuseFailAlloc_4014_; 
v_reuseFailAlloc_4014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4014_, 0, v_fst_3910_);
lean_ctor_set(v_reuseFailAlloc_4014_, 1, v___x_4008_);
v___x_4010_ = v_reuseFailAlloc_4014_;
goto v_reusejp_4009_;
}
v_reusejp_4009_:
{
lean_object* v___x_4012_; 
if (v_isShared_3909_ == 0)
{
lean_ctor_set(v___x_3908_, 1, v___x_4010_);
lean_ctor_set(v___x_3908_, 0, v___x_4006_);
v___x_4012_ = v___x_3908_;
goto v_reusejp_4011_;
}
else
{
lean_object* v_reuseFailAlloc_4013_; 
v_reuseFailAlloc_4013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4013_, 0, v___x_4006_);
lean_ctor_set(v_reuseFailAlloc_4013_, 1, v___x_4010_);
v___x_4012_ = v_reuseFailAlloc_4013_;
goto v_reusejp_4011_;
}
v_reusejp_4011_:
{
v_a_3897_ = v___x_4012_;
goto v___jp_3896_;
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
v___jp_3896_:
{
lean_object* v___x_3898_; lean_object* v___x_3899_; 
v___x_3898_ = lean_unsigned_to_nat(1u);
v___x_3899_ = lean_nat_add(v_a_3889_, v___x_3898_);
lean_dec(v_a_3889_);
v_a_3889_ = v___x_3899_;
v_b_3890_ = v_a_3897_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg___boxed(lean_object* v_upperBound_4032_, lean_object* v_a_4033_, lean_object* v_b_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_, lean_object* v___y_4039_){
_start:
{
lean_object* v_res_4040_; 
v_res_4040_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg(v_upperBound_4032_, v_a_4033_, v_b_4034_, v___y_4035_, v___y_4036_, v___y_4037_, v___y_4038_);
lean_dec(v___y_4038_);
lean_dec_ref(v___y_4037_);
lean_dec(v___y_4036_);
lean_dec_ref(v___y_4035_);
lean_dec(v_upperBound_4032_);
return v_res_4040_;
}
}
static lean_object* _init_l_Lean_Elab_getFixedParamPerms___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; 
v___x_4042_ = ((lean_object*)(l_Lean_Elab_getFixedParamPerms___lam__0___closed__0));
v___x_4043_ = lean_unsigned_to_nat(4u);
v___x_4044_ = lean_unsigned_to_nat(275u);
v___x_4045_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_getFixedParamPerms_spec__3___closed__0));
v___x_4046_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4047_ = l_mkPanicMessageWithDecl(v___x_4046_, v___x_4045_, v___x_4044_, v___x_4043_, v___x_4042_);
return v___x_4047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamPerms___lam__0(lean_object* v_a_4048_, lean_object* v___x_4049_, lean_object* v___x_4050_, lean_object* v_xs_4051_, lean_object* v_x_4052_, lean_object* v___y_4053_, lean_object* v___y_4054_, lean_object* v___y_4055_, lean_object* v___y_4056_){
_start:
{
lean_object* v_graph_4058_; lean_object* v_revDeps_4059_; lean_object* v___x_4061_; uint8_t v_isShared_4062_; uint8_t v_isSharedCheck_4112_; 
v_graph_4058_ = lean_ctor_get(v_a_4048_, 0);
v_revDeps_4059_ = lean_ctor_get(v_a_4048_, 1);
v_isSharedCheck_4112_ = !lean_is_exclusive(v_a_4048_);
if (v_isSharedCheck_4112_ == 0)
{
v___x_4061_ = v_a_4048_;
v_isShared_4062_ = v_isSharedCheck_4112_;
goto v_resetjp_4060_;
}
else
{
lean_inc(v_revDeps_4059_);
lean_inc(v_graph_4058_);
lean_dec(v_a_4048_);
v___x_4061_ = lean_box(0);
v_isShared_4062_ = v_isSharedCheck_4112_;
goto v_resetjp_4060_;
}
v_resetjp_4060_:
{
lean_object* v___x_4063_; lean_object* v___x_4064_; lean_object* v___x_4065_; uint8_t v___x_4066_; 
v___x_4063_ = lean_array_get_borrowed(v___x_4049_, v_graph_4058_, v___x_4050_);
v___x_4064_ = lean_array_get_size(v_xs_4051_);
v___x_4065_ = lean_array_get_size(v___x_4063_);
v___x_4066_ = lean_nat_dec_eq(v___x_4064_, v___x_4065_);
if (v___x_4066_ == 0)
{
lean_object* v___x_4067_; lean_object* v___x_4068_; 
lean_del_object(v___x_4061_);
lean_dec_ref(v_revDeps_4059_);
lean_dec_ref(v_graph_4058_);
lean_dec_ref(v_xs_4051_);
lean_dec(v___x_4050_);
v___x_4067_ = lean_obj_once(&l_Lean_Elab_getFixedParamPerms___lam__0___closed__1, &l_Lean_Elab_getFixedParamPerms___lam__0___closed__1_once, _init_l_Lean_Elab_getFixedParamPerms___lam__0___closed__1);
v___x_4068_ = l_panic___at___00Lean_Elab_getFixedParamPerms_spec__0(v___x_4067_, v___y_4053_, v___y_4054_, v___y_4055_, v___y_4056_);
return v___x_4068_;
}
else
{
lean_object* v___x_4069_; lean_object* v___x_4070_; lean_object* v___x_4071_; lean_object* v___x_4073_; 
v___x_4069_ = lean_mk_empty_array_with_capacity(v___x_4050_);
lean_inc_n(v___x_4050_, 2);
v___x_4070_ = l_Array_toSubarray___redArg(v_xs_4051_, v___x_4050_, v___x_4064_);
lean_inc(v___x_4063_);
v___x_4071_ = l_Array_toSubarray___redArg(v___x_4063_, v___x_4050_, v___x_4065_);
if (v_isShared_4062_ == 0)
{
lean_ctor_set(v___x_4061_, 1, v___x_4071_);
lean_ctor_set(v___x_4061_, 0, v___x_4070_);
v___x_4073_ = v___x_4061_;
goto v_reusejp_4072_;
}
else
{
lean_object* v_reuseFailAlloc_4111_; 
v_reuseFailAlloc_4111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4111_, 0, v___x_4070_);
lean_ctor_set(v_reuseFailAlloc_4111_, 1, v___x_4071_);
v___x_4073_ = v_reuseFailAlloc_4111_;
goto v_reusejp_4072_;
}
v_reusejp_4072_:
{
lean_object* v___x_4074_; lean_object* v___x_4075_; lean_object* v___x_4076_; 
lean_inc(v___x_4050_);
v___x_4074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4074_, 0, v___x_4050_);
lean_ctor_set(v___x_4074_, 1, v___x_4073_);
v___x_4075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4075_, 0, v___x_4069_);
lean_ctor_set(v___x_4075_, 1, v___x_4074_);
v___x_4076_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg(v___x_4064_, v___x_4050_, v___x_4075_, v___y_4053_, v___y_4054_, v___y_4055_, v___y_4056_);
if (lean_obj_tag(v___x_4076_) == 0)
{
lean_object* v_a_4077_; lean_object* v_snd_4078_; lean_object* v_fst_4079_; lean_object* v_fst_4080_; lean_object* v___x_4081_; lean_object* v___x_4082_; lean_object* v___x_4083_; lean_object* v___x_4084_; lean_object* v___x_4085_; 
v_a_4077_ = lean_ctor_get(v___x_4076_, 0);
lean_inc(v_a_4077_);
lean_dec_ref_known(v___x_4076_, 1);
v_snd_4078_ = lean_ctor_get(v_a_4077_, 1);
lean_inc(v_snd_4078_);
v_fst_4079_ = lean_ctor_get(v_a_4077_, 0);
lean_inc_n(v_fst_4079_, 2);
lean_dec(v_a_4077_);
v_fst_4080_ = lean_ctor_get(v_snd_4078_, 0);
lean_inc(v_fst_4080_);
lean_dec(v_snd_4078_);
v___x_4081_ = lean_unsigned_to_nat(1u);
v___x_4082_ = lean_array_get_size(v_graph_4058_);
v___x_4083_ = lean_mk_empty_array_with_capacity(v___x_4081_);
v___x_4084_ = lean_array_push(v___x_4083_, v_fst_4079_);
v___x_4085_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg(v___x_4082_, v_graph_4058_, v_fst_4079_, v___x_4081_, v___x_4084_, v___y_4053_, v___y_4054_, v___y_4055_, v___y_4056_);
lean_dec(v_fst_4079_);
lean_dec_ref(v_graph_4058_);
if (lean_obj_tag(v___x_4085_) == 0)
{
lean_object* v_a_4086_; lean_object* v___x_4088_; uint8_t v_isShared_4089_; uint8_t v_isSharedCheck_4094_; 
v_a_4086_ = lean_ctor_get(v___x_4085_, 0);
v_isSharedCheck_4094_ = !lean_is_exclusive(v___x_4085_);
if (v_isSharedCheck_4094_ == 0)
{
v___x_4088_ = v___x_4085_;
v_isShared_4089_ = v_isSharedCheck_4094_;
goto v_resetjp_4087_;
}
else
{
lean_inc(v_a_4086_);
lean_dec(v___x_4085_);
v___x_4088_ = lean_box(0);
v_isShared_4089_ = v_isSharedCheck_4094_;
goto v_resetjp_4087_;
}
v_resetjp_4087_:
{
lean_object* v___x_4090_; lean_object* v___x_4092_; 
v___x_4090_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4090_, 0, v_fst_4080_);
lean_ctor_set(v___x_4090_, 1, v_a_4086_);
lean_ctor_set(v___x_4090_, 2, v_revDeps_4059_);
if (v_isShared_4089_ == 0)
{
lean_ctor_set(v___x_4088_, 0, v___x_4090_);
v___x_4092_ = v___x_4088_;
goto v_reusejp_4091_;
}
else
{
lean_object* v_reuseFailAlloc_4093_; 
v_reuseFailAlloc_4093_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4093_, 0, v___x_4090_);
v___x_4092_ = v_reuseFailAlloc_4093_;
goto v_reusejp_4091_;
}
v_reusejp_4091_:
{
return v___x_4092_;
}
}
}
else
{
lean_object* v_a_4095_; lean_object* v___x_4097_; uint8_t v_isShared_4098_; uint8_t v_isSharedCheck_4102_; 
lean_dec(v_fst_4080_);
lean_dec_ref(v_revDeps_4059_);
v_a_4095_ = lean_ctor_get(v___x_4085_, 0);
v_isSharedCheck_4102_ = !lean_is_exclusive(v___x_4085_);
if (v_isSharedCheck_4102_ == 0)
{
v___x_4097_ = v___x_4085_;
v_isShared_4098_ = v_isSharedCheck_4102_;
goto v_resetjp_4096_;
}
else
{
lean_inc(v_a_4095_);
lean_dec(v___x_4085_);
v___x_4097_ = lean_box(0);
v_isShared_4098_ = v_isSharedCheck_4102_;
goto v_resetjp_4096_;
}
v_resetjp_4096_:
{
lean_object* v___x_4100_; 
if (v_isShared_4098_ == 0)
{
v___x_4100_ = v___x_4097_;
goto v_reusejp_4099_;
}
else
{
lean_object* v_reuseFailAlloc_4101_; 
v_reuseFailAlloc_4101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4101_, 0, v_a_4095_);
v___x_4100_ = v_reuseFailAlloc_4101_;
goto v_reusejp_4099_;
}
v_reusejp_4099_:
{
return v___x_4100_;
}
}
}
}
else
{
lean_object* v_a_4103_; lean_object* v___x_4105_; uint8_t v_isShared_4106_; uint8_t v_isSharedCheck_4110_; 
lean_dec_ref(v_revDeps_4059_);
lean_dec_ref(v_graph_4058_);
v_a_4103_ = lean_ctor_get(v___x_4076_, 0);
v_isSharedCheck_4110_ = !lean_is_exclusive(v___x_4076_);
if (v_isSharedCheck_4110_ == 0)
{
v___x_4105_ = v___x_4076_;
v_isShared_4106_ = v_isSharedCheck_4110_;
goto v_resetjp_4104_;
}
else
{
lean_inc(v_a_4103_);
lean_dec(v___x_4076_);
v___x_4105_ = lean_box(0);
v_isShared_4106_ = v_isSharedCheck_4110_;
goto v_resetjp_4104_;
}
v_resetjp_4104_:
{
lean_object* v___x_4108_; 
if (v_isShared_4106_ == 0)
{
v___x_4108_ = v___x_4105_;
goto v_reusejp_4107_;
}
else
{
lean_object* v_reuseFailAlloc_4109_; 
v_reuseFailAlloc_4109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4109_, 0, v_a_4103_);
v___x_4108_ = v_reuseFailAlloc_4109_;
goto v_reusejp_4107_;
}
v_reusejp_4107_:
{
return v___x_4108_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamPerms___lam__0___boxed(lean_object* v_a_4113_, lean_object* v___x_4114_, lean_object* v___x_4115_, lean_object* v_xs_4116_, lean_object* v_x_4117_, lean_object* v___y_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_){
_start:
{
lean_object* v_res_4123_; 
v_res_4123_ = l_Lean_Elab_getFixedParamPerms___lam__0(v_a_4113_, v___x_4114_, v___x_4115_, v_xs_4116_, v_x_4117_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
lean_dec(v___y_4121_);
lean_dec_ref(v___y_4120_);
lean_dec(v___y_4119_);
lean_dec_ref(v___y_4118_);
lean_dec_ref(v_x_4117_);
lean_dec_ref(v___x_4114_);
return v_res_4123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamPerms(lean_object* v_preDefs_4124_, lean_object* v_a_4125_, lean_object* v_a_4126_, lean_object* v_a_4127_, lean_object* v_a_4128_){
_start:
{
lean_object* v___x_4130_; lean_object* v___x_4131_; lean_object* v___x_4132_; 
v___x_4130_ = l_Lean_Elab_instInhabitedPreDefinition_default;
v___x_4131_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
lean_inc_ref(v_preDefs_4124_);
v___x_4132_ = l_Lean_Elab_getFixedParamsInfo(v_preDefs_4124_, v_a_4125_, v_a_4126_, v_a_4127_, v_a_4128_);
if (lean_obj_tag(v___x_4132_) == 0)
{
lean_object* v_a_4133_; lean_object* v___x_4134_; lean_object* v___x_4135_; lean_object* v_value_4136_; lean_object* v___f_4137_; uint8_t v___x_4138_; lean_object* v___x_4139_; 
v_a_4133_ = lean_ctor_get(v___x_4132_, 0);
lean_inc(v_a_4133_);
lean_dec_ref_known(v___x_4132_, 1);
v___x_4134_ = lean_unsigned_to_nat(0u);
v___x_4135_ = lean_array_get(v___x_4130_, v_preDefs_4124_, v___x_4134_);
lean_dec_ref(v_preDefs_4124_);
v_value_4136_ = lean_ctor_get(v___x_4135_, 7);
lean_inc_ref(v_value_4136_);
lean_dec(v___x_4135_);
v___f_4137_ = lean_alloc_closure((void*)(l_Lean_Elab_getFixedParamPerms___lam__0___boxed), 10, 3);
lean_closure_set(v___f_4137_, 0, v_a_4133_);
lean_closure_set(v___f_4137_, 1, v___x_4131_);
lean_closure_set(v___f_4137_, 2, v___x_4134_);
v___x_4138_ = 0;
v___x_4139_ = l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg(v_value_4136_, v___f_4137_, v___x_4138_, v_a_4125_, v_a_4126_, v_a_4127_, v_a_4128_);
return v___x_4139_;
}
else
{
lean_object* v_a_4140_; lean_object* v___x_4142_; uint8_t v_isShared_4143_; uint8_t v_isSharedCheck_4147_; 
lean_dec_ref(v_preDefs_4124_);
v_a_4140_ = lean_ctor_get(v___x_4132_, 0);
v_isSharedCheck_4147_ = !lean_is_exclusive(v___x_4132_);
if (v_isSharedCheck_4147_ == 0)
{
v___x_4142_ = v___x_4132_;
v_isShared_4143_ = v_isSharedCheck_4147_;
goto v_resetjp_4141_;
}
else
{
lean_inc(v_a_4140_);
lean_dec(v___x_4132_);
v___x_4142_ = lean_box(0);
v_isShared_4143_ = v_isSharedCheck_4147_;
goto v_resetjp_4141_;
}
v_resetjp_4141_:
{
lean_object* v___x_4145_; 
if (v_isShared_4143_ == 0)
{
v___x_4145_ = v___x_4142_;
goto v_reusejp_4144_;
}
else
{
lean_object* v_reuseFailAlloc_4146_; 
v_reuseFailAlloc_4146_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4146_, 0, v_a_4140_);
v___x_4145_ = v_reuseFailAlloc_4146_;
goto v_reusejp_4144_;
}
v_reusejp_4144_:
{
return v___x_4145_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getFixedParamPerms___boxed(lean_object* v_preDefs_4148_, lean_object* v_a_4149_, lean_object* v_a_4150_, lean_object* v_a_4151_, lean_object* v_a_4152_, lean_object* v_a_4153_){
_start:
{
lean_object* v_res_4154_; 
v_res_4154_ = l_Lean_Elab_getFixedParamPerms(v_preDefs_4148_, v_a_4149_, v_a_4150_, v_a_4151_, v_a_4152_);
lean_dec(v_a_4152_);
lean_dec_ref(v_a_4151_);
lean_dec(v_a_4150_);
lean_dec_ref(v_a_4149_);
return v_res_4154_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4(lean_object* v_upperBound_4155_, lean_object* v___x_4156_, lean_object* v___x_4157_, lean_object* v_inst_4158_, lean_object* v_R_4159_, lean_object* v_a_4160_, lean_object* v_b_4161_, lean_object* v_c_4162_, lean_object* v___y_4163_, lean_object* v___y_4164_, lean_object* v___y_4165_, lean_object* v___y_4166_){
_start:
{
lean_object* v___x_4168_; 
v___x_4168_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg(v_upperBound_4155_, v___x_4156_, v___x_4157_, v_a_4160_, v_b_4161_, v___y_4163_, v___y_4164_, v___y_4165_, v___y_4166_);
return v___x_4168_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___boxed(lean_object* v_upperBound_4169_, lean_object* v___x_4170_, lean_object* v___x_4171_, lean_object* v_inst_4172_, lean_object* v_R_4173_, lean_object* v_a_4174_, lean_object* v_b_4175_, lean_object* v_c_4176_, lean_object* v___y_4177_, lean_object* v___y_4178_, lean_object* v___y_4179_, lean_object* v___y_4180_, lean_object* v___y_4181_){
_start:
{
lean_object* v_res_4182_; 
v_res_4182_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4(v_upperBound_4169_, v___x_4170_, v___x_4171_, v_inst_4172_, v_R_4173_, v_a_4174_, v_b_4175_, v_c_4176_, v___y_4177_, v___y_4178_, v___y_4179_, v___y_4180_);
lean_dec(v___y_4180_);
lean_dec_ref(v___y_4179_);
lean_dec(v___y_4178_);
lean_dec_ref(v___y_4177_);
lean_dec_ref(v___x_4171_);
lean_dec_ref(v___x_4170_);
lean_dec(v_upperBound_4169_);
return v_res_4182_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5(lean_object* v_upperBound_4183_, lean_object* v_inst_4184_, lean_object* v_R_4185_, lean_object* v_a_4186_, lean_object* v_b_4187_, lean_object* v_c_4188_, lean_object* v___y_4189_, lean_object* v___y_4190_, lean_object* v___y_4191_, lean_object* v___y_4192_){
_start:
{
lean_object* v___x_4194_; 
v___x_4194_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___redArg(v_upperBound_4183_, v_a_4186_, v_b_4187_, v___y_4189_, v___y_4190_, v___y_4191_, v___y_4192_);
return v___x_4194_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5___boxed(lean_object* v_upperBound_4195_, lean_object* v_inst_4196_, lean_object* v_R_4197_, lean_object* v_a_4198_, lean_object* v_b_4199_, lean_object* v_c_4200_, lean_object* v___y_4201_, lean_object* v___y_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_){
_start:
{
lean_object* v_res_4206_; 
v_res_4206_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__5(v_upperBound_4195_, v_inst_4196_, v_R_4197_, v_a_4198_, v_b_4199_, v_c_4200_, v___y_4201_, v___y_4202_, v___y_4203_, v___y_4204_);
lean_dec(v___y_4204_);
lean_dec_ref(v___y_4203_);
lean_dec(v___y_4202_);
lean_dec_ref(v___y_4201_);
lean_dec(v_upperBound_4195_);
return v_res_4206_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_FixedParamPerm_numFixed_spec__0(lean_object* v_as_4207_, size_t v_i_4208_, size_t v_stop_4209_, lean_object* v_b_4210_){
_start:
{
uint8_t v___x_4211_; 
v___x_4211_ = lean_usize_dec_eq(v_i_4208_, v_stop_4209_);
if (v___x_4211_ == 0)
{
size_t v___x_4212_; size_t v___x_4213_; lean_object* v___x_4214_; 
v___x_4212_ = ((size_t)1ULL);
v___x_4213_ = lean_usize_sub(v_i_4208_, v___x_4212_);
v___x_4214_ = lean_array_uget_borrowed(v_as_4207_, v___x_4213_);
if (lean_obj_tag(v___x_4214_) == 0)
{
v_i_4208_ = v___x_4213_;
goto _start;
}
else
{
lean_object* v___x_4216_; lean_object* v___x_4217_; 
v___x_4216_ = lean_unsigned_to_nat(1u);
v___x_4217_ = lean_nat_add(v_b_4210_, v___x_4216_);
lean_dec(v_b_4210_);
v_i_4208_ = v___x_4213_;
v_b_4210_ = v___x_4217_;
goto _start;
}
}
else
{
return v_b_4210_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_FixedParamPerm_numFixed_spec__0___boxed(lean_object* v_as_4219_, lean_object* v_i_4220_, lean_object* v_stop_4221_, lean_object* v_b_4222_){
_start:
{
size_t v_i_boxed_4223_; size_t v_stop_boxed_4224_; lean_object* v_res_4225_; 
v_i_boxed_4223_ = lean_unbox_usize(v_i_4220_);
lean_dec(v_i_4220_);
v_stop_boxed_4224_ = lean_unbox_usize(v_stop_4221_);
lean_dec(v_stop_4221_);
v_res_4225_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_FixedParamPerm_numFixed_spec__0(v_as_4219_, v_i_boxed_4223_, v_stop_boxed_4224_, v_b_4222_);
lean_dec_ref(v_as_4219_);
return v_res_4225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_numFixed(lean_object* v_perm_4226_){
_start:
{
lean_object* v___x_4227_; lean_object* v___x_4228_; uint8_t v___x_4229_; 
v___x_4227_ = lean_unsigned_to_nat(0u);
v___x_4228_ = lean_array_get_size(v_perm_4226_);
v___x_4229_ = lean_nat_dec_lt(v___x_4227_, v___x_4228_);
if (v___x_4229_ == 0)
{
return v___x_4227_;
}
else
{
size_t v___x_4230_; size_t v___x_4231_; lean_object* v___x_4232_; 
v___x_4230_ = lean_usize_of_nat(v___x_4228_);
v___x_4231_ = ((size_t)0ULL);
v___x_4232_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_FixedParamPerm_numFixed_spec__0(v_perm_4226_, v___x_4230_, v___x_4231_, v___x_4227_);
return v___x_4232_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_numFixed___boxed(lean_object* v_perm_4233_){
_start:
{
lean_object* v_res_4234_; 
v_res_4234_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_4233_);
lean_dec_ref(v_perm_4233_);
return v_res_4234_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_FixedParamPerm_isFixed(lean_object* v_perm_4235_, lean_object* v_i_4236_){
_start:
{
lean_object* v___x_4237_; uint8_t v___x_4238_; 
v___x_4237_ = lean_array_get_size(v_perm_4235_);
v___x_4238_ = lean_nat_dec_lt(v_i_4236_, v___x_4237_);
if (v___x_4238_ == 0)
{
return v___x_4238_;
}
else
{
lean_object* v___x_4239_; 
v___x_4239_ = lean_array_fget_borrowed(v_perm_4235_, v_i_4236_);
if (lean_obj_tag(v___x_4239_) == 0)
{
uint8_t v___x_4240_; 
v___x_4240_ = 0;
return v___x_4240_;
}
else
{
return v___x_4238_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_isFixed___boxed(lean_object* v_perm_4241_, lean_object* v_i_4242_){
_start:
{
uint8_t v_res_4243_; lean_object* v_r_4244_; 
v_res_4243_ = l_Lean_Elab_FixedParamPerm_isFixed(v_perm_4241_, v_i_4242_);
lean_dec(v_i_4242_);
lean_dec_ref(v_perm_4241_);
v_r_4244_ = lean_box(v_res_4243_);
return v_r_4244_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(lean_object* v_msg_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_, lean_object* v___y_4248_, lean_object* v___y_4249_){
_start:
{
lean_object* v___f_4251_; lean_object* v___x_757__overap_4252_; lean_object* v___x_4253_; 
v___f_4251_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_757__overap_4252_ = lean_panic_fn_borrowed(v___f_4251_, v_msg_4245_);
lean_inc(v___y_4249_);
lean_inc_ref(v___y_4248_);
lean_inc(v___y_4247_);
lean_inc_ref(v___y_4246_);
v___x_4253_ = lean_apply_5(v___x_757__overap_4252_, v___y_4246_, v___y_4247_, v___y_4248_, v___y_4249_, lean_box(0));
return v___x_4253_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg___boxed(lean_object* v_msg_4254_, lean_object* v___y_4255_, lean_object* v___y_4256_, lean_object* v___y_4257_, lean_object* v___y_4258_, lean_object* v___y_4259_){
_start:
{
lean_object* v_res_4260_; 
v_res_4260_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v_msg_4254_, v___y_4255_, v___y_4256_, v___y_4257_, v___y_4258_);
lean_dec(v___y_4258_);
lean_dec_ref(v___y_4257_);
lean_dec(v___y_4256_);
lean_dec_ref(v___y_4255_);
return v_res_4260_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0(lean_object* v_00_u03b1_4261_, lean_object* v_msg_4262_, lean_object* v___y_4263_, lean_object* v___y_4264_, lean_object* v___y_4265_, lean_object* v___y_4266_){
_start:
{
lean_object* v___x_4268_; 
v___x_4268_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v_msg_4262_, v___y_4263_, v___y_4264_, v___y_4265_, v___y_4266_);
return v___x_4268_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___boxed(lean_object* v_00_u03b1_4269_, lean_object* v_msg_4270_, lean_object* v___y_4271_, lean_object* v___y_4272_, lean_object* v___y_4273_, lean_object* v___y_4274_, lean_object* v___y_4275_){
_start:
{
lean_object* v_res_4276_; 
v_res_4276_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0(v_00_u03b1_4269_, v_msg_4270_, v___y_4271_, v___y_4272_, v___y_4273_, v___y_4274_);
lean_dec(v___y_4274_);
lean_dec_ref(v___y_4273_);
lean_dec(v___y_4272_);
lean_dec_ref(v___y_4271_);
return v_res_4276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(lean_object* v_type_4277_, lean_object* v_maxFVars_x3f_4278_, lean_object* v_k_4279_, uint8_t v_cleanupAnnotations_4280_, uint8_t v_whnfType_4281_, lean_object* v___y_4282_, lean_object* v___y_4283_, lean_object* v___y_4284_, lean_object* v___y_4285_){
_start:
{
lean_object* v___f_4287_; lean_object* v___x_4288_; 
v___f_4287_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_4287_, 0, v_k_4279_);
v___x_4288_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_4277_, v_maxFVars_x3f_4278_, v___f_4287_, v_cleanupAnnotations_4280_, v_whnfType_4281_, v___y_4282_, v___y_4283_, v___y_4284_, v___y_4285_);
if (lean_obj_tag(v___x_4288_) == 0)
{
lean_object* v_a_4289_; lean_object* v___x_4291_; uint8_t v_isShared_4292_; uint8_t v_isSharedCheck_4296_; 
v_a_4289_ = lean_ctor_get(v___x_4288_, 0);
v_isSharedCheck_4296_ = !lean_is_exclusive(v___x_4288_);
if (v_isSharedCheck_4296_ == 0)
{
v___x_4291_ = v___x_4288_;
v_isShared_4292_ = v_isSharedCheck_4296_;
goto v_resetjp_4290_;
}
else
{
lean_inc(v_a_4289_);
lean_dec(v___x_4288_);
v___x_4291_ = lean_box(0);
v_isShared_4292_ = v_isSharedCheck_4296_;
goto v_resetjp_4290_;
}
v_resetjp_4290_:
{
lean_object* v___x_4294_; 
if (v_isShared_4292_ == 0)
{
v___x_4294_ = v___x_4291_;
goto v_reusejp_4293_;
}
else
{
lean_object* v_reuseFailAlloc_4295_; 
v_reuseFailAlloc_4295_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4295_, 0, v_a_4289_);
v___x_4294_ = v_reuseFailAlloc_4295_;
goto v_reusejp_4293_;
}
v_reusejp_4293_:
{
return v___x_4294_;
}
}
}
else
{
lean_object* v_a_4297_; lean_object* v___x_4299_; uint8_t v_isShared_4300_; uint8_t v_isSharedCheck_4304_; 
v_a_4297_ = lean_ctor_get(v___x_4288_, 0);
v_isSharedCheck_4304_ = !lean_is_exclusive(v___x_4288_);
if (v_isSharedCheck_4304_ == 0)
{
v___x_4299_ = v___x_4288_;
v_isShared_4300_ = v_isSharedCheck_4304_;
goto v_resetjp_4298_;
}
else
{
lean_inc(v_a_4297_);
lean_dec(v___x_4288_);
v___x_4299_ = lean_box(0);
v_isShared_4300_ = v_isSharedCheck_4304_;
goto v_resetjp_4298_;
}
v_resetjp_4298_:
{
lean_object* v___x_4302_; 
if (v_isShared_4300_ == 0)
{
v___x_4302_ = v___x_4299_;
goto v_reusejp_4301_;
}
else
{
lean_object* v_reuseFailAlloc_4303_; 
v_reuseFailAlloc_4303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4303_, 0, v_a_4297_);
v___x_4302_ = v_reuseFailAlloc_4303_;
goto v_reusejp_4301_;
}
v_reusejp_4301_:
{
return v___x_4302_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg___boxed(lean_object* v_type_4305_, lean_object* v_maxFVars_x3f_4306_, lean_object* v_k_4307_, lean_object* v_cleanupAnnotations_4308_, lean_object* v_whnfType_4309_, lean_object* v___y_4310_, lean_object* v___y_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_4315_; uint8_t v_whnfType_boxed_4316_; lean_object* v_res_4317_; 
v_cleanupAnnotations_boxed_4315_ = lean_unbox(v_cleanupAnnotations_4308_);
v_whnfType_boxed_4316_ = lean_unbox(v_whnfType_4309_);
v_res_4317_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(v_type_4305_, v_maxFVars_x3f_4306_, v_k_4307_, v_cleanupAnnotations_boxed_4315_, v_whnfType_boxed_4316_, v___y_4310_, v___y_4311_, v___y_4312_, v___y_4313_);
lean_dec(v___y_4313_);
lean_dec_ref(v___y_4312_);
lean_dec(v___y_4311_);
lean_dec_ref(v___y_4310_);
return v_res_4317_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1(lean_object* v_00_u03b1_4318_, lean_object* v_type_4319_, lean_object* v_maxFVars_x3f_4320_, lean_object* v_k_4321_, uint8_t v_cleanupAnnotations_4322_, uint8_t v_whnfType_4323_, lean_object* v___y_4324_, lean_object* v___y_4325_, lean_object* v___y_4326_, lean_object* v___y_4327_){
_start:
{
lean_object* v___x_4329_; 
v___x_4329_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(v_type_4319_, v_maxFVars_x3f_4320_, v_k_4321_, v_cleanupAnnotations_4322_, v_whnfType_4323_, v___y_4324_, v___y_4325_, v___y_4326_, v___y_4327_);
return v___x_4329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___boxed(lean_object* v_00_u03b1_4330_, lean_object* v_type_4331_, lean_object* v_maxFVars_x3f_4332_, lean_object* v_k_4333_, lean_object* v_cleanupAnnotations_4334_, lean_object* v_whnfType_4335_, lean_object* v___y_4336_, lean_object* v___y_4337_, lean_object* v___y_4338_, lean_object* v___y_4339_, lean_object* v___y_4340_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_4341_; uint8_t v_whnfType_boxed_4342_; lean_object* v_res_4343_; 
v_cleanupAnnotations_boxed_4341_ = lean_unbox(v_cleanupAnnotations_4334_);
v_whnfType_boxed_4342_ = lean_unbox(v_whnfType_4335_);
v_res_4343_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1(v_00_u03b1_4330_, v_type_4331_, v_maxFVars_x3f_4332_, v_k_4333_, v_cleanupAnnotations_boxed_4341_, v_whnfType_boxed_4342_, v___y_4336_, v___y_4337_, v___y_4338_, v___y_4339_);
lean_dec(v___y_4339_);
lean_dec_ref(v___y_4338_);
lean_dec(v___y_4337_);
lean_dec_ref(v___y_4336_);
return v_res_4343_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__2(void){
_start:
{
lean_object* v___x_4346_; lean_object* v___x_4347_; lean_object* v___x_4348_; lean_object* v___x_4349_; lean_object* v___x_4350_; lean_object* v___x_4351_; 
v___x_4346_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__1));
v___x_4347_ = lean_unsigned_to_nat(6u);
v___x_4348_ = lean_unsigned_to_nat(329u);
v___x_4349_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__0));
v___x_4350_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4351_ = l_mkPanicMessageWithDecl(v___x_4350_, v___x_4349_, v___x_4348_, v___x_4347_, v___x_4346_);
return v___x_4351_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4355_; lean_object* v___x_4356_; lean_object* v___x_4357_; lean_object* v___x_4358_; lean_object* v___x_4359_; lean_object* v___x_4360_; 
v___x_4355_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__0));
v___x_4356_ = lean_unsigned_to_nat(8u);
v___x_4357_ = lean_unsigned_to_nat(322u);
v___x_4358_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__0));
v___x_4359_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4360_ = l_mkPanicMessageWithDecl(v___x_4359_, v___x_4358_, v___x_4357_, v___x_4356_, v___x_4355_);
return v___x_4360_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4362_; lean_object* v___x_4363_; lean_object* v___x_4364_; lean_object* v___x_4365_; lean_object* v___x_4366_; lean_object* v___x_4367_; 
v___x_4362_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__2));
v___x_4363_ = lean_unsigned_to_nat(8u);
v___x_4364_ = lean_unsigned_to_nat(325u);
v___x_4365_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__0));
v___x_4366_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4367_ = l_mkPanicMessageWithDecl(v___x_4366_, v___x_4365_, v___x_4364_, v___x_4363_, v___x_4362_);
return v___x_4367_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__5(void){
_start:
{
lean_object* v___x_4369_; lean_object* v___x_4370_; lean_object* v___x_4371_; lean_object* v___x_4372_; lean_object* v___x_4373_; lean_object* v___x_4374_; 
v___x_4369_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__4));
v___x_4370_ = lean_unsigned_to_nat(8u);
v___x_4371_ = lean_unsigned_to_nat(324u);
v___x_4372_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__0));
v___x_4373_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4374_ = l_mkPanicMessageWithDecl(v___x_4373_, v___x_4372_, v___x_4371_, v___x_4370_, v___x_4369_);
return v___x_4374_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0(lean_object* v___x_4375_, lean_object* v___x_4376_, lean_object* v_xs_4377_, lean_object* v_val_4378_, lean_object* v_i_4379_, lean_object* v_perm_4380_, lean_object* v_k_4381_, lean_object* v_xs_x27_4382_, lean_object* v_type_4383_, lean_object* v___y_4384_, lean_object* v___y_4385_, lean_object* v___y_4386_, lean_object* v___y_4387_){
_start:
{
lean_object* v___x_4389_; uint8_t v___x_4390_; 
v___x_4389_ = lean_array_get_size(v_xs_x27_4382_);
v___x_4390_ = lean_nat_dec_eq(v___x_4389_, v___x_4375_);
if (v___x_4390_ == 0)
{
lean_object* v___x_4391_; lean_object* v___x_4392_; 
lean_dec_ref(v_type_4383_);
lean_dec_ref(v_k_4381_);
lean_dec_ref(v_perm_4380_);
lean_dec_ref(v_xs_4377_);
v___x_4391_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__1, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__1);
v___x_4392_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v___x_4391_, v___y_4384_, v___y_4385_, v___y_4386_, v___y_4387_);
return v___x_4392_;
}
else
{
lean_object* v___x_4393_; lean_object* v_x_4394_; lean_object* v___x_4395_; 
v___x_4393_ = lean_unsigned_to_nat(0u);
v_x_4394_ = lean_array_get_borrowed(v___x_4376_, v_xs_x27_4382_, v___x_4393_);
lean_inc(v_x_4394_);
v___x_4395_ = lean_infer_type(v_x_4394_, v___y_4384_, v___y_4385_, v___y_4386_, v___y_4387_);
if (lean_obj_tag(v___x_4395_) == 0)
{
lean_object* v_a_4396_; uint8_t v___x_4397_; 
v_a_4396_ = lean_ctor_get(v___x_4395_, 0);
lean_inc(v_a_4396_);
lean_dec_ref_known(v___x_4395_, 1);
v___x_4397_ = l_Lean_Expr_hasLooseBVars(v_a_4396_);
lean_dec(v_a_4396_);
if (v___x_4397_ == 0)
{
lean_object* v___x_4398_; uint8_t v___x_4399_; 
v___x_4398_ = lean_array_get_size(v_xs_4377_);
v___x_4399_ = lean_nat_dec_lt(v_val_4378_, v___x_4398_);
if (v___x_4399_ == 0)
{
lean_object* v___x_4400_; lean_object* v___x_4401_; 
lean_dec_ref(v_type_4383_);
lean_dec_ref(v_k_4381_);
lean_dec_ref(v_perm_4380_);
lean_dec_ref(v_xs_4377_);
v___x_4400_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__3, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__3_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__3);
v___x_4401_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v___x_4400_, v___y_4384_, v___y_4385_, v___y_4386_, v___y_4387_);
return v___x_4401_;
}
else
{
lean_object* v___x_4402_; lean_object* v___x_4403_; lean_object* v___x_4404_; 
v___x_4402_ = lean_nat_add(v_i_4379_, v___x_4375_);
lean_inc(v_x_4394_);
v___x_4403_ = lean_array_set(v_xs_4377_, v_val_4378_, v_x_4394_);
v___x_4404_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(v_perm_4380_, v_k_4381_, v___x_4402_, v_type_4383_, v___x_4403_, v___y_4384_, v___y_4385_, v___y_4386_, v___y_4387_);
return v___x_4404_;
}
}
else
{
lean_object* v___x_4405_; lean_object* v___x_4406_; 
lean_dec_ref(v_type_4383_);
lean_dec_ref(v_k_4381_);
lean_dec_ref(v_perm_4380_);
lean_dec_ref(v_xs_4377_);
v___x_4405_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__5, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__5_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__5);
v___x_4406_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v___x_4405_, v___y_4384_, v___y_4385_, v___y_4386_, v___y_4387_);
return v___x_4406_;
}
}
else
{
lean_object* v_a_4407_; lean_object* v___x_4409_; uint8_t v_isShared_4410_; uint8_t v_isSharedCheck_4414_; 
lean_dec_ref(v_type_4383_);
lean_dec_ref(v_k_4381_);
lean_dec_ref(v_perm_4380_);
lean_dec_ref(v_xs_4377_);
v_a_4407_ = lean_ctor_get(v___x_4395_, 0);
v_isSharedCheck_4414_ = !lean_is_exclusive(v___x_4395_);
if (v_isSharedCheck_4414_ == 0)
{
v___x_4409_ = v___x_4395_;
v_isShared_4410_ = v_isSharedCheck_4414_;
goto v_resetjp_4408_;
}
else
{
lean_inc(v_a_4407_);
lean_dec(v___x_4395_);
v___x_4409_ = lean_box(0);
v_isShared_4410_ = v_isSharedCheck_4414_;
goto v_resetjp_4408_;
}
v_resetjp_4408_:
{
lean_object* v___x_4412_; 
if (v_isShared_4410_ == 0)
{
v___x_4412_ = v___x_4409_;
goto v_reusejp_4411_;
}
else
{
lean_object* v_reuseFailAlloc_4413_; 
v_reuseFailAlloc_4413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4413_, 0, v_a_4407_);
v___x_4412_ = v_reuseFailAlloc_4413_;
goto v_reusejp_4411_;
}
v_reusejp_4411_:
{
return v___x_4412_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___boxed(lean_object* v___x_4415_, lean_object* v___x_4416_, lean_object* v_xs_4417_, lean_object* v_val_4418_, lean_object* v_i_4419_, lean_object* v_perm_4420_, lean_object* v_k_4421_, lean_object* v_xs_x27_4422_, lean_object* v_type_4423_, lean_object* v___y_4424_, lean_object* v___y_4425_, lean_object* v___y_4426_, lean_object* v___y_4427_, lean_object* v___y_4428_){
_start:
{
lean_object* v_res_4429_; 
v_res_4429_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0(v___x_4415_, v___x_4416_, v_xs_4417_, v_val_4418_, v_i_4419_, v_perm_4420_, v_k_4421_, v_xs_x27_4422_, v_type_4423_, v___y_4424_, v___y_4425_, v___y_4426_, v___y_4427_);
lean_dec(v___y_4427_);
lean_dec_ref(v___y_4426_);
lean_dec(v___y_4425_);
lean_dec_ref(v___y_4424_);
lean_dec_ref(v_xs_x27_4422_);
lean_dec(v_i_4419_);
lean_dec(v_val_4418_);
lean_dec_ref(v___x_4416_);
lean_dec(v___x_4415_);
return v_res_4429_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(lean_object* v_perm_4430_, lean_object* v_k_4431_, lean_object* v_i_4432_, lean_object* v_type_4433_, lean_object* v_xs_4434_, lean_object* v_a_4435_, lean_object* v_a_4436_, lean_object* v_a_4437_, lean_object* v_a_4438_){
_start:
{
lean_object* v___x_4440_; uint8_t v___x_4441_; 
v___x_4440_ = lean_array_get_size(v_perm_4430_);
v___x_4441_ = lean_nat_dec_lt(v_i_4432_, v___x_4440_);
if (v___x_4441_ == 0)
{
lean_object* v___x_4442_; 
lean_dec_ref(v_type_4433_);
lean_dec(v_i_4432_);
lean_dec_ref(v_perm_4430_);
lean_inc(v_a_4438_);
lean_inc_ref(v_a_4437_);
lean_inc(v_a_4436_);
lean_inc_ref(v_a_4435_);
v___x_4442_ = lean_apply_6(v_k_4431_, v_xs_4434_, v_a_4435_, v_a_4436_, v_a_4437_, v_a_4438_, lean_box(0));
return v___x_4442_;
}
else
{
lean_object* v___x_4443_; 
v___x_4443_ = lean_array_fget_borrowed(v_perm_4430_, v_i_4432_);
if (lean_obj_tag(v___x_4443_) == 0)
{
lean_object* v___x_4444_; 
v___x_4444_ = lean_whnf(v_type_4433_, v_a_4435_, v_a_4436_, v_a_4437_, v_a_4438_);
if (lean_obj_tag(v___x_4444_) == 0)
{
lean_object* v_a_4445_; uint8_t v___x_4446_; 
v_a_4445_ = lean_ctor_get(v___x_4444_, 0);
lean_inc(v_a_4445_);
lean_dec_ref_known(v___x_4444_, 1);
v___x_4446_ = l_Lean_Expr_isForall(v_a_4445_);
if (v___x_4446_ == 0)
{
lean_object* v___x_4447_; lean_object* v___x_4448_; 
lean_dec(v_a_4445_);
lean_dec_ref(v_xs_4434_);
lean_dec(v_i_4432_);
lean_dec_ref(v_k_4431_);
lean_dec_ref(v_perm_4430_);
v___x_4447_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__2, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__2);
v___x_4448_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__0___redArg(v___x_4447_, v_a_4435_, v_a_4436_, v_a_4437_, v_a_4438_);
return v___x_4448_;
}
else
{
lean_object* v___x_4449_; lean_object* v___x_4450_; lean_object* v___x_4451_; 
v___x_4449_ = lean_unsigned_to_nat(1u);
v___x_4450_ = lean_nat_add(v_i_4432_, v___x_4449_);
lean_dec(v_i_4432_);
v___x_4451_ = l_Lean_Expr_bindingBody_x21(v_a_4445_);
lean_dec(v_a_4445_);
v_i_4432_ = v___x_4450_;
v_type_4433_ = v___x_4451_;
goto _start;
}
}
else
{
lean_object* v_a_4453_; lean_object* v___x_4455_; uint8_t v_isShared_4456_; uint8_t v_isSharedCheck_4460_; 
lean_dec_ref(v_xs_4434_);
lean_dec(v_i_4432_);
lean_dec_ref(v_k_4431_);
lean_dec_ref(v_perm_4430_);
v_a_4453_ = lean_ctor_get(v___x_4444_, 0);
v_isSharedCheck_4460_ = !lean_is_exclusive(v___x_4444_);
if (v_isSharedCheck_4460_ == 0)
{
v___x_4455_ = v___x_4444_;
v_isShared_4456_ = v_isSharedCheck_4460_;
goto v_resetjp_4454_;
}
else
{
lean_inc(v_a_4453_);
lean_dec(v___x_4444_);
v___x_4455_ = lean_box(0);
v_isShared_4456_ = v_isSharedCheck_4460_;
goto v_resetjp_4454_;
}
v_resetjp_4454_:
{
lean_object* v___x_4458_; 
if (v_isShared_4456_ == 0)
{
v___x_4458_ = v___x_4455_;
goto v_reusejp_4457_;
}
else
{
lean_object* v_reuseFailAlloc_4459_; 
v_reuseFailAlloc_4459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4459_, 0, v_a_4453_);
v___x_4458_ = v_reuseFailAlloc_4459_;
goto v_reusejp_4457_;
}
v_reusejp_4457_:
{
return v___x_4458_;
}
}
}
}
else
{
lean_object* v_val_4461_; lean_object* v___x_4462_; lean_object* v___x_4463_; lean_object* v___f_4464_; lean_object* v___x_4465_; uint8_t v___x_4466_; lean_object* v___x_4467_; 
v_val_4461_ = lean_ctor_get(v___x_4443_, 0);
lean_inc(v_val_4461_);
v___x_4462_ = l_Lean_instInhabitedExpr;
v___x_4463_ = lean_unsigned_to_nat(1u);
v___f_4464_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___boxed), 14, 7);
lean_closure_set(v___f_4464_, 0, v___x_4463_);
lean_closure_set(v___f_4464_, 1, v___x_4462_);
lean_closure_set(v___f_4464_, 2, v_xs_4434_);
lean_closure_set(v___f_4464_, 3, v_val_4461_);
lean_closure_set(v___f_4464_, 4, v_i_4432_);
lean_closure_set(v___f_4464_, 5, v_perm_4430_);
lean_closure_set(v___f_4464_, 6, v_k_4431_);
v___x_4465_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__3));
v___x_4466_ = 0;
v___x_4467_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(v_type_4433_, v___x_4465_, v___f_4464_, v___x_4441_, v___x_4466_, v_a_4435_, v_a_4436_, v_a_4437_, v_a_4438_);
return v___x_4467_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___boxed(lean_object* v_perm_4468_, lean_object* v_k_4469_, lean_object* v_i_4470_, lean_object* v_type_4471_, lean_object* v_xs_4472_, lean_object* v_a_4473_, lean_object* v_a_4474_, lean_object* v_a_4475_, lean_object* v_a_4476_, lean_object* v_a_4477_){
_start:
{
lean_object* v_res_4478_; 
v_res_4478_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(v_perm_4468_, v_k_4469_, v_i_4470_, v_type_4471_, v_xs_4472_, v_a_4473_, v_a_4474_, v_a_4475_, v_a_4476_);
lean_dec(v_a_4476_);
lean_dec_ref(v_a_4475_);
lean_dec(v_a_4474_);
lean_dec_ref(v_a_4473_);
return v_res_4478_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go(lean_object* v_00_u03b1_4479_, lean_object* v_perm_4480_, lean_object* v_k_4481_, lean_object* v_i_4482_, lean_object* v_type_4483_, lean_object* v_xs_4484_, lean_object* v_a_4485_, lean_object* v_a_4486_, lean_object* v_a_4487_, lean_object* v_a_4488_){
_start:
{
lean_object* v___x_4490_; 
v___x_4490_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(v_perm_4480_, v_k_4481_, v_i_4482_, v_type_4483_, v_xs_4484_, v_a_4485_, v_a_4486_, v_a_4487_, v_a_4488_);
return v___x_4490_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___boxed(lean_object* v_00_u03b1_4491_, lean_object* v_perm_4492_, lean_object* v_k_4493_, lean_object* v_i_4494_, lean_object* v_type_4495_, lean_object* v_xs_4496_, lean_object* v_a_4497_, lean_object* v_a_4498_, lean_object* v_a_4499_, lean_object* v_a_4500_, lean_object* v_a_4501_){
_start:
{
lean_object* v_res_4502_; 
v_res_4502_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go(v_00_u03b1_4491_, v_perm_4492_, v_k_4493_, v_i_4494_, v_type_4495_, v_xs_4496_, v_a_4497_, v_a_4498_, v_a_4499_, v_a_4500_);
lean_dec(v_a_4500_);
lean_dec_ref(v_a_4499_);
lean_dec(v_a_4498_);
lean_dec_ref(v_a_4497_);
return v_res_4502_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__0(void){
_start:
{
lean_object* v___x_4503_; lean_object* v___x_4504_; 
v___x_4503_ = lean_unsigned_to_nat(0u);
v___x_4504_ = l_Lean_Level_ofNat(v___x_4503_);
return v___x_4504_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__1(void){
_start:
{
lean_object* v___x_4505_; lean_object* v___x_4506_; 
v___x_4505_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__0, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__0_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__0);
v___x_4506_ = l_Lean_mkSort(v___x_4505_);
return v___x_4506_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg(lean_object* v_perm_4507_, lean_object* v_type_4508_, lean_object* v_k_4509_, lean_object* v_a_4510_, lean_object* v_a_4511_, lean_object* v_a_4512_, lean_object* v_a_4513_){
_start:
{
lean_object* v___x_4515_; lean_object* v___x_4516_; lean_object* v___x_4517_; lean_object* v___x_4518_; lean_object* v___x_4519_; 
v___x_4515_ = lean_unsigned_to_nat(0u);
v___x_4516_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_4507_);
v___x_4517_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__1, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___closed__1);
v___x_4518_ = lean_mk_array(v___x_4516_, v___x_4517_);
v___x_4519_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg(v_perm_4507_, v_k_4509_, v___x_4515_, v_type_4508_, v___x_4518_, v_a_4510_, v_a_4511_, v_a_4512_, v_a_4513_);
return v___x_4519_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg___boxed(lean_object* v_perm_4520_, lean_object* v_type_4521_, lean_object* v_k_4522_, lean_object* v_a_4523_, lean_object* v_a_4524_, lean_object* v_a_4525_, lean_object* v_a_4526_, lean_object* v_a_4527_){
_start:
{
lean_object* v_res_4528_; 
v_res_4528_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg(v_perm_4520_, v_type_4521_, v_k_4522_, v_a_4523_, v_a_4524_, v_a_4525_, v_a_4526_);
lean_dec(v_a_4526_);
lean_dec_ref(v_a_4525_);
lean_dec(v_a_4524_);
lean_dec_ref(v_a_4523_);
return v_res_4528_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl(lean_object* v_00_u03b1_4529_, lean_object* v_perm_4530_, lean_object* v_type_4531_, lean_object* v_k_4532_, lean_object* v_a_4533_, lean_object* v_a_4534_, lean_object* v_a_4535_, lean_object* v_a_4536_){
_start:
{
lean_object* v___x_4538_; 
v___x_4538_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg(v_perm_4530_, v_type_4531_, v_k_4532_, v_a_4533_, v_a_4534_, v_a_4535_, v_a_4536_);
return v___x_4538_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___boxed(lean_object* v_00_u03b1_4539_, lean_object* v_perm_4540_, lean_object* v_type_4541_, lean_object* v_k_4542_, lean_object* v_a_4543_, lean_object* v_a_4544_, lean_object* v_a_4545_, lean_object* v_a_4546_, lean_object* v_a_4547_){
_start:
{
lean_object* v_res_4548_; 
v_res_4548_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl(v_00_u03b1_4539_, v_perm_4540_, v_type_4541_, v_k_4542_, v_a_4543_, v_a_4544_, v_a_4545_, v_a_4546_);
lean_dec(v_a_4546_);
lean_dec_ref(v_a_4545_);
lean_dec(v_a_4544_);
lean_dec_ref(v_a_4543_);
return v_res_4548_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__0(lean_object* v_k_4549_, lean_object* v_runInBase_4550_, lean_object* v_b_4551_, lean_object* v___y_4552_, lean_object* v___y_4553_, lean_object* v___y_4554_, lean_object* v___y_4555_){
_start:
{
lean_object* v___x_4557_; lean_object* v___x_4558_; 
v___x_4557_ = lean_apply_1(v_k_4549_, v_b_4551_);
lean_inc(v___y_4555_);
lean_inc_ref(v___y_4554_);
lean_inc(v___y_4553_);
lean_inc_ref(v___y_4552_);
v___x_4558_ = lean_apply_7(v_runInBase_4550_, lean_box(0), v___x_4557_, v___y_4552_, v___y_4553_, v___y_4554_, v___y_4555_, lean_box(0));
return v___x_4558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__0___boxed(lean_object* v_k_4559_, lean_object* v_runInBase_4560_, lean_object* v_b_4561_, lean_object* v___y_4562_, lean_object* v___y_4563_, lean_object* v___y_4564_, lean_object* v___y_4565_, lean_object* v___y_4566_){
_start:
{
lean_object* v_res_4567_; 
v_res_4567_ = l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__0(v_k_4559_, v_runInBase_4560_, v_b_4561_, v___y_4562_, v___y_4563_, v___y_4564_, v___y_4565_);
lean_dec(v___y_4565_);
lean_dec_ref(v___y_4564_);
lean_dec(v___y_4563_);
lean_dec_ref(v___y_4562_);
return v_res_4567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__1(lean_object* v_k_4568_, lean_object* v_perm_4569_, lean_object* v_type_4570_, lean_object* v_runInBase_4571_, lean_object* v___y_4572_, lean_object* v___y_4573_, lean_object* v___y_4574_, lean_object* v___y_4575_){
_start:
{
lean_object* v___f_4577_; lean_object* v___x_4578_; 
v___f_4577_ = lean_alloc_closure((void*)(l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_4577_, 0, v_k_4568_);
lean_closure_set(v___f_4577_, 1, v_runInBase_4571_);
v___x_4578_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl___redArg(v_perm_4569_, v_type_4570_, v___f_4577_, v___y_4572_, v___y_4573_, v___y_4574_, v___y_4575_);
return v___x_4578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__1___boxed(lean_object* v_k_4579_, lean_object* v_perm_4580_, lean_object* v_type_4581_, lean_object* v_runInBase_4582_, lean_object* v___y_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_, lean_object* v___y_4587_){
_start:
{
lean_object* v_res_4588_; 
v_res_4588_ = l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__1(v_k_4579_, v_perm_4580_, v_type_4581_, v_runInBase_4582_, v___y_4583_, v___y_4584_, v___y_4585_, v___y_4586_);
lean_dec(v___y_4586_);
lean_dec_ref(v___y_4585_);
lean_dec(v___y_4584_);
lean_dec_ref(v___y_4583_);
return v_res_4588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___redArg(lean_object* v_inst_4589_, lean_object* v_inst_4590_, lean_object* v_perm_4591_, lean_object* v_type_4592_, lean_object* v_k_4593_){
_start:
{
lean_object* v_toBind_4594_; lean_object* v_liftWith_4595_; lean_object* v_restoreM_4596_; lean_object* v___f_4597_; lean_object* v___x_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; 
v_toBind_4594_ = lean_ctor_get(v_inst_4590_, 1);
lean_inc(v_toBind_4594_);
lean_dec_ref(v_inst_4590_);
v_liftWith_4595_ = lean_ctor_get(v_inst_4589_, 0);
lean_inc(v_liftWith_4595_);
v_restoreM_4596_ = lean_ctor_get(v_inst_4589_, 1);
lean_inc(v_restoreM_4596_);
lean_dec_ref(v_inst_4589_);
v___f_4597_ = lean_alloc_closure((void*)(l_Lean_Elab_FixedParamPerm_forallTelescope___redArg___lam__1___boxed), 9, 3);
lean_closure_set(v___f_4597_, 0, v_k_4593_);
lean_closure_set(v___f_4597_, 1, v_perm_4591_);
lean_closure_set(v___f_4597_, 2, v_type_4592_);
v___x_4598_ = lean_apply_2(v_liftWith_4595_, lean_box(0), v___f_4597_);
v___x_4599_ = lean_apply_1(v_restoreM_4596_, lean_box(0));
v___x_4600_ = lean_apply_4(v_toBind_4594_, lean_box(0), lean_box(0), v___x_4598_, v___x_4599_);
return v___x_4600_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope(lean_object* v_n_4601_, lean_object* v_00_u03b1_4602_, lean_object* v_inst_4603_, lean_object* v_inst_4604_, lean_object* v_perm_4605_, lean_object* v_type_4606_, lean_object* v_k_4607_){
_start:
{
lean_object* v___x_4608_; 
v___x_4608_ = l_Lean_Elab_FixedParamPerm_forallTelescope___redArg(v_inst_4603_, v_inst_4604_, v_perm_4605_, v_type_4606_, v_k_4607_);
return v___x_4608_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(lean_object* v_msg_4609_, lean_object* v___y_4610_, lean_object* v___y_4611_, lean_object* v___y_4612_, lean_object* v___y_4613_){
_start:
{
lean_object* v___f_4615_; lean_object* v___x_512__overap_4616_; lean_object* v___x_4617_; 
v___f_4615_ = ((lean_object*)(l_panic___at___00Lean_Elab_getFixedParamsInfo_spec__6___closed__0));
v___x_512__overap_4616_ = lean_panic_fn_borrowed(v___f_4615_, v_msg_4609_);
lean_inc(v___y_4613_);
lean_inc_ref(v___y_4612_);
lean_inc(v___y_4611_);
lean_inc_ref(v___y_4610_);
v___x_4617_ = lean_apply_5(v___x_512__overap_4616_, v___y_4610_, v___y_4611_, v___y_4612_, v___y_4613_, lean_box(0));
return v___x_4617_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0___boxed(lean_object* v_msg_4618_, lean_object* v___y_4619_, lean_object* v___y_4620_, lean_object* v___y_4621_, lean_object* v___y_4622_, lean_object* v___y_4623_){
_start:
{
lean_object* v_res_4624_; 
v_res_4624_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v_msg_4618_, v___y_4619_, v___y_4620_, v___y_4621_, v___y_4622_);
lean_dec(v___y_4622_);
lean_dec_ref(v___y_4621_);
lean_dec(v___y_4620_);
lean_dec_ref(v___y_4619_);
return v_res_4624_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4627_; lean_object* v___x_4628_; lean_object* v___x_4629_; lean_object* v___x_4630_; lean_object* v___x_4631_; lean_object* v___x_4632_; 
v___x_4627_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__1));
v___x_4628_ = lean_unsigned_to_nat(10u);
v___x_4629_ = lean_unsigned_to_nat(353u);
v___x_4630_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__0));
v___x_4631_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4632_ = l_mkPanicMessageWithDecl(v___x_4631_, v___x_4630_, v___x_4629_, v___x_4628_, v___x_4627_);
return v___x_4632_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___boxed(lean_object* v___x_4633_, lean_object* v_xs_4634_, lean_object* v_tail_4635_, lean_object* v_ys_4636_, lean_object* v_type_4637_, lean_object* v___y_4638_, lean_object* v___y_4639_, lean_object* v___y_4640_, lean_object* v___y_4641_, lean_object* v___y_4642_){
_start:
{
lean_object* v_res_4643_; 
v_res_4643_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0(v___x_4633_, v_xs_4634_, v_tail_4635_, v_ys_4636_, v_type_4637_, v___y_4638_, v___y_4639_, v___y_4640_, v___y_4641_);
lean_dec(v___y_4641_);
lean_dec_ref(v___y_4640_);
lean_dec(v___y_4639_);
lean_dec_ref(v___y_4638_);
lean_dec_ref(v_ys_4636_);
lean_dec(v___x_4633_);
return v_res_4643_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___closed__0(void){
_start:
{
lean_object* v___x_4644_; lean_object* v___x_4645_; lean_object* v___x_4646_; lean_object* v___x_4647_; lean_object* v___x_4648_; lean_object* v___x_4649_; 
v___x_4644_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__2));
v___x_4645_ = lean_unsigned_to_nat(8u);
v___x_4646_ = lean_unsigned_to_nat(349u);
v___x_4647_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__0));
v___x_4648_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4649_ = l_mkPanicMessageWithDecl(v___x_4648_, v___x_4647_, v___x_4646_, v___x_4645_, v___x_4644_);
return v___x_4649_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go(lean_object* v_xs_4650_, lean_object* v_x_4651_, lean_object* v_x_4652_, lean_object* v_a_4653_, lean_object* v_a_4654_, lean_object* v_a_4655_, lean_object* v_a_4656_){
_start:
{
if (lean_obj_tag(v_x_4651_) == 0)
{
lean_object* v___x_4658_; 
lean_dec_ref(v_xs_4650_);
v___x_4658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4658_, 0, v_x_4652_);
return v___x_4658_;
}
else
{
lean_object* v_head_4659_; 
v_head_4659_ = lean_ctor_get(v_x_4651_, 0);
if (lean_obj_tag(v_head_4659_) == 0)
{
lean_object* v_tail_4660_; lean_object* v___x_4661_; lean_object* v___f_4662_; lean_object* v___x_4663_; uint8_t v___x_4664_; lean_object* v___x_4665_; 
v_tail_4660_ = lean_ctor_get(v_x_4651_, 1);
lean_inc(v_tail_4660_);
lean_dec_ref_known(v_x_4651_, 2);
v___x_4661_ = lean_unsigned_to_nat(1u);
v___f_4662_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___boxed), 10, 3);
lean_closure_set(v___f_4662_, 0, v___x_4661_);
lean_closure_set(v___f_4662_, 1, v_xs_4650_);
lean_closure_set(v___f_4662_, 2, v_tail_4660_);
v___x_4663_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___closed__3));
v___x_4664_ = 0;
v___x_4665_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go_spec__1___redArg(v_x_4652_, v___x_4663_, v___f_4662_, v___x_4664_, v___x_4664_, v_a_4653_, v_a_4654_, v_a_4655_, v_a_4656_);
return v___x_4665_;
}
else
{
lean_object* v_tail_4666_; lean_object* v_val_4667_; lean_object* v___x_4668_; uint8_t v___x_4669_; 
lean_inc_ref(v_head_4659_);
v_tail_4666_ = lean_ctor_get(v_x_4651_, 1);
lean_inc(v_tail_4666_);
lean_dec_ref_known(v_x_4651_, 2);
v_val_4667_ = lean_ctor_get(v_head_4659_, 0);
lean_inc(v_val_4667_);
lean_dec_ref_known(v_head_4659_, 1);
v___x_4668_ = lean_array_get_size(v_xs_4650_);
v___x_4669_ = lean_nat_dec_lt(v_val_4667_, v___x_4668_);
if (v___x_4669_ == 0)
{
lean_object* v___x_4670_; lean_object* v___x_4671_; 
lean_dec(v_val_4667_);
lean_dec(v_tail_4666_);
lean_dec_ref(v_x_4652_);
lean_dec_ref(v_xs_4650_);
v___x_4670_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___closed__0, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___closed__0_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___closed__0);
v___x_4671_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4670_, v_a_4653_, v_a_4654_, v_a_4655_, v_a_4656_);
return v___x_4671_;
}
else
{
lean_object* v___x_4672_; lean_object* v___x_4673_; lean_object* v___x_4674_; lean_object* v___x_4675_; lean_object* v___x_4676_; lean_object* v___x_4677_; 
v___x_4672_ = l_Lean_instInhabitedExpr;
v___x_4673_ = lean_array_get_borrowed(v___x_4672_, v_xs_4650_, v_val_4667_);
lean_dec(v_val_4667_);
v___x_4674_ = lean_unsigned_to_nat(1u);
v___x_4675_ = lean_mk_empty_array_with_capacity(v___x_4674_);
lean_inc(v___x_4673_);
v___x_4676_ = lean_array_push(v___x_4675_, v___x_4673_);
v___x_4677_ = l_Lean_Meta_instantiateForall(v_x_4652_, v___x_4676_, v_a_4653_, v_a_4654_, v_a_4655_, v_a_4656_);
lean_dec_ref(v___x_4676_);
if (lean_obj_tag(v___x_4677_) == 0)
{
lean_object* v_a_4678_; 
v_a_4678_ = lean_ctor_get(v___x_4677_, 0);
lean_inc(v_a_4678_);
lean_dec_ref_known(v___x_4677_, 1);
v_x_4651_ = v_tail_4666_;
v_x_4652_ = v_a_4678_;
goto _start;
}
else
{
lean_dec(v_tail_4666_);
lean_dec_ref(v_xs_4650_);
return v___x_4677_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0(lean_object* v___x_4680_, lean_object* v_xs_4681_, lean_object* v_tail_4682_, lean_object* v_ys_4683_, lean_object* v_type_4684_, lean_object* v___y_4685_, lean_object* v___y_4686_, lean_object* v___y_4687_, lean_object* v___y_4688_){
_start:
{
lean_object* v___x_4690_; uint8_t v___x_4691_; 
v___x_4690_ = lean_array_get_size(v_ys_4683_);
v___x_4691_ = lean_nat_dec_eq(v___x_4690_, v___x_4680_);
if (v___x_4691_ == 0)
{
lean_object* v___x_4692_; lean_object* v___x_4693_; 
lean_dec_ref(v_type_4684_);
lean_dec(v_tail_4682_);
lean_dec_ref(v_xs_4681_);
v___x_4692_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__2, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___lam__0___closed__2);
v___x_4693_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4692_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_);
return v___x_4693_;
}
else
{
lean_object* v___x_4694_; 
v___x_4694_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go(v_xs_4681_, v_tail_4682_, v_type_4684_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_);
if (lean_obj_tag(v___x_4694_) == 0)
{
lean_object* v_a_4695_; uint8_t v___x_4696_; uint8_t v___x_4697_; lean_object* v___x_4698_; 
v_a_4695_ = lean_ctor_get(v___x_4694_, 0);
lean_inc(v_a_4695_);
lean_dec_ref_known(v___x_4694_, 1);
v___x_4696_ = 0;
v___x_4697_ = 1;
v___x_4698_ = l_Lean_Meta_mkForallFVars(v_ys_4683_, v_a_4695_, v___x_4696_, v___x_4691_, v___x_4691_, v___x_4697_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_);
return v___x_4698_;
}
else
{
return v___x_4694_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go___boxed(lean_object* v_xs_4699_, lean_object* v_x_4700_, lean_object* v_x_4701_, lean_object* v_a_4702_, lean_object* v_a_4703_, lean_object* v_a_4704_, lean_object* v_a_4705_, lean_object* v_a_4706_){
_start:
{
lean_object* v_res_4707_; 
v_res_4707_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go(v_xs_4699_, v_x_4700_, v_x_4701_, v_a_4702_, v_a_4703_, v_a_4704_, v_a_4705_);
lean_dec(v_a_4705_);
lean_dec_ref(v_a_4704_);
lean_dec(v_a_4703_);
lean_dec_ref(v_a_4702_);
return v_res_4707_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerm_instantiateForall___closed__2(void){
_start:
{
lean_object* v___x_4710_; lean_object* v___x_4711_; lean_object* v___x_4712_; lean_object* v___x_4713_; lean_object* v___x_4714_; lean_object* v___x_4715_; 
v___x_4710_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_instantiateForall___closed__1));
v___x_4711_ = lean_unsigned_to_nat(2u);
v___x_4712_ = lean_unsigned_to_nat(343u);
v___x_4713_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_instantiateForall___closed__0));
v___x_4714_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4715_ = l_mkPanicMessageWithDecl(v___x_4714_, v___x_4713_, v___x_4712_, v___x_4711_, v___x_4710_);
return v___x_4715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_instantiateForall(lean_object* v_perm_4716_, lean_object* v_type_u2080_4717_, lean_object* v_xs_4718_, lean_object* v_a_4719_, lean_object* v_a_4720_, lean_object* v_a_4721_, lean_object* v_a_4722_){
_start:
{
lean_object* v___x_4724_; lean_object* v___x_4725_; uint8_t v___x_4726_; 
v___x_4724_ = lean_array_get_size(v_xs_4718_);
v___x_4725_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_4716_);
v___x_4726_ = lean_nat_dec_eq(v___x_4724_, v___x_4725_);
lean_dec(v___x_4725_);
if (v___x_4726_ == 0)
{
lean_object* v___x_4727_; lean_object* v___x_4728_; 
lean_dec_ref(v_xs_4718_);
lean_dec_ref(v_type_u2080_4717_);
lean_dec_ref(v_perm_4716_);
v___x_4727_ = lean_obj_once(&l_Lean_Elab_FixedParamPerm_instantiateForall___closed__2, &l_Lean_Elab_FixedParamPerm_instantiateForall___closed__2_once, _init_l_Lean_Elab_FixedParamPerm_instantiateForall___closed__2);
v___x_4728_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4727_, v_a_4719_, v_a_4720_, v_a_4721_, v_a_4722_);
return v___x_4728_;
}
else
{
lean_object* v_mask_4729_; lean_object* v___x_4730_; 
v_mask_4729_ = lean_array_to_list(v_perm_4716_);
v___x_4730_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go(v_xs_4718_, v_mask_4729_, v_type_u2080_4717_, v_a_4719_, v_a_4720_, v_a_4721_, v_a_4722_);
return v___x_4730_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_instantiateForall___boxed(lean_object* v_perm_4731_, lean_object* v_type_u2080_4732_, lean_object* v_xs_4733_, lean_object* v_a_4734_, lean_object* v_a_4735_, lean_object* v_a_4736_, lean_object* v_a_4737_, lean_object* v_a_4738_){
_start:
{
lean_object* v_res_4739_; 
v_res_4739_ = l_Lean_Elab_FixedParamPerm_instantiateForall(v_perm_4731_, v_type_u2080_4732_, v_xs_4733_, v_a_4734_, v_a_4735_, v_a_4736_, v_a_4737_);
lean_dec(v_a_4737_);
lean_dec_ref(v_a_4736_);
lean_dec(v_a_4735_);
lean_dec_ref(v_a_4734_);
return v_res_4739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg(lean_object* v_e_4740_, lean_object* v_maxFVars_4741_, lean_object* v_k_4742_, uint8_t v_cleanupAnnotations_4743_, lean_object* v___y_4744_, lean_object* v___y_4745_, lean_object* v___y_4746_, lean_object* v___y_4747_){
_start:
{
lean_object* v___f_4749_; uint8_t v___x_4750_; uint8_t v___x_4751_; lean_object* v___x_4752_; lean_object* v___x_4753_; 
v___f_4749_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00Lean_Elab_getParamRevDeps_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_4749_, 0, v_k_4742_);
v___x_4750_ = 1;
v___x_4751_ = 0;
v___x_4752_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4752_, 0, v_maxFVars_4741_);
v___x_4753_ = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_4740_, v___x_4750_, v___x_4751_, v___x_4750_, v___x_4751_, v___x_4752_, v___f_4749_, v_cleanupAnnotations_4743_, v___y_4744_, v___y_4745_, v___y_4746_, v___y_4747_);
lean_dec_ref_known(v___x_4752_, 1);
if (lean_obj_tag(v___x_4753_) == 0)
{
lean_object* v_a_4754_; lean_object* v___x_4756_; uint8_t v_isShared_4757_; uint8_t v_isSharedCheck_4761_; 
v_a_4754_ = lean_ctor_get(v___x_4753_, 0);
v_isSharedCheck_4761_ = !lean_is_exclusive(v___x_4753_);
if (v_isSharedCheck_4761_ == 0)
{
v___x_4756_ = v___x_4753_;
v_isShared_4757_ = v_isSharedCheck_4761_;
goto v_resetjp_4755_;
}
else
{
lean_inc(v_a_4754_);
lean_dec(v___x_4753_);
v___x_4756_ = lean_box(0);
v_isShared_4757_ = v_isSharedCheck_4761_;
goto v_resetjp_4755_;
}
v_resetjp_4755_:
{
lean_object* v___x_4759_; 
if (v_isShared_4757_ == 0)
{
v___x_4759_ = v___x_4756_;
goto v_reusejp_4758_;
}
else
{
lean_object* v_reuseFailAlloc_4760_; 
v_reuseFailAlloc_4760_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4760_, 0, v_a_4754_);
v___x_4759_ = v_reuseFailAlloc_4760_;
goto v_reusejp_4758_;
}
v_reusejp_4758_:
{
return v___x_4759_;
}
}
}
else
{
lean_object* v_a_4762_; lean_object* v___x_4764_; uint8_t v_isShared_4765_; uint8_t v_isSharedCheck_4769_; 
v_a_4762_ = lean_ctor_get(v___x_4753_, 0);
v_isSharedCheck_4769_ = !lean_is_exclusive(v___x_4753_);
if (v_isSharedCheck_4769_ == 0)
{
v___x_4764_ = v___x_4753_;
v_isShared_4765_ = v_isSharedCheck_4769_;
goto v_resetjp_4763_;
}
else
{
lean_inc(v_a_4762_);
lean_dec(v___x_4753_);
v___x_4764_ = lean_box(0);
v_isShared_4765_ = v_isSharedCheck_4769_;
goto v_resetjp_4763_;
}
v_resetjp_4763_:
{
lean_object* v___x_4767_; 
if (v_isShared_4765_ == 0)
{
v___x_4767_ = v___x_4764_;
goto v_reusejp_4766_;
}
else
{
lean_object* v_reuseFailAlloc_4768_; 
v_reuseFailAlloc_4768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4768_, 0, v_a_4762_);
v___x_4767_ = v_reuseFailAlloc_4768_;
goto v_reusejp_4766_;
}
v_reusejp_4766_:
{
return v___x_4767_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg___boxed(lean_object* v_e_4770_, lean_object* v_maxFVars_4771_, lean_object* v_k_4772_, lean_object* v_cleanupAnnotations_4773_, lean_object* v___y_4774_, lean_object* v___y_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_4779_; lean_object* v_res_4780_; 
v_cleanupAnnotations_boxed_4779_ = lean_unbox(v_cleanupAnnotations_4773_);
v_res_4780_ = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg(v_e_4770_, v_maxFVars_4771_, v_k_4772_, v_cleanupAnnotations_boxed_4779_, v___y_4774_, v___y_4775_, v___y_4776_, v___y_4777_);
lean_dec(v___y_4777_);
lean_dec_ref(v___y_4776_);
lean_dec(v___y_4775_);
lean_dec_ref(v___y_4774_);
return v_res_4780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1(lean_object* v_00_u03b1_4781_, lean_object* v_e_4782_, lean_object* v_maxFVars_4783_, lean_object* v_k_4784_, uint8_t v_cleanupAnnotations_4785_, lean_object* v___y_4786_, lean_object* v___y_4787_, lean_object* v___y_4788_, lean_object* v___y_4789_){
_start:
{
lean_object* v___x_4791_; 
v___x_4791_ = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg(v_e_4782_, v_maxFVars_4783_, v_k_4784_, v_cleanupAnnotations_4785_, v___y_4786_, v___y_4787_, v___y_4788_, v___y_4789_);
return v___x_4791_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___boxed(lean_object* v_00_u03b1_4792_, lean_object* v_e_4793_, lean_object* v_maxFVars_4794_, lean_object* v_k_4795_, lean_object* v_cleanupAnnotations_4796_, lean_object* v___y_4797_, lean_object* v___y_4798_, lean_object* v___y_4799_, lean_object* v___y_4800_, lean_object* v___y_4801_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_4802_; lean_object* v_res_4803_; 
v_cleanupAnnotations_boxed_4802_ = lean_unbox(v_cleanupAnnotations_4796_);
v_res_4803_ = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1(v_00_u03b1_4792_, v_e_4793_, v_maxFVars_4794_, v_k_4795_, v_cleanupAnnotations_boxed_4802_, v___y_4797_, v___y_4798_, v___y_4799_, v___y_4800_);
lean_dec(v___y_4800_);
lean_dec_ref(v___y_4799_);
lean_dec(v___y_4798_);
lean_dec_ref(v___y_4797_);
return v_res_4803_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__0(lean_object* v_x_4804_){
_start:
{
if (lean_obj_tag(v_x_4804_) == 0)
{
uint8_t v___x_4805_; 
v___x_4805_ = 1;
return v___x_4805_;
}
else
{
lean_object* v_head_4806_; 
v_head_4806_ = lean_ctor_get(v_x_4804_, 0);
if (lean_obj_tag(v_head_4806_) == 0)
{
lean_object* v_tail_4807_; 
v_tail_4807_ = lean_ctor_get(v_x_4804_, 1);
v_x_4804_ = v_tail_4807_;
goto _start;
}
else
{
uint8_t v___x_4809_; 
v___x_4809_ = 0;
return v___x_4809_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__0___boxed(lean_object* v_x_4810_){
_start:
{
uint8_t v_res_4811_; lean_object* v_r_4812_; 
v_res_4811_ = l_List_all___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__0(v_x_4810_);
lean_dec(v_x_4810_);
v_r_4812_ = lean_box(v_res_4811_);
return v_r_4812_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4815_; lean_object* v___x_4816_; lean_object* v___x_4817_; lean_object* v___x_4818_; lean_object* v___x_4819_; lean_object* v___x_4820_; 
v___x_4815_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__1));
v___x_4816_ = lean_unsigned_to_nat(12u);
v___x_4817_ = lean_unsigned_to_nat(376u);
v___x_4818_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__0));
v___x_4819_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4820_ = l_mkPanicMessageWithDecl(v___x_4819_, v___x_4818_, v___x_4817_, v___x_4816_, v___x_4815_);
return v___x_4820_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___boxed(lean_object* v___x_4821_, lean_object* v_xs_4822_, lean_object* v_tail_4823_, lean_object* v___x_4824_, lean_object* v___x_4825_, lean_object* v_ys_4826_, lean_object* v_value_4827_, lean_object* v___y_4828_, lean_object* v___y_4829_, lean_object* v___y_4830_, lean_object* v___y_4831_, lean_object* v___y_4832_){
_start:
{
uint8_t v___x_1127__boxed_4833_; uint8_t v___x_1128__boxed_4834_; lean_object* v_res_4835_; 
v___x_1127__boxed_4833_ = lean_unbox(v___x_4824_);
v___x_1128__boxed_4834_ = lean_unbox(v___x_4825_);
v_res_4835_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0(v___x_4821_, v_xs_4822_, v_tail_4823_, v___x_1127__boxed_4833_, v___x_1128__boxed_4834_, v_ys_4826_, v_value_4827_, v___y_4828_, v___y_4829_, v___y_4830_, v___y_4831_);
lean_dec(v___y_4831_);
lean_dec_ref(v___y_4830_);
lean_dec(v___y_4829_);
lean_dec_ref(v___y_4828_);
lean_dec_ref(v_ys_4826_);
lean_dec(v___x_4821_);
return v_res_4835_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___closed__0(void){
_start:
{
lean_object* v___x_4836_; lean_object* v___x_4837_; lean_object* v___x_4838_; lean_object* v___x_4839_; lean_object* v___x_4840_; lean_object* v___x_4841_; 
v___x_4836_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl_go___redArg___lam__0___closed__2));
v___x_4837_ = lean_unsigned_to_nat(8u);
v___x_4838_ = lean_unsigned_to_nat(368u);
v___x_4839_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__0));
v___x_4840_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4841_ = l_mkPanicMessageWithDecl(v___x_4840_, v___x_4839_, v___x_4838_, v___x_4837_, v___x_4836_);
return v___x_4841_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go(lean_object* v_xs_4842_, lean_object* v_x_4843_, lean_object* v_x_4844_, lean_object* v_a_4845_, lean_object* v_a_4846_, lean_object* v_a_4847_, lean_object* v_a_4848_){
_start:
{
if (lean_obj_tag(v_x_4843_) == 0)
{
lean_object* v___x_4850_; 
lean_dec_ref(v_xs_4842_);
v___x_4850_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4850_, 0, v_x_4844_);
return v___x_4850_;
}
else
{
lean_object* v_head_4851_; 
v_head_4851_ = lean_ctor_get(v_x_4843_, 0);
if (lean_obj_tag(v_head_4851_) == 0)
{
lean_object* v_tail_4852_; uint8_t v___x_4853_; 
v_tail_4852_ = lean_ctor_get(v_x_4843_, 1);
lean_inc(v_tail_4852_);
lean_dec_ref_known(v_x_4843_, 2);
v___x_4853_ = l_List_all___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__0(v_tail_4852_);
if (v___x_4853_ == 0)
{
uint8_t v___x_4854_; lean_object* v___x_4855_; lean_object* v___x_4856_; lean_object* v___x_4857_; lean_object* v___f_4858_; lean_object* v___x_4859_; 
v___x_4854_ = 1;
v___x_4855_ = lean_unsigned_to_nat(1u);
v___x_4856_ = lean_box(v___x_4853_);
v___x_4857_ = lean_box(v___x_4854_);
v___f_4858_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___boxed), 12, 5);
lean_closure_set(v___f_4858_, 0, v___x_4855_);
lean_closure_set(v___f_4858_, 1, v_xs_4842_);
lean_closure_set(v___f_4858_, 2, v_tail_4852_);
lean_closure_set(v___f_4858_, 3, v___x_4856_);
lean_closure_set(v___f_4858_, 4, v___x_4857_);
v___x_4859_ = l_Lean_Meta_lambdaBoundedTelescope___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go_spec__1___redArg(v_x_4844_, v___x_4855_, v___f_4858_, v___x_4853_, v_a_4845_, v_a_4846_, v_a_4847_, v_a_4848_);
return v___x_4859_;
}
else
{
lean_object* v___x_4860_; 
lean_dec(v_tail_4852_);
lean_dec_ref(v_xs_4842_);
v___x_4860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4860_, 0, v_x_4844_);
return v___x_4860_;
}
}
else
{
lean_object* v_tail_4861_; lean_object* v_val_4862_; lean_object* v___x_4863_; uint8_t v___x_4864_; 
lean_inc_ref(v_head_4851_);
v_tail_4861_ = lean_ctor_get(v_x_4843_, 1);
lean_inc(v_tail_4861_);
lean_dec_ref_known(v_x_4843_, 2);
v_val_4862_ = lean_ctor_get(v_head_4851_, 0);
lean_inc(v_val_4862_);
lean_dec_ref_known(v_head_4851_, 1);
v___x_4863_ = lean_array_get_size(v_xs_4842_);
v___x_4864_ = lean_nat_dec_lt(v_val_4862_, v___x_4863_);
if (v___x_4864_ == 0)
{
lean_object* v___x_4865_; lean_object* v___x_4866_; 
lean_dec(v_val_4862_);
lean_dec(v_tail_4861_);
lean_dec_ref(v_x_4844_);
lean_dec_ref(v_xs_4842_);
v___x_4865_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___closed__0, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___closed__0_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___closed__0);
v___x_4866_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4865_, v_a_4845_, v_a_4846_, v_a_4847_, v_a_4848_);
return v___x_4866_;
}
else
{
lean_object* v___x_4867_; lean_object* v___x_4868_; lean_object* v___x_4869_; lean_object* v___x_4870_; lean_object* v___x_4871_; lean_object* v___x_4872_; 
v___x_4867_ = l_Lean_instInhabitedExpr;
v___x_4868_ = lean_array_get_borrowed(v___x_4867_, v_xs_4842_, v_val_4862_);
lean_dec(v_val_4862_);
v___x_4869_ = lean_unsigned_to_nat(1u);
v___x_4870_ = lean_mk_empty_array_with_capacity(v___x_4869_);
lean_inc(v___x_4868_);
v___x_4871_ = lean_array_push(v___x_4870_, v___x_4868_);
v___x_4872_ = l_Lean_Meta_instantiateLambda(v_x_4844_, v___x_4871_, v_a_4845_, v_a_4846_, v_a_4847_, v_a_4848_);
lean_dec_ref(v___x_4871_);
if (lean_obj_tag(v___x_4872_) == 0)
{
lean_object* v_a_4873_; 
v_a_4873_ = lean_ctor_get(v___x_4872_, 0);
lean_inc(v_a_4873_);
lean_dec_ref_known(v___x_4872_, 1);
v_x_4843_ = v_tail_4861_;
v_x_4844_ = v_a_4873_;
goto _start;
}
else
{
lean_dec(v_tail_4861_);
lean_dec_ref(v_xs_4842_);
return v___x_4872_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0(lean_object* v___x_4875_, lean_object* v_xs_4876_, lean_object* v_tail_4877_, uint8_t v___x_4878_, uint8_t v___x_4879_, lean_object* v_ys_4880_, lean_object* v_value_4881_, lean_object* v___y_4882_, lean_object* v___y_4883_, lean_object* v___y_4884_, lean_object* v___y_4885_){
_start:
{
lean_object* v___x_4887_; uint8_t v___x_4888_; 
v___x_4887_ = lean_array_get_size(v_ys_4880_);
v___x_4888_ = lean_nat_dec_eq(v___x_4887_, v___x_4875_);
if (v___x_4888_ == 0)
{
lean_object* v___x_4889_; lean_object* v___x_4890_; 
lean_dec_ref(v_value_4881_);
lean_dec(v_tail_4877_);
lean_dec_ref(v_xs_4876_);
v___x_4889_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__2, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___lam__0___closed__2);
v___x_4890_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4889_, v___y_4882_, v___y_4883_, v___y_4884_, v___y_4885_);
return v___x_4890_;
}
else
{
lean_object* v___x_4891_; 
v___x_4891_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go(v_xs_4876_, v_tail_4877_, v_value_4881_, v___y_4882_, v___y_4883_, v___y_4884_, v___y_4885_);
if (lean_obj_tag(v___x_4891_) == 0)
{
lean_object* v_a_4892_; uint8_t v___x_4893_; lean_object* v___x_4894_; 
v_a_4892_ = lean_ctor_get(v___x_4891_, 0);
lean_inc(v_a_4892_);
lean_dec_ref_known(v___x_4891_, 1);
v___x_4893_ = 1;
v___x_4894_ = l_Lean_Meta_mkLambdaFVars(v_ys_4880_, v_a_4892_, v___x_4878_, v___x_4879_, v___x_4878_, v___x_4879_, v___x_4893_, v___y_4882_, v___y_4883_, v___y_4884_, v___y_4885_);
return v___x_4894_;
}
else
{
return v___x_4891_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go___boxed(lean_object* v_xs_4895_, lean_object* v_x_4896_, lean_object* v_x_4897_, lean_object* v_a_4898_, lean_object* v_a_4899_, lean_object* v_a_4900_, lean_object* v_a_4901_, lean_object* v_a_4902_){
_start:
{
lean_object* v_res_4903_; 
v_res_4903_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go(v_xs_4895_, v_x_4896_, v_x_4897_, v_a_4898_, v_a_4899_, v_a_4900_, v_a_4901_);
lean_dec(v_a_4901_);
lean_dec_ref(v_a_4900_);
lean_dec(v_a_4899_);
lean_dec_ref(v_a_4898_);
return v_res_4903_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__1(void){
_start:
{
lean_object* v___x_4905_; lean_object* v___x_4906_; lean_object* v___x_4907_; lean_object* v___x_4908_; lean_object* v___x_4909_; lean_object* v___x_4910_; 
v___x_4905_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_instantiateForall___closed__1));
v___x_4906_ = lean_unsigned_to_nat(2u);
v___x_4907_ = lean_unsigned_to_nat(362u);
v___x_4908_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__0));
v___x_4909_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4910_ = l_mkPanicMessageWithDecl(v___x_4909_, v___x_4908_, v___x_4907_, v___x_4906_, v___x_4905_);
return v___x_4910_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_instantiateLambda(lean_object* v_perm_4911_, lean_object* v_value_u2080_4912_, lean_object* v_xs_4913_, lean_object* v_a_4914_, lean_object* v_a_4915_, lean_object* v_a_4916_, lean_object* v_a_4917_){
_start:
{
lean_object* v___x_4919_; lean_object* v___x_4920_; uint8_t v___x_4921_; 
v___x_4919_ = lean_array_get_size(v_xs_4913_);
v___x_4920_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_4911_);
v___x_4921_ = lean_nat_dec_eq(v___x_4919_, v___x_4920_);
lean_dec(v___x_4920_);
if (v___x_4921_ == 0)
{
lean_object* v___x_4922_; lean_object* v___x_4923_; 
lean_dec_ref(v_xs_4913_);
lean_dec_ref(v_value_u2080_4912_);
lean_dec_ref(v_perm_4911_);
v___x_4922_ = lean_obj_once(&l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__1, &l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__1_once, _init_l_Lean_Elab_FixedParamPerm_instantiateLambda___closed__1);
v___x_4923_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateForall_go_spec__0(v___x_4922_, v_a_4914_, v_a_4915_, v_a_4916_, v_a_4917_);
return v___x_4923_;
}
else
{
lean_object* v_mask_4924_; lean_object* v___x_4925_; 
v_mask_4924_ = lean_array_to_list(v_perm_4911_);
v___x_4925_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_instantiateLambda_go(v_xs_4913_, v_mask_4924_, v_value_u2080_4912_, v_a_4914_, v_a_4915_, v_a_4916_, v_a_4917_);
return v___x_4925_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_instantiateLambda___boxed(lean_object* v_perm_4926_, lean_object* v_value_u2080_4927_, lean_object* v_xs_4928_, lean_object* v_a_4929_, lean_object* v_a_4930_, lean_object* v_a_4931_, lean_object* v_a_4932_, lean_object* v_a_4933_){
_start:
{
lean_object* v_res_4934_; 
v_res_4934_ = l_Lean_Elab_FixedParamPerm_instantiateLambda(v_perm_4926_, v_value_u2080_4927_, v_xs_4928_, v_a_4929_, v_a_4930_, v_a_4931_, v_a_4932_);
lean_dec(v_a_4932_);
lean_dec_ref(v_a_4931_);
lean_dec(v_a_4930_);
lean_dec_ref(v_a_4929_);
return v_res_4934_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg(lean_object* v_msg_4942_){
_start:
{
lean_object* v___f_4943_; lean_object* v___f_4944_; lean_object* v___f_4945_; lean_object* v___f_4946_; lean_object* v___f_4947_; lean_object* v___f_4948_; lean_object* v___f_4949_; lean_object* v___x_4950_; lean_object* v___x_4951_; lean_object* v___x_4952_; lean_object* v___x_4953_; lean_object* v___x_4954_; lean_object* v___x_4955_; 
v___f_4943_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__0));
v___f_4944_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__1));
v___f_4945_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__2));
v___f_4946_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__3));
v___f_4947_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__4));
v___f_4948_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__5));
v___f_4949_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__6));
v___x_4950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4950_, 0, v___f_4943_);
lean_ctor_set(v___x_4950_, 1, v___f_4944_);
v___x_4951_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4951_, 0, v___x_4950_);
lean_ctor_set(v___x_4951_, 1, v___f_4945_);
lean_ctor_set(v___x_4951_, 2, v___f_4946_);
lean_ctor_set(v___x_4951_, 3, v___f_4947_);
lean_ctor_set(v___x_4951_, 4, v___f_4948_);
v___x_4952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4952_, 0, v___x_4951_);
lean_ctor_set(v___x_4952_, 1, v___f_4949_);
v___x_4953_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_4954_ = l_instInhabitedOfMonad___redArg(v___x_4952_, v___x_4953_);
v___x_4955_ = lean_panic_fn_borrowed(v___x_4954_, v_msg_4942_);
lean_dec(v___x_4954_);
return v___x_4955_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0(lean_object* v_00_u03b1_4956_, lean_object* v_msg_4957_){
_start:
{
lean_object* v___x_4958_; 
v___x_4958_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg(v_msg_4957_);
return v___x_4958_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__2(void){
_start:
{
lean_object* v___x_4961_; lean_object* v___x_4962_; lean_object* v___x_4963_; lean_object* v___x_4964_; lean_object* v___x_4965_; lean_object* v___x_4966_; 
v___x_4961_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__1));
v___x_4962_ = lean_unsigned_to_nat(8u);
v___x_4963_ = lean_unsigned_to_nat(394u);
v___x_4964_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__0));
v___x_4965_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4966_ = l_mkPanicMessageWithDecl(v___x_4965_, v___x_4964_, v___x_4963_, v___x_4962_, v___x_4961_);
return v___x_4966_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg(lean_object* v_x_4967_, lean_object* v_x_4968_){
_start:
{
if (lean_obj_tag(v_x_4967_) == 0)
{
return v_x_4968_;
}
else
{
lean_object* v_head_4969_; lean_object* v_fst_4970_; 
v_head_4969_ = lean_ctor_get(v_x_4967_, 0);
v_fst_4970_ = lean_ctor_get(v_head_4969_, 0);
if (lean_obj_tag(v_fst_4970_) == 0)
{
lean_object* v_tail_4971_; 
v_tail_4971_ = lean_ctor_get(v_x_4967_, 1);
lean_inc(v_tail_4971_);
lean_dec_ref_known(v_x_4967_, 2);
v_x_4967_ = v_tail_4971_;
goto _start;
}
else
{
lean_object* v_tail_4973_; lean_object* v_snd_4974_; lean_object* v_val_4975_; lean_object* v___x_4976_; uint8_t v___x_4977_; 
lean_inc_ref(v_fst_4970_);
lean_inc(v_head_4969_);
v_tail_4973_ = lean_ctor_get(v_x_4967_, 1);
lean_inc(v_tail_4973_);
lean_dec_ref_known(v_x_4967_, 2);
v_snd_4974_ = lean_ctor_get(v_head_4969_, 1);
lean_inc(v_snd_4974_);
lean_dec(v_head_4969_);
v_val_4975_ = lean_ctor_get(v_fst_4970_, 0);
lean_inc(v_val_4975_);
lean_dec_ref_known(v_fst_4970_, 1);
v___x_4976_ = lean_array_get_size(v_x_4968_);
v___x_4977_ = lean_nat_dec_lt(v_val_4975_, v___x_4976_);
if (v___x_4977_ == 0)
{
lean_object* v___x_4978_; lean_object* v___x_4979_; 
lean_dec(v_val_4975_);
lean_dec(v_snd_4974_);
lean_dec(v_tail_4973_);
lean_dec_ref(v_x_4968_);
v___x_4978_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__2, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg___closed__2);
v___x_4979_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg(v___x_4978_);
return v___x_4979_;
}
else
{
lean_object* v___x_4980_; 
v___x_4980_ = lean_array_set(v_x_4968_, v_val_4975_, v_snd_4974_);
lean_dec(v_val_4975_);
v_x_4967_ = v_tail_4973_;
v_x_4968_ = v___x_4980_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go(lean_object* v_00_u03b1_4982_, lean_object* v_x_4983_, lean_object* v_x_4984_){
_start:
{
lean_object* v___x_4985_; 
v___x_4985_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg(v_x_4983_, v_x_4984_);
return v___x_4985_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__2(void){
_start:
{
lean_object* v___x_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; lean_object* v___x_4991_; lean_object* v___x_4992_; lean_object* v___x_4993_; 
v___x_4988_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__1));
v___x_4989_ = lean_unsigned_to_nat(2u);
v___x_4990_ = lean_unsigned_to_nat(384u);
v___x_4991_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__0));
v___x_4992_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_4993_ = l_mkPanicMessageWithDecl(v___x_4992_, v___x_4991_, v___x_4990_, v___x_4989_, v___x_4988_);
return v___x_4993_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___redArg(lean_object* v_perm_4996_, lean_object* v_xs_4997_){
_start:
{
lean_object* v___x_4998_; lean_object* v___x_4999_; uint8_t v___x_5000_; 
v___x_4998_ = lean_array_get_size(v_xs_4997_);
v___x_4999_ = lean_array_get_size(v_perm_4996_);
v___x_5000_ = lean_nat_dec_eq(v___x_4998_, v___x_4999_);
if (v___x_5000_ == 0)
{
lean_object* v___x_5001_; lean_object* v___x_5002_; 
v___x_5001_ = lean_obj_once(&l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__2, &l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__2_once, _init_l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__2);
v___x_5002_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg(v___x_5001_);
return v___x_5002_;
}
else
{
lean_object* v___x_5003_; uint8_t v___x_5004_; 
v___x_5003_ = lean_unsigned_to_nat(0u);
v___x_5004_ = lean_nat_dec_eq(v___x_4998_, v___x_5003_);
if (v___x_5004_ == 0)
{
lean_object* v_dummy_5005_; lean_object* v___x_5006_; lean_object* v_ys_5007_; lean_object* v___x_5008_; lean_object* v___x_5009_; lean_object* v___x_5010_; 
v_dummy_5005_ = lean_array_fget_borrowed(v_xs_4997_, v___x_5003_);
v___x_5006_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_4996_);
lean_inc(v_dummy_5005_);
v_ys_5007_ = lean_mk_array(v___x_5006_, v_dummy_5005_);
v___x_5008_ = l_Array_zip___redArg(v_perm_4996_, v_xs_4997_);
v___x_5009_ = lean_array_to_list(v___x_5008_);
v___x_5010_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go___redArg(v___x_5009_, v_ys_5007_);
return v___x_5010_;
}
else
{
lean_object* v___x_5011_; 
v___x_5011_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__3));
return v___x_5011_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___redArg___boxed(lean_object* v_perm_5012_, lean_object* v_xs_5013_){
_start:
{
lean_object* v_res_5014_; 
v_res_5014_ = l_Lean_Elab_FixedParamPerm_pickFixed___redArg(v_perm_5012_, v_xs_5013_);
lean_dec_ref(v_xs_5013_);
lean_dec_ref(v_perm_5012_);
return v_res_5014_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickFixed(lean_object* v_00_u03b1_5015_, lean_object* v_perm_5016_, lean_object* v_xs_5017_){
_start:
{
lean_object* v___x_5018_; 
v___x_5018_ = l_Lean_Elab_FixedParamPerm_pickFixed___redArg(v_perm_5016_, v_xs_5017_);
return v___x_5018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickFixed___boxed(lean_object* v_00_u03b1_5019_, lean_object* v_perm_5020_, lean_object* v_xs_5021_){
_start:
{
lean_object* v_res_5022_; 
v_res_5022_ = l_Lean_Elab_FixedParamPerm_pickFixed(v_00_u03b1_5019_, v_perm_5020_, v_xs_5021_);
lean_dec_ref(v_xs_5021_);
lean_dec_ref(v_perm_5020_);
return v_res_5022_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg(lean_object* v_xs_5023_, lean_object* v_upperBound_5024_, lean_object* v_perm_5025_, lean_object* v_a_5026_, lean_object* v_b_5027_){
_start:
{
lean_object* v_a_5029_; uint8_t v___x_5036_; 
v___x_5036_ = lean_nat_dec_lt(v_a_5026_, v_upperBound_5024_);
if (v___x_5036_ == 0)
{
lean_dec(v_a_5026_);
return v_b_5027_;
}
else
{
lean_object* v___x_5037_; uint8_t v___x_5038_; 
v___x_5037_ = lean_array_get_size(v_perm_5025_);
v___x_5038_ = lean_nat_dec_lt(v_a_5026_, v___x_5037_);
if (v___x_5038_ == 0)
{
goto v___jp_5033_;
}
else
{
lean_object* v___x_5039_; 
v___x_5039_ = lean_array_fget_borrowed(v_perm_5025_, v_a_5026_);
if (lean_obj_tag(v___x_5039_) == 0)
{
goto v___jp_5033_;
}
else
{
v_a_5029_ = v_b_5027_;
goto v___jp_5028_;
}
}
}
v___jp_5028_:
{
lean_object* v___x_5030_; lean_object* v___x_5031_; 
v___x_5030_ = lean_unsigned_to_nat(1u);
v___x_5031_ = lean_nat_add(v_a_5026_, v___x_5030_);
lean_dec(v_a_5026_);
v_a_5026_ = v___x_5031_;
v_b_5027_ = v_a_5029_;
goto _start;
}
v___jp_5033_:
{
lean_object* v___x_5034_; lean_object* v___x_5035_; 
v___x_5034_ = lean_array_fget_borrowed(v_xs_5023_, v_a_5026_);
lean_inc(v___x_5034_);
v___x_5035_ = lean_array_push(v_b_5027_, v___x_5034_);
v_a_5029_ = v___x_5035_;
goto v___jp_5028_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg___boxed(lean_object* v_xs_5040_, lean_object* v_upperBound_5041_, lean_object* v_perm_5042_, lean_object* v_a_5043_, lean_object* v_b_5044_){
_start:
{
lean_object* v_res_5045_; 
v_res_5045_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg(v_xs_5040_, v_upperBound_5041_, v_perm_5042_, v_a_5043_, v_b_5044_);
lean_dec_ref(v_perm_5042_);
lean_dec(v_upperBound_5041_);
lean_dec_ref(v_xs_5040_);
return v_res_5045_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickVarying___redArg(lean_object* v_perm_5046_, lean_object* v_xs_5047_){
_start:
{
lean_object* v___x_5048_; lean_object* v___x_5049_; lean_object* v_ys_5050_; lean_object* v___x_5051_; 
v___x_5048_ = lean_array_get_size(v_xs_5047_);
v___x_5049_ = lean_unsigned_to_nat(0u);
v_ys_5050_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__3));
v___x_5051_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg(v_xs_5047_, v___x_5048_, v_perm_5046_, v___x_5049_, v_ys_5050_);
return v___x_5051_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickVarying___redArg___boxed(lean_object* v_perm_5052_, lean_object* v_xs_5053_){
_start:
{
lean_object* v_res_5054_; 
v_res_5054_ = l_Lean_Elab_FixedParamPerm_pickVarying___redArg(v_perm_5052_, v_xs_5053_);
lean_dec_ref(v_xs_5053_);
lean_dec_ref(v_perm_5052_);
return v_res_5054_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickVarying(lean_object* v_00_u03b1_5055_, lean_object* v_perm_5056_, lean_object* v_xs_5057_){
_start:
{
lean_object* v___x_5058_; 
v___x_5058_ = l_Lean_Elab_FixedParamPerm_pickVarying___redArg(v_perm_5056_, v_xs_5057_);
return v___x_5058_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_pickVarying___boxed(lean_object* v_00_u03b1_5059_, lean_object* v_perm_5060_, lean_object* v_xs_5061_){
_start:
{
lean_object* v_res_5062_; 
v_res_5062_ = l_Lean_Elab_FixedParamPerm_pickVarying(v_00_u03b1_5059_, v_perm_5060_, v_xs_5061_);
lean_dec_ref(v_xs_5061_);
lean_dec_ref(v_perm_5060_);
return v_res_5062_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0(lean_object* v_00_u03b1_5063_, lean_object* v_xs_5064_, lean_object* v_upperBound_5065_, lean_object* v_perm_5066_, lean_object* v_inst_5067_, lean_object* v_R_5068_, lean_object* v_a_5069_, lean_object* v_b_5070_, lean_object* v_c_5071_){
_start:
{
lean_object* v___x_5072_; 
v___x_5072_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___redArg(v_xs_5064_, v_upperBound_5065_, v_perm_5066_, v_a_5069_, v_b_5070_);
return v___x_5072_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0___boxed(lean_object* v_00_u03b1_5073_, lean_object* v_xs_5074_, lean_object* v_upperBound_5075_, lean_object* v_perm_5076_, lean_object* v_inst_5077_, lean_object* v_R_5078_, lean_object* v_a_5079_, lean_object* v_b_5080_, lean_object* v_c_5081_){
_start:
{
lean_object* v_res_5082_; 
v_res_5082_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerm_pickVarying_spec__0(v_00_u03b1_5073_, v_xs_5074_, v_upperBound_5075_, v_perm_5076_, v_inst_5077_, v_R_5078_, v_a_5079_, v_b_5080_, v_c_5081_);
lean_dec_ref(v_perm_5076_);
lean_dec(v_upperBound_5075_);
lean_dec_ref(v_xs_5074_);
return v_res_5082_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0___redArg(lean_object* v_msg_5083_){
_start:
{
lean_object* v___x_5084_; lean_object* v___x_5085_; 
v___x_5084_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_5085_ = lean_panic_fn_borrowed(v___x_5084_, v_msg_5083_);
return v___x_5085_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0(lean_object* v_00_u03b1_5086_, lean_object* v_msg_5087_){
_start:
{
lean_object* v___x_5088_; 
v___x_5088_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0___redArg(v_msg_5087_);
return v___x_5088_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__1(lean_object* v_j_5089_, lean_object* v___x_5090_, lean_object* v_i_5091_, lean_object* v___x_5092_, lean_object* v_as_5093_, size_t v_i_5094_, size_t v_stop_5095_){
_start:
{
uint8_t v___x_5096_; 
v___x_5096_ = lean_usize_dec_eq(v_i_5094_, v_stop_5095_);
if (v___x_5096_ == 0)
{
uint8_t v___x_5097_; uint8_t v___y_5099_; lean_object* v___x_5103_; 
v___x_5097_ = 1;
v___x_5103_ = lean_array_uget_borrowed(v_as_5093_, v_i_5094_);
if (lean_obj_tag(v___x_5103_) == 0)
{
uint8_t v___x_5104_; 
v___x_5104_ = lean_nat_dec_lt(v_j_5089_, v___x_5090_);
v___y_5099_ = v___x_5104_;
goto v___jp_5098_;
}
else
{
uint8_t v___x_5105_; 
v___x_5105_ = lean_nat_dec_lt(v_i_5091_, v___x_5092_);
v___y_5099_ = v___x_5105_;
goto v___jp_5098_;
}
v___jp_5098_:
{
if (v___y_5099_ == 0)
{
size_t v___x_5100_; size_t v___x_5101_; 
v___x_5100_ = ((size_t)1ULL);
v___x_5101_ = lean_usize_add(v_i_5094_, v___x_5100_);
v_i_5094_ = v___x_5101_;
goto _start;
}
else
{
return v___x_5097_;
}
}
}
else
{
uint8_t v___x_5106_; 
v___x_5106_ = 0;
return v___x_5106_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__1___boxed(lean_object* v_j_5107_, lean_object* v___x_5108_, lean_object* v_i_5109_, lean_object* v___x_5110_, lean_object* v_as_5111_, lean_object* v_i_5112_, lean_object* v_stop_5113_){
_start:
{
size_t v_i_boxed_5114_; size_t v_stop_boxed_5115_; uint8_t v_res_5116_; lean_object* v_r_5117_; 
v_i_boxed_5114_ = lean_unbox_usize(v_i_5112_);
lean_dec(v_i_5112_);
v_stop_boxed_5115_ = lean_unbox_usize(v_stop_5113_);
lean_dec(v_stop_5113_);
v_res_5116_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__1(v_j_5107_, v___x_5108_, v_i_5109_, v___x_5110_, v_as_5111_, v_i_boxed_5114_, v_stop_boxed_5115_);
lean_dec_ref(v_as_5111_);
lean_dec(v___x_5110_);
lean_dec(v_i_5109_);
lean_dec(v___x_5108_);
lean_dec(v_j_5107_);
v_r_5117_ = lean_box(v_res_5116_);
return v_r_5117_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__2(void){
_start:
{
lean_object* v___x_5120_; lean_object* v___x_5121_; lean_object* v___x_5122_; lean_object* v___x_5123_; lean_object* v___x_5124_; lean_object* v___x_5125_; 
v___x_5120_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__1));
v___x_5121_ = lean_unsigned_to_nat(10u);
v___x_5122_ = lean_unsigned_to_nat(425u);
v___x_5123_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__0));
v___x_5124_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5125_ = l_mkPanicMessageWithDecl(v___x_5124_, v___x_5123_, v___x_5122_, v___x_5121_, v___x_5120_);
return v___x_5125_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__4(void){
_start:
{
lean_object* v___x_5127_; lean_object* v___x_5128_; lean_object* v___x_5129_; lean_object* v___x_5130_; lean_object* v___x_5131_; lean_object* v___x_5132_; 
v___x_5127_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__3));
v___x_5128_ = lean_unsigned_to_nat(12u);
v___x_5129_ = lean_unsigned_to_nat(433u);
v___x_5130_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__0));
v___x_5131_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5132_ = l_mkPanicMessageWithDecl(v___x_5131_, v___x_5130_, v___x_5129_, v___x_5128_, v___x_5127_);
return v___x_5132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg(lean_object* v_perm_5133_, lean_object* v_fixedArgs_5134_, lean_object* v_varyingArgs_5135_, lean_object* v_i_5136_, lean_object* v_j_5137_, lean_object* v_xs_5138_){
_start:
{
lean_object* v_lower_5140_; lean_object* v_upper_5141_; lean_object* v___x_5145_; uint8_t v___x_5146_; 
v___x_5145_ = lean_array_get_size(v_perm_5133_);
v___x_5146_ = lean_nat_dec_lt(v_i_5136_, v___x_5145_);
if (v___x_5146_ == 0)
{
lean_object* v___x_5147_; lean_object* v___x_5148_; uint8_t v___x_5149_; 
lean_dec(v_i_5136_);
lean_dec_ref(v_perm_5133_);
v___x_5147_ = lean_unsigned_to_nat(0u);
v___x_5148_ = lean_array_get_size(v_varyingArgs_5135_);
v___x_5149_ = lean_nat_dec_le(v_j_5137_, v___x_5147_);
if (v___x_5149_ == 0)
{
v_lower_5140_ = v_j_5137_;
v_upper_5141_ = v___x_5148_;
goto v___jp_5139_;
}
else
{
lean_dec(v_j_5137_);
v_lower_5140_ = v___x_5147_;
v_upper_5141_ = v___x_5148_;
goto v___jp_5139_;
}
}
else
{
lean_object* v___x_5150_; 
v___x_5150_ = lean_array_fget_borrowed(v_perm_5133_, v_i_5136_);
if (lean_obj_tag(v___x_5150_) == 1)
{
lean_object* v_val_5151_; lean_object* v___x_5152_; uint8_t v___x_5153_; 
v_val_5151_ = lean_ctor_get(v___x_5150_, 0);
v___x_5152_ = lean_array_get_size(v_fixedArgs_5134_);
v___x_5153_ = lean_nat_dec_lt(v_val_5151_, v___x_5152_);
if (v___x_5153_ == 0)
{
lean_object* v___x_5154_; lean_object* v___x_5155_; 
lean_dec_ref(v_xs_5138_);
lean_dec(v_j_5137_);
lean_dec(v_i_5136_);
lean_dec_ref(v_varyingArgs_5135_);
lean_dec_ref(v_perm_5133_);
v___x_5154_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__2, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__2);
v___x_5155_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0___redArg(v___x_5154_);
return v___x_5155_;
}
else
{
lean_object* v___x_5156_; lean_object* v___x_5157_; lean_object* v___x_5158_; lean_object* v___x_5159_; 
v___x_5156_ = lean_unsigned_to_nat(1u);
v___x_5157_ = lean_nat_add(v_i_5136_, v___x_5156_);
lean_dec(v_i_5136_);
v___x_5158_ = lean_array_fget_borrowed(v_fixedArgs_5134_, v_val_5151_);
lean_inc(v___x_5158_);
v___x_5159_ = lean_array_push(v_xs_5138_, v___x_5158_);
v_i_5136_ = v___x_5157_;
v_xs_5138_ = v___x_5159_;
goto _start;
}
}
else
{
lean_object* v___x_5161_; lean_object* v___y_5163_; lean_object* v___y_5164_; lean_object* v___y_5165_; lean_object* v_lower_5173_; lean_object* v_upper_5174_; uint8_t v___x_5182_; 
v___x_5161_ = lean_array_get_size(v_varyingArgs_5135_);
v___x_5182_ = lean_nat_dec_lt(v_j_5137_, v___x_5161_);
if (v___x_5182_ == 0)
{
lean_object* v___x_5183_; uint8_t v___x_5184_; 
lean_dec_ref(v_varyingArgs_5135_);
v___x_5183_ = lean_unsigned_to_nat(0u);
v___x_5184_ = lean_nat_dec_le(v_i_5136_, v___x_5183_);
if (v___x_5184_ == 0)
{
lean_inc(v_i_5136_);
v_lower_5173_ = v_i_5136_;
v_upper_5174_ = v___x_5145_;
goto v___jp_5172_;
}
else
{
v_lower_5173_ = v___x_5183_;
v_upper_5174_ = v___x_5145_;
goto v___jp_5172_;
}
}
else
{
lean_object* v___x_5185_; lean_object* v___x_5186_; lean_object* v___x_5187_; lean_object* v___x_5188_; lean_object* v___x_5189_; 
v___x_5185_ = lean_unsigned_to_nat(1u);
v___x_5186_ = lean_nat_add(v_i_5136_, v___x_5185_);
lean_dec(v_i_5136_);
v___x_5187_ = lean_nat_add(v_j_5137_, v___x_5185_);
v___x_5188_ = lean_array_fget_borrowed(v_varyingArgs_5135_, v_j_5137_);
lean_dec(v_j_5137_);
lean_inc(v___x_5188_);
v___x_5189_ = lean_array_push(v_xs_5138_, v___x_5188_);
v_i_5136_ = v___x_5186_;
v_j_5137_ = v___x_5187_;
v_xs_5138_ = v___x_5189_;
goto _start;
}
v___jp_5162_:
{
uint8_t v___x_5166_; 
v___x_5166_ = lean_nat_dec_lt(v___y_5163_, v___y_5165_);
if (v___x_5166_ == 0)
{
lean_dec(v___y_5165_);
lean_dec_ref(v___y_5164_);
lean_dec(v___y_5163_);
lean_dec(v_j_5137_);
lean_dec(v_i_5136_);
return v_xs_5138_;
}
else
{
size_t v___x_5167_; size_t v___x_5168_; uint8_t v___x_5169_; 
v___x_5167_ = lean_usize_of_nat(v___y_5163_);
lean_dec(v___y_5163_);
v___x_5168_ = lean_usize_of_nat(v___y_5165_);
lean_dec(v___y_5165_);
v___x_5169_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__1(v_j_5137_, v___x_5161_, v_i_5136_, v___x_5145_, v___y_5164_, v___x_5167_, v___x_5168_);
lean_dec_ref(v___y_5164_);
lean_dec(v_i_5136_);
lean_dec(v_j_5137_);
if (v___x_5169_ == 0)
{
return v_xs_5138_;
}
else
{
lean_object* v___x_5170_; lean_object* v___x_5171_; 
lean_dec_ref(v_xs_5138_);
v___x_5170_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__4, &l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___closed__4);
v___x_5171_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0___redArg(v___x_5170_);
return v___x_5171_;
}
}
}
v___jp_5172_:
{
lean_object* v___x_5175_; lean_object* v_array_5176_; lean_object* v_start_5177_; lean_object* v_stop_5178_; uint8_t v___x_5179_; 
v___x_5175_ = l_Array_toSubarray___redArg(v_perm_5133_, v_lower_5173_, v_upper_5174_);
v_array_5176_ = lean_ctor_get(v___x_5175_, 0);
lean_inc_ref(v_array_5176_);
v_start_5177_ = lean_ctor_get(v___x_5175_, 1);
lean_inc(v_start_5177_);
v_stop_5178_ = lean_ctor_get(v___x_5175_, 2);
lean_inc(v_stop_5178_);
lean_dec_ref(v___x_5175_);
v___x_5179_ = lean_nat_dec_lt(v_start_5177_, v_stop_5178_);
if (v___x_5179_ == 0)
{
lean_dec(v_stop_5178_);
lean_dec(v_start_5177_);
lean_dec_ref(v_array_5176_);
lean_dec(v_j_5137_);
lean_dec(v_i_5136_);
return v_xs_5138_;
}
else
{
lean_object* v___x_5180_; uint8_t v___x_5181_; 
v___x_5180_ = lean_array_get_size(v_array_5176_);
v___x_5181_ = lean_nat_dec_le(v_stop_5178_, v___x_5180_);
if (v___x_5181_ == 0)
{
lean_dec(v_stop_5178_);
v___y_5163_ = v_start_5177_;
v___y_5164_ = v_array_5176_;
v___y_5165_ = v___x_5180_;
goto v___jp_5162_;
}
else
{
v___y_5163_ = v_start_5177_;
v___y_5164_ = v_array_5176_;
v___y_5165_ = v_stop_5178_;
goto v___jp_5162_;
}
}
}
}
}
v___jp_5139_:
{
lean_object* v___x_5142_; lean_object* v___x_5143_; lean_object* v___x_5144_; 
v___x_5142_ = l_Array_toSubarray___redArg(v_varyingArgs_5135_, v_lower_5140_, v_upper_5141_);
v___x_5143_ = l_Subarray_copy___redArg(v___x_5142_);
v___x_5144_ = l_Array_append___redArg(v_xs_5138_, v___x_5143_);
lean_dec_ref(v___x_5143_);
return v___x_5144_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg___boxed(lean_object* v_perm_5191_, lean_object* v_fixedArgs_5192_, lean_object* v_varyingArgs_5193_, lean_object* v_i_5194_, lean_object* v_j_5195_, lean_object* v_xs_5196_){
_start:
{
lean_object* v_res_5197_; 
v_res_5197_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg(v_perm_5191_, v_fixedArgs_5192_, v_varyingArgs_5193_, v_i_5194_, v_j_5195_, v_xs_5196_);
lean_dec_ref(v_fixedArgs_5192_);
return v_res_5197_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go(lean_object* v_00_u03b1_5198_, lean_object* v_perm_5199_, lean_object* v_fixedArgs_5200_, lean_object* v_varyingArgs_5201_, lean_object* v_i_5202_, lean_object* v_j_5203_, lean_object* v_xs_5204_){
_start:
{
lean_object* v___x_5205_; 
v___x_5205_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg(v_perm_5199_, v_fixedArgs_5200_, v_varyingArgs_5201_, v_i_5202_, v_j_5203_, v_xs_5204_);
return v___x_5205_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___boxed(lean_object* v_00_u03b1_5206_, lean_object* v_perm_5207_, lean_object* v_fixedArgs_5208_, lean_object* v_varyingArgs_5209_, lean_object* v_i_5210_, lean_object* v_j_5211_, lean_object* v_xs_5212_){
_start:
{
lean_object* v_res_5213_; 
v_res_5213_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go(v_00_u03b1_5206_, v_perm_5207_, v_fixedArgs_5208_, v_varyingArgs_5209_, v_i_5210_, v_j_5211_, v_xs_5212_);
lean_dec_ref(v_fixedArgs_5208_);
return v_res_5213_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__2(void){
_start:
{
lean_object* v___x_5216_; lean_object* v___x_5217_; lean_object* v___x_5218_; lean_object* v___x_5219_; lean_object* v___x_5220_; lean_object* v___x_5221_; 
v___x_5216_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__1));
v___x_5217_ = lean_unsigned_to_nat(2u);
v___x_5218_ = lean_unsigned_to_nat(416u);
v___x_5219_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__0));
v___x_5220_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5221_ = l_mkPanicMessageWithDecl(v___x_5220_, v___x_5219_, v___x_5218_, v___x_5217_, v___x_5216_);
return v___x_5221_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___redArg(lean_object* v_perm_5222_, lean_object* v_fixedArgs_5223_, lean_object* v_varyingArgs_5224_){
_start:
{
lean_object* v___x_5225_; lean_object* v___x_5226_; uint8_t v___x_5227_; 
v___x_5225_ = lean_array_get_size(v_fixedArgs_5223_);
v___x_5226_ = l_Lean_Elab_FixedParamPerm_numFixed(v_perm_5222_);
v___x_5227_ = lean_nat_dec_eq(v___x_5225_, v___x_5226_);
lean_dec(v___x_5226_);
if (v___x_5227_ == 0)
{
lean_object* v___x_5228_; lean_object* v___x_5229_; 
lean_dec_ref(v_varyingArgs_5224_);
lean_dec_ref(v_perm_5222_);
v___x_5228_ = lean_obj_once(&l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__2, &l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__2_once, _init_l_Lean_Elab_FixedParamPerm_buildArgs___redArg___closed__2);
v___x_5229_ = l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go_spec__0___redArg(v___x_5228_);
return v___x_5229_;
}
else
{
lean_object* v___x_5230_; lean_object* v___x_5231_; lean_object* v___x_5232_; 
v___x_5230_ = lean_unsigned_to_nat(0u);
v___x_5231_ = ((lean_object*)(l_Lean_Elab_FixedParamPerm_pickFixed___redArg___closed__3));
v___x_5232_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_buildArgs_go___redArg(v_perm_5222_, v_fixedArgs_5223_, v_varyingArgs_5224_, v___x_5230_, v___x_5230_, v___x_5231_);
return v___x_5232_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___redArg___boxed(lean_object* v_perm_5233_, lean_object* v_fixedArgs_5234_, lean_object* v_varyingArgs_5235_){
_start:
{
lean_object* v_res_5236_; 
v_res_5236_ = l_Lean_Elab_FixedParamPerm_buildArgs___redArg(v_perm_5233_, v_fixedArgs_5234_, v_varyingArgs_5235_);
lean_dec_ref(v_fixedArgs_5234_);
return v_res_5236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_buildArgs(lean_object* v_00_u03b1_5237_, lean_object* v_perm_5238_, lean_object* v_fixedArgs_5239_, lean_object* v_varyingArgs_5240_){
_start:
{
lean_object* v___x_5241_; 
v___x_5241_ = l_Lean_Elab_FixedParamPerm_buildArgs___redArg(v_perm_5238_, v_fixedArgs_5239_, v_varyingArgs_5240_);
return v___x_5241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___boxed(lean_object* v_00_u03b1_5242_, lean_object* v_perm_5243_, lean_object* v_fixedArgs_5244_, lean_object* v_varyingArgs_5245_){
_start:
{
lean_object* v_res_5246_; 
v_res_5246_ = l_Lean_Elab_FixedParamPerm_buildArgs(v_00_u03b1_5242_, v_perm_5243_, v_fixedArgs_5244_, v_varyingArgs_5245_);
lean_dec_ref(v_fixedArgs_5244_);
return v_res_5246_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__1(lean_object* v_x_5247_, lean_object* v_x_5248_){
_start:
{
if (lean_obj_tag(v_x_5247_) == 0)
{
if (lean_obj_tag(v_x_5248_) == 0)
{
uint8_t v___x_5249_; 
v___x_5249_ = 1;
return v___x_5249_;
}
else
{
uint8_t v___x_5250_; 
v___x_5250_ = 0;
return v___x_5250_;
}
}
else
{
if (lean_obj_tag(v_x_5248_) == 0)
{
uint8_t v___x_5251_; 
v___x_5251_ = 0;
return v___x_5251_;
}
else
{
lean_object* v_val_5252_; lean_object* v_val_5253_; uint8_t v___x_5254_; 
v_val_5252_ = lean_ctor_get(v_x_5247_, 0);
v_val_5253_ = lean_ctor_get(v_x_5248_, 0);
v___x_5254_ = lean_nat_dec_eq(v_val_5252_, v_val_5253_);
return v___x_5254_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__1___boxed(lean_object* v_x_5255_, lean_object* v_x_5256_){
_start:
{
uint8_t v_res_5257_; lean_object* v_r_5258_; 
v_res_5257_ = l_instBEqOption_beq___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__1(v_x_5255_, v_x_5256_);
lean_dec(v_x_5256_);
lean_dec(v_x_5255_);
v_r_5258_ = lean_box(v_res_5257_);
return v_r_5258_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg(lean_object* v_xs_5259_, lean_object* v_ys_5260_, lean_object* v_x_5261_){
_start:
{
lean_object* v_zero_5262_; uint8_t v_isZero_5263_; 
v_zero_5262_ = lean_unsigned_to_nat(0u);
v_isZero_5263_ = lean_nat_dec_eq(v_x_5261_, v_zero_5262_);
if (v_isZero_5263_ == 1)
{
lean_dec(v_x_5261_);
return v_isZero_5263_;
}
else
{
lean_object* v_one_5264_; lean_object* v_n_5265_; lean_object* v___x_5266_; lean_object* v___x_5267_; uint8_t v___x_5268_; 
v_one_5264_ = lean_unsigned_to_nat(1u);
v_n_5265_ = lean_nat_sub(v_x_5261_, v_one_5264_);
lean_dec(v_x_5261_);
v___x_5266_ = lean_array_fget_borrowed(v_xs_5259_, v_n_5265_);
v___x_5267_ = lean_array_fget_borrowed(v_ys_5260_, v_n_5265_);
v___x_5268_ = l_instBEqOption_beq___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__1(v___x_5266_, v___x_5267_);
if (v___x_5268_ == 0)
{
lean_dec(v_n_5265_);
return v___x_5268_;
}
else
{
v_x_5261_ = v_n_5265_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg___boxed(lean_object* v_xs_5270_, lean_object* v_ys_5271_, lean_object* v_x_5272_){
_start:
{
uint8_t v_res_5273_; lean_object* v_r_5274_; 
v_res_5273_ = l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg(v_xs_5270_, v_ys_5271_, v_x_5272_);
lean_dec_ref(v_ys_5271_);
lean_dec_ref(v_xs_5270_);
v_r_5274_ = lean_box(v_res_5273_);
return v_r_5274_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__0(size_t v_sz_5275_, size_t v_i_5276_, lean_object* v_bs_5277_){
_start:
{
uint8_t v___x_5278_; 
v___x_5278_ = lean_usize_dec_lt(v_i_5276_, v_sz_5275_);
if (v___x_5278_ == 0)
{
return v_bs_5277_;
}
else
{
lean_object* v_v_5279_; lean_object* v___x_5280_; lean_object* v_bs_x27_5281_; lean_object* v___x_5282_; size_t v___x_5283_; size_t v___x_5284_; lean_object* v___x_5285_; 
v_v_5279_ = lean_array_uget(v_bs_5277_, v_i_5276_);
v___x_5280_ = lean_unsigned_to_nat(0u);
v_bs_x27_5281_ = lean_array_uset(v_bs_5277_, v_i_5276_, v___x_5280_);
v___x_5282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5282_, 0, v_v_5279_);
v___x_5283_ = ((size_t)1ULL);
v___x_5284_ = lean_usize_add(v_i_5276_, v___x_5283_);
v___x_5285_ = lean_array_uset(v_bs_x27_5281_, v_i_5276_, v___x_5282_);
v_i_5276_ = v___x_5284_;
v_bs_5277_ = v___x_5285_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__0___boxed(lean_object* v_sz_5287_, lean_object* v_i_5288_, lean_object* v_bs_5289_){
_start:
{
size_t v_sz_boxed_5290_; size_t v_i_boxed_5291_; lean_object* v_res_5292_; 
v_sz_boxed_5290_ = lean_unbox_usize(v_sz_5287_);
lean_dec(v_sz_5287_);
v_i_boxed_5291_ = lean_unbox_usize(v_i_5288_);
lean_dec(v_i_5288_);
v_res_5292_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__0(v_sz_boxed_5290_, v_i_boxed_5291_, v_bs_5289_);
return v_res_5292_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__3(lean_object* v_fixedParamPerms_5293_, lean_object* v_as_5294_, size_t v_i_5295_, size_t v_stop_5296_){
_start:
{
uint8_t v___x_5297_; 
v___x_5297_ = lean_usize_dec_eq(v_i_5295_, v_stop_5296_);
if (v___x_5297_ == 0)
{
lean_object* v_numFixed_5298_; uint8_t v___x_5299_; lean_object* v___x_5300_; lean_object* v___x_5301_; size_t v_sz_5302_; size_t v___x_5303_; lean_object* v___x_5304_; lean_object* v___x_5305_; lean_object* v___x_5306_; lean_object* v___x_5307_; lean_object* v___x_5308_; lean_object* v___x_5309_; lean_object* v___x_5310_; uint8_t v___x_5311_; 
v_numFixed_5298_ = lean_ctor_get(v_fixedParamPerms_5293_, 0);
v___x_5299_ = 1;
v___x_5300_ = lean_array_uget_borrowed(v_as_5294_, v_i_5295_);
lean_inc(v_numFixed_5298_);
v___x_5301_ = l_Array_range(v_numFixed_5298_);
v_sz_5302_ = lean_array_size(v___x_5301_);
v___x_5303_ = ((size_t)0ULL);
v___x_5304_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__0(v_sz_5302_, v___x_5303_, v___x_5301_);
v___x_5305_ = lean_array_get_size(v___x_5300_);
v___x_5306_ = lean_nat_sub(v___x_5305_, v_numFixed_5298_);
v___x_5307_ = lean_box(0);
v___x_5308_ = lean_mk_array(v___x_5306_, v___x_5307_);
v___x_5309_ = l_Array_append___redArg(v___x_5304_, v___x_5308_);
lean_dec_ref(v___x_5308_);
v___x_5310_ = lean_array_get_size(v___x_5309_);
v___x_5311_ = lean_nat_dec_eq(v___x_5305_, v___x_5310_);
if (v___x_5311_ == 0)
{
lean_dec_ref(v___x_5309_);
lean_dec_ref(v_fixedParamPerms_5293_);
return v___x_5299_;
}
else
{
uint8_t v___x_5312_; 
v___x_5312_ = l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg(v___x_5300_, v___x_5309_, v___x_5305_);
lean_dec_ref(v___x_5309_);
if (v___x_5312_ == 0)
{
lean_dec_ref(v_fixedParamPerms_5293_);
return v___x_5299_;
}
else
{
size_t v___x_5313_; size_t v___x_5314_; 
v___x_5313_ = ((size_t)1ULL);
v___x_5314_ = lean_usize_add(v_i_5295_, v___x_5313_);
v_i_5295_ = v___x_5314_;
goto _start;
}
}
}
else
{
uint8_t v___x_5316_; 
lean_dec_ref(v_fixedParamPerms_5293_);
v___x_5316_ = 0;
return v___x_5316_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__3___boxed(lean_object* v_fixedParamPerms_5317_, lean_object* v_as_5318_, lean_object* v_i_5319_, lean_object* v_stop_5320_){
_start:
{
size_t v_i_boxed_5321_; size_t v_stop_boxed_5322_; uint8_t v_res_5323_; lean_object* v_r_5324_; 
v_i_boxed_5321_ = lean_unbox_usize(v_i_5319_);
lean_dec(v_i_5319_);
v_stop_boxed_5322_ = lean_unbox_usize(v_stop_5320_);
lean_dec(v_stop_5320_);
v_res_5323_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__3(v_fixedParamPerms_5317_, v_as_5318_, v_i_boxed_5321_, v_stop_boxed_5322_);
lean_dec_ref(v_as_5318_);
v_r_5324_ = lean_box(v_res_5323_);
return v_r_5324_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_FixedParamPerms_fixedArePrefix(lean_object* v_fixedParamPerms_5325_){
_start:
{
lean_object* v_perms_5326_; lean_object* v___x_5327_; lean_object* v___x_5328_; uint8_t v___x_5329_; 
v_perms_5326_ = lean_ctor_get(v_fixedParamPerms_5325_, 1);
lean_inc_ref(v_perms_5326_);
v___x_5327_ = lean_unsigned_to_nat(0u);
v___x_5328_ = lean_array_get_size(v_perms_5326_);
v___x_5329_ = lean_nat_dec_lt(v___x_5327_, v___x_5328_);
if (v___x_5329_ == 0)
{
uint8_t v___x_5330_; 
lean_dec_ref(v_perms_5326_);
lean_dec_ref(v_fixedParamPerms_5325_);
v___x_5330_ = 1;
return v___x_5330_;
}
else
{
if (v___x_5329_ == 0)
{
lean_dec_ref(v_perms_5326_);
lean_dec_ref(v_fixedParamPerms_5325_);
return v___x_5329_;
}
else
{
size_t v___x_5331_; size_t v___x_5332_; uint8_t v___x_5333_; 
v___x_5331_ = ((size_t)0ULL);
v___x_5332_ = lean_usize_of_nat(v___x_5328_);
v___x_5333_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__3(v_fixedParamPerms_5325_, v_perms_5326_, v___x_5331_, v___x_5332_);
lean_dec_ref(v_perms_5326_);
if (v___x_5333_ == 0)
{
return v___x_5329_;
}
else
{
uint8_t v___x_5334_; 
v___x_5334_ = 0;
return v___x_5334_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerms_fixedArePrefix___boxed(lean_object* v_fixedParamPerms_5335_){
_start:
{
uint8_t v_res_5336_; lean_object* v_r_5337_; 
v_res_5336_ = l_Lean_Elab_FixedParamPerms_fixedArePrefix(v_fixedParamPerms_5335_);
v_r_5337_ = lean_box(v_res_5336_);
return v_r_5337_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2(lean_object* v_xs_5338_, lean_object* v_ys_5339_, lean_object* v_hsz_5340_, lean_object* v_x_5341_, lean_object* v_x_5342_){
_start:
{
uint8_t v___x_5343_; 
v___x_5343_ = l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___redArg(v_xs_5338_, v_ys_5339_, v_x_5341_);
return v___x_5343_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2___boxed(lean_object* v_xs_5344_, lean_object* v_ys_5345_, lean_object* v_hsz_5346_, lean_object* v_x_5347_, lean_object* v_x_5348_){
_start:
{
uint8_t v_res_5349_; lean_object* v_r_5350_; 
v_res_5349_ = l_Array_isEqvAux___at___00Lean_Elab_FixedParamPerms_fixedArePrefix_spec__2(v_xs_5344_, v_ys_5345_, v_hsz_5346_, v_x_5347_, v_x_5348_);
lean_dec_ref(v_ys_5345_);
lean_dec_ref(v_xs_5344_);
v_r_5350_ = lean_box(v_res_5349_);
return v_r_5350_;
}
}
static lean_object* _init_l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0___closed__0(void){
_start:
{
lean_object* v___x_5351_; lean_object* v___x_5352_; 
v___x_5351_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_5352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5352_, 0, v___x_5351_);
lean_ctor_set(v___x_5352_, 1, v___x_5351_);
return v___x_5352_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0(lean_object* v_msg_5353_){
_start:
{
lean_object* v___f_5354_; lean_object* v___f_5355_; lean_object* v___f_5356_; lean_object* v___f_5357_; lean_object* v___f_5358_; lean_object* v___f_5359_; lean_object* v___f_5360_; lean_object* v___x_5361_; lean_object* v___x_5362_; lean_object* v___x_5363_; lean_object* v___x_5364_; lean_object* v___x_5365_; lean_object* v___x_5366_; lean_object* v___x_5367_; lean_object* v___x_5368_; 
v___f_5354_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__0));
v___f_5355_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__1));
v___f_5356_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__2));
v___f_5357_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__3));
v___f_5358_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__4));
v___f_5359_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__5));
v___f_5360_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__6));
v___x_5361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5361_, 0, v___f_5354_);
lean_ctor_set(v___x_5361_, 1, v___f_5355_);
v___x_5362_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5362_, 0, v___x_5361_);
lean_ctor_set(v___x_5362_, 1, v___f_5356_);
lean_ctor_set(v___x_5362_, 2, v___f_5357_);
lean_ctor_set(v___x_5362_, 3, v___f_5358_);
lean_ctor_set(v___x_5362_, 4, v___f_5359_);
v___x_5363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5363_, 0, v___x_5362_);
lean_ctor_set(v___x_5363_, 1, v___f_5360_);
v___x_5364_ = ((lean_object*)(l_Lean_Elab_instInhabitedFixedParamPerms_default));
v___x_5365_ = lean_obj_once(&l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0___closed__0, &l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0___closed__0_once, _init_l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0___closed__0);
v___x_5366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5366_, 0, v___x_5364_);
lean_ctor_set(v___x_5366_, 1, v___x_5365_);
v___x_5367_ = l_instInhabitedOfMonad___redArg(v___x_5363_, v___x_5366_);
v___x_5368_ = lean_panic_fn_borrowed(v___x_5367_, v_msg_5353_);
lean_dec(v___x_5367_);
return v___x_5368_;
}
}
static lean_object* _init_l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3___closed__0(void){
_start:
{
lean_object* v___x_5369_; lean_object* v___x_5370_; 
v___x_5369_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_5370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5370_, 0, v___x_5369_);
return v___x_5370_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3(lean_object* v_msg_5371_){
_start:
{
lean_object* v___f_5372_; lean_object* v___f_5373_; lean_object* v___f_5374_; lean_object* v___f_5375_; lean_object* v___f_5376_; lean_object* v___f_5377_; lean_object* v___f_5378_; lean_object* v___x_5379_; lean_object* v___x_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; lean_object* v___x_5384_; 
v___f_5372_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__0));
v___f_5373_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__1));
v___f_5374_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__2));
v___f_5375_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__3));
v___f_5376_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__4));
v___f_5377_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__5));
v___f_5378_ = ((lean_object*)(l_panic___at___00__private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_pickFixed_go_spec__0___redArg___closed__6));
v___x_5379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5379_, 0, v___f_5372_);
lean_ctor_set(v___x_5379_, 1, v___f_5373_);
v___x_5380_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5380_, 0, v___x_5379_);
lean_ctor_set(v___x_5380_, 1, v___f_5374_);
lean_ctor_set(v___x_5380_, 2, v___f_5375_);
lean_ctor_set(v___x_5380_, 3, v___f_5376_);
lean_ctor_set(v___x_5380_, 4, v___f_5377_);
v___x_5381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5381_, 0, v___x_5380_);
lean_ctor_set(v___x_5381_, 1, v___f_5378_);
v___x_5382_ = lean_obj_once(&l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3___closed__0, &l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3___closed__0_once, _init_l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3___closed__0);
v___x_5383_ = l_instInhabitedOfMonad___redArg(v___x_5381_, v___x_5382_);
v___x_5384_ = lean_panic_fn_borrowed(v___x_5383_, v_msg_5371_);
lean_dec(v___x_5383_);
return v___x_5384_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__5(lean_object* v___x_5385_, lean_object* v___x_5386_, lean_object* v___x_5387_, lean_object* v_as_5388_, size_t v_sz_5389_, size_t v_i_5390_, lean_object* v_b_5391_){
_start:
{
lean_object* v_a_5393_; uint8_t v___x_5397_; 
v___x_5397_ = lean_usize_dec_lt(v_i_5390_, v_sz_5389_);
if (v___x_5397_ == 0)
{
return v_b_5391_;
}
else
{
lean_object* v_fst_5398_; lean_object* v_snd_5399_; lean_object* v___x_5401_; uint8_t v_isShared_5402_; uint8_t v_isSharedCheck_5424_; 
v_fst_5398_ = lean_ctor_get(v_b_5391_, 0);
v_snd_5399_ = lean_ctor_get(v_b_5391_, 1);
v_isSharedCheck_5424_ = !lean_is_exclusive(v_b_5391_);
if (v_isSharedCheck_5424_ == 0)
{
v___x_5401_ = v_b_5391_;
v_isShared_5402_ = v_isSharedCheck_5424_;
goto v_resetjp_5400_;
}
else
{
lean_inc(v_snd_5399_);
lean_inc(v_fst_5398_);
lean_dec(v_b_5391_);
v___x_5401_ = lean_box(0);
v_isShared_5402_ = v_isSharedCheck_5424_;
goto v_resetjp_5400_;
}
v_resetjp_5400_:
{
lean_object* v___x_5403_; lean_object* v_a_5404_; lean_object* v___x_5405_; 
v___x_5403_ = lean_box(0);
v_a_5404_ = lean_array_uget_borrowed(v_as_5388_, v_i_5390_);
v___x_5405_ = lean_array_get_borrowed(v___x_5403_, v___x_5385_, v_a_5404_);
if (lean_obj_tag(v___x_5405_) == 1)
{
lean_object* v_val_5406_; uint8_t v___x_5407_; lean_object* v___x_5408_; lean_object* v___x_5409_; uint8_t v___x_5410_; 
v_val_5406_ = lean_ctor_get(v___x_5405_, 0);
v___x_5407_ = 0;
v___x_5408_ = lean_box(v___x_5407_);
v___x_5409_ = lean_array_get(v___x_5408_, v_fst_5398_, v_val_5406_);
lean_dec(v___x_5408_);
v___x_5410_ = lean_unbox(v___x_5409_);
lean_dec(v___x_5409_);
if (v___x_5410_ == 0)
{
uint8_t v_changed_5411_; lean_object* v___x_5412_; lean_object* v___x_5413_; lean_object* v___x_5414_; lean_object* v___x_5416_; 
lean_dec(v_snd_5399_);
v_changed_5411_ = lean_nat_dec_eq(v___x_5386_, v___x_5387_);
v___x_5412_ = lean_box(v_changed_5411_);
v___x_5413_ = lean_array_set(v_fst_5398_, v_val_5406_, v___x_5412_);
v___x_5414_ = lean_box(v_changed_5411_);
if (v_isShared_5402_ == 0)
{
lean_ctor_set(v___x_5401_, 1, v___x_5414_);
lean_ctor_set(v___x_5401_, 0, v___x_5413_);
v___x_5416_ = v___x_5401_;
goto v_reusejp_5415_;
}
else
{
lean_object* v_reuseFailAlloc_5417_; 
v_reuseFailAlloc_5417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5417_, 0, v___x_5413_);
lean_ctor_set(v_reuseFailAlloc_5417_, 1, v___x_5414_);
v___x_5416_ = v_reuseFailAlloc_5417_;
goto v_reusejp_5415_;
}
v_reusejp_5415_:
{
v_a_5393_ = v___x_5416_;
goto v___jp_5392_;
}
}
else
{
lean_object* v___x_5419_; 
if (v_isShared_5402_ == 0)
{
v___x_5419_ = v___x_5401_;
goto v_reusejp_5418_;
}
else
{
lean_object* v_reuseFailAlloc_5420_; 
v_reuseFailAlloc_5420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5420_, 0, v_fst_5398_);
lean_ctor_set(v_reuseFailAlloc_5420_, 1, v_snd_5399_);
v___x_5419_ = v_reuseFailAlloc_5420_;
goto v_reusejp_5418_;
}
v_reusejp_5418_:
{
v_a_5393_ = v___x_5419_;
goto v___jp_5392_;
}
}
}
else
{
lean_object* v___x_5422_; 
if (v_isShared_5402_ == 0)
{
v___x_5422_ = v___x_5401_;
goto v_reusejp_5421_;
}
else
{
lean_object* v_reuseFailAlloc_5423_; 
v_reuseFailAlloc_5423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5423_, 0, v_fst_5398_);
lean_ctor_set(v_reuseFailAlloc_5423_, 1, v_snd_5399_);
v___x_5422_ = v_reuseFailAlloc_5423_;
goto v_reusejp_5421_;
}
v_reusejp_5421_:
{
v_a_5393_ = v___x_5422_;
goto v___jp_5392_;
}
}
}
}
v___jp_5392_:
{
size_t v___x_5394_; size_t v___x_5395_; 
v___x_5394_ = ((size_t)1ULL);
v___x_5395_ = lean_usize_add(v_i_5390_, v___x_5394_);
v_i_5390_ = v___x_5395_;
v_b_5391_ = v_a_5393_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__5___boxed(lean_object* v___x_5425_, lean_object* v___x_5426_, lean_object* v___x_5427_, lean_object* v_as_5428_, lean_object* v_sz_5429_, lean_object* v_i_5430_, lean_object* v_b_5431_){
_start:
{
size_t v_sz_boxed_5432_; size_t v_i_boxed_5433_; lean_object* v_res_5434_; 
v_sz_boxed_5432_ = lean_unbox_usize(v_sz_5429_);
lean_dec(v_sz_5429_);
v_i_boxed_5433_ = lean_unbox_usize(v_i_5430_);
lean_dec(v_i_5430_);
v_res_5434_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__5(v___x_5425_, v___x_5426_, v___x_5427_, v_as_5428_, v_sz_boxed_5432_, v_i_boxed_5433_, v_b_5431_);
lean_dec_ref(v_as_5428_);
lean_dec(v___x_5427_);
lean_dec(v___x_5426_);
lean_dec_ref(v___x_5425_);
return v_res_5434_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg(lean_object* v_upperBound_5435_, lean_object* v___x_5436_, lean_object* v_fixedParamPerms_5437_, lean_object* v_next_5438_, lean_object* v___x_5439_, lean_object* v___x_5440_, lean_object* v_a_5441_, lean_object* v_b_5442_){
_start:
{
lean_object* v_a_5444_; uint8_t v___x_5448_; 
v___x_5448_ = lean_nat_dec_lt(v_a_5441_, v_upperBound_5435_);
if (v___x_5448_ == 0)
{
lean_dec(v_a_5441_);
return v_b_5442_;
}
else
{
lean_object* v_fst_5449_; lean_object* v_snd_5450_; lean_object* v___x_5452_; uint8_t v_isShared_5453_; uint8_t v_isSharedCheck_5485_; 
v_fst_5449_ = lean_ctor_get(v_b_5442_, 0);
v_snd_5450_ = lean_ctor_get(v_b_5442_, 1);
v_isSharedCheck_5485_ = !lean_is_exclusive(v_b_5442_);
if (v_isSharedCheck_5485_ == 0)
{
v___x_5452_ = v_b_5442_;
v_isShared_5453_ = v_isSharedCheck_5485_;
goto v_resetjp_5451_;
}
else
{
lean_inc(v_snd_5450_);
lean_inc(v_fst_5449_);
lean_dec(v_b_5442_);
v___x_5452_ = lean_box(0);
v_isShared_5453_ = v_isSharedCheck_5485_;
goto v_resetjp_5451_;
}
v_resetjp_5451_:
{
lean_object* v___x_5454_; 
v___x_5454_ = lean_array_fget_borrowed(v___x_5436_, v_a_5441_);
if (lean_obj_tag(v___x_5454_) == 1)
{
lean_object* v_val_5455_; uint8_t v___x_5456_; lean_object* v___x_5457_; lean_object* v___x_5458_; uint8_t v___x_5459_; 
v_val_5455_ = lean_ctor_get(v___x_5454_, 0);
v___x_5456_ = 0;
v___x_5457_ = lean_box(v___x_5456_);
v___x_5458_ = lean_array_get(v___x_5457_, v_fst_5449_, v_val_5455_);
lean_dec(v___x_5457_);
v___x_5459_ = lean_unbox(v___x_5458_);
lean_dec(v___x_5458_);
if (v___x_5459_ == 0)
{
lean_object* v___x_5461_; 
if (v_isShared_5453_ == 0)
{
v___x_5461_ = v___x_5452_;
goto v_reusejp_5460_;
}
else
{
lean_object* v_reuseFailAlloc_5462_; 
v_reuseFailAlloc_5462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5462_, 0, v_fst_5449_);
lean_ctor_set(v_reuseFailAlloc_5462_, 1, v_snd_5450_);
v___x_5461_ = v_reuseFailAlloc_5462_;
goto v_reusejp_5460_;
}
v_reusejp_5460_:
{
v_a_5444_ = v___x_5461_;
goto v___jp_5443_;
}
}
else
{
lean_object* v_revDeps_5463_; lean_object* v___x_5464_; lean_object* v___x_5465_; lean_object* v___x_5466_; lean_object* v___x_5468_; 
v_revDeps_5463_ = lean_ctor_get(v_fixedParamPerms_5437_, 2);
v___x_5464_ = lean_obj_once(&l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0, &l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0_once, _init_l_Lean_Elab_FixedParams_Info_mayBeFixed___closed__0);
v___x_5465_ = lean_array_get_borrowed(v___x_5464_, v_revDeps_5463_, v_next_5438_);
v___x_5466_ = lean_array_get_borrowed(v___x_5464_, v___x_5465_, v_a_5441_);
if (v_isShared_5453_ == 0)
{
v___x_5468_ = v___x_5452_;
goto v_reusejp_5467_;
}
else
{
lean_object* v_reuseFailAlloc_5481_; 
v_reuseFailAlloc_5481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5481_, 0, v_fst_5449_);
lean_ctor_set(v_reuseFailAlloc_5481_, 1, v_snd_5450_);
v___x_5468_ = v_reuseFailAlloc_5481_;
goto v_reusejp_5467_;
}
v_reusejp_5467_:
{
size_t v_sz_5469_; size_t v___x_5470_; lean_object* v___x_5471_; lean_object* v_fst_5472_; lean_object* v_snd_5473_; lean_object* v___x_5475_; uint8_t v_isShared_5476_; uint8_t v_isSharedCheck_5480_; 
v_sz_5469_ = lean_array_size(v___x_5466_);
v___x_5470_ = ((size_t)0ULL);
v___x_5471_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__5(v___x_5436_, v___x_5439_, v___x_5440_, v___x_5466_, v_sz_5469_, v___x_5470_, v___x_5468_);
v_fst_5472_ = lean_ctor_get(v___x_5471_, 0);
v_snd_5473_ = lean_ctor_get(v___x_5471_, 1);
v_isSharedCheck_5480_ = !lean_is_exclusive(v___x_5471_);
if (v_isSharedCheck_5480_ == 0)
{
v___x_5475_ = v___x_5471_;
v_isShared_5476_ = v_isSharedCheck_5480_;
goto v_resetjp_5474_;
}
else
{
lean_inc(v_snd_5473_);
lean_inc(v_fst_5472_);
lean_dec(v___x_5471_);
v___x_5475_ = lean_box(0);
v_isShared_5476_ = v_isSharedCheck_5480_;
goto v_resetjp_5474_;
}
v_resetjp_5474_:
{
lean_object* v___x_5478_; 
if (v_isShared_5476_ == 0)
{
v___x_5478_ = v___x_5475_;
goto v_reusejp_5477_;
}
else
{
lean_object* v_reuseFailAlloc_5479_; 
v_reuseFailAlloc_5479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5479_, 0, v_fst_5472_);
lean_ctor_set(v_reuseFailAlloc_5479_, 1, v_snd_5473_);
v___x_5478_ = v_reuseFailAlloc_5479_;
goto v_reusejp_5477_;
}
v_reusejp_5477_:
{
v_a_5444_ = v___x_5478_;
goto v___jp_5443_;
}
}
}
}
}
else
{
lean_object* v___x_5483_; 
if (v_isShared_5453_ == 0)
{
v___x_5483_ = v___x_5452_;
goto v_reusejp_5482_;
}
else
{
lean_object* v_reuseFailAlloc_5484_; 
v_reuseFailAlloc_5484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5484_, 0, v_fst_5449_);
lean_ctor_set(v_reuseFailAlloc_5484_, 1, v_snd_5450_);
v___x_5483_ = v_reuseFailAlloc_5484_;
goto v_reusejp_5482_;
}
v_reusejp_5482_:
{
v_a_5444_ = v___x_5483_;
goto v___jp_5443_;
}
}
}
}
v___jp_5443_:
{
lean_object* v___x_5445_; lean_object* v___x_5446_; 
v___x_5445_ = lean_unsigned_to_nat(1u);
v___x_5446_ = lean_nat_add(v_a_5441_, v___x_5445_);
lean_dec(v_a_5441_);
v_a_5441_ = v___x_5446_;
v_b_5442_ = v_a_5444_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg___boxed(lean_object* v_upperBound_5486_, lean_object* v___x_5487_, lean_object* v_fixedParamPerms_5488_, lean_object* v_next_5489_, lean_object* v___x_5490_, lean_object* v___x_5491_, lean_object* v_a_5492_, lean_object* v_b_5493_){
_start:
{
lean_object* v_res_5494_; 
v_res_5494_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg(v_upperBound_5486_, v___x_5487_, v_fixedParamPerms_5488_, v_next_5489_, v___x_5490_, v___x_5491_, v_a_5492_, v_b_5493_);
lean_dec(v___x_5491_);
lean_dec(v___x_5490_);
lean_dec(v_next_5489_);
lean_dec_ref(v_fixedParamPerms_5488_);
lean_dec_ref(v___x_5487_);
lean_dec(v_upperBound_5486_);
return v_res_5494_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg(lean_object* v_upperBound_5495_, lean_object* v___x_5496_, lean_object* v_fixedParamPerms_5497_, lean_object* v___x_5498_, lean_object* v___x_5499_, lean_object* v_a_5500_, lean_object* v_b_5501_){
_start:
{
uint8_t v___x_5502_; 
v___x_5502_ = lean_nat_dec_lt(v_a_5500_, v_upperBound_5495_);
if (v___x_5502_ == 0)
{
lean_dec(v_a_5500_);
return v_b_5501_;
}
else
{
lean_object* v_fst_5503_; lean_object* v_snd_5504_; lean_object* v___x_5506_; uint8_t v_isShared_5507_; uint8_t v_isSharedCheck_5527_; 
v_fst_5503_ = lean_ctor_get(v_b_5501_, 0);
v_snd_5504_ = lean_ctor_get(v_b_5501_, 1);
v_isSharedCheck_5527_ = !lean_is_exclusive(v_b_5501_);
if (v_isSharedCheck_5527_ == 0)
{
v___x_5506_ = v_b_5501_;
v_isShared_5507_ = v_isSharedCheck_5527_;
goto v_resetjp_5505_;
}
else
{
lean_inc(v_snd_5504_);
lean_inc(v_fst_5503_);
lean_dec(v_b_5501_);
v___x_5506_ = lean_box(0);
v_isShared_5507_ = v_isSharedCheck_5527_;
goto v_resetjp_5505_;
}
v_resetjp_5505_:
{
lean_object* v___x_5508_; lean_object* v___x_5509_; lean_object* v___x_5510_; lean_object* v___x_5512_; 
v___x_5508_ = lean_array_fget_borrowed(v___x_5496_, v_a_5500_);
v___x_5509_ = lean_array_get_size(v___x_5508_);
v___x_5510_ = lean_unsigned_to_nat(0u);
if (v_isShared_5507_ == 0)
{
v___x_5512_ = v___x_5506_;
goto v_reusejp_5511_;
}
else
{
lean_object* v_reuseFailAlloc_5526_; 
v_reuseFailAlloc_5526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5526_, 0, v_fst_5503_);
lean_ctor_set(v_reuseFailAlloc_5526_, 1, v_snd_5504_);
v___x_5512_ = v_reuseFailAlloc_5526_;
goto v_reusejp_5511_;
}
v_reusejp_5511_:
{
lean_object* v___x_5513_; lean_object* v_fst_5514_; lean_object* v_snd_5515_; lean_object* v___x_5517_; uint8_t v_isShared_5518_; uint8_t v_isSharedCheck_5525_; 
v___x_5513_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg(v___x_5509_, v___x_5508_, v_fixedParamPerms_5497_, v_a_5500_, v___x_5498_, v___x_5499_, v___x_5510_, v___x_5512_);
v_fst_5514_ = lean_ctor_get(v___x_5513_, 0);
v_snd_5515_ = lean_ctor_get(v___x_5513_, 1);
v_isSharedCheck_5525_ = !lean_is_exclusive(v___x_5513_);
if (v_isSharedCheck_5525_ == 0)
{
v___x_5517_ = v___x_5513_;
v_isShared_5518_ = v_isSharedCheck_5525_;
goto v_resetjp_5516_;
}
else
{
lean_inc(v_snd_5515_);
lean_inc(v_fst_5514_);
lean_dec(v___x_5513_);
v___x_5517_ = lean_box(0);
v_isShared_5518_ = v_isSharedCheck_5525_;
goto v_resetjp_5516_;
}
v_resetjp_5516_:
{
lean_object* v___x_5520_; 
if (v_isShared_5518_ == 0)
{
v___x_5520_ = v___x_5517_;
goto v_reusejp_5519_;
}
else
{
lean_object* v_reuseFailAlloc_5524_; 
v_reuseFailAlloc_5524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5524_, 0, v_fst_5514_);
lean_ctor_set(v_reuseFailAlloc_5524_, 1, v_snd_5515_);
v___x_5520_ = v_reuseFailAlloc_5524_;
goto v_reusejp_5519_;
}
v_reusejp_5519_:
{
lean_object* v___x_5521_; lean_object* v___x_5522_; 
v___x_5521_ = lean_unsigned_to_nat(1u);
v___x_5522_ = lean_nat_add(v_a_5500_, v___x_5521_);
lean_dec(v_a_5500_);
v_a_5500_ = v___x_5522_;
v_b_5501_ = v___x_5520_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg___boxed(lean_object* v_upperBound_5528_, lean_object* v___x_5529_, lean_object* v_fixedParamPerms_5530_, lean_object* v___x_5531_, lean_object* v___x_5532_, lean_object* v_a_5533_, lean_object* v_b_5534_){
_start:
{
lean_object* v_res_5535_; 
v_res_5535_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg(v_upperBound_5528_, v___x_5529_, v_fixedParamPerms_5530_, v___x_5531_, v___x_5532_, v_a_5533_, v_b_5534_);
lean_dec(v___x_5532_);
lean_dec(v___x_5531_);
lean_dec_ref(v_fixedParamPerms_5530_);
lean_dec_ref(v___x_5529_);
lean_dec(v_upperBound_5528_);
return v_res_5535_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg(lean_object* v_upperBound_5536_, lean_object* v___x_5537_, lean_object* v___x_5538_, lean_object* v___x_5539_, lean_object* v_fixedParamPerms_5540_, lean_object* v_a_5541_, lean_object* v_b_5542_){
_start:
{
uint8_t v___x_5543_; 
v___x_5543_ = lean_nat_dec_lt(v_a_5541_, v_upperBound_5536_);
if (v___x_5543_ == 0)
{
return v_b_5542_;
}
else
{
lean_object* v_fst_5544_; lean_object* v_snd_5545_; lean_object* v___x_5547_; uint8_t v_isShared_5548_; uint8_t v_isSharedCheck_5568_; 
v_fst_5544_ = lean_ctor_get(v_b_5542_, 0);
v_snd_5545_ = lean_ctor_get(v_b_5542_, 1);
v_isSharedCheck_5568_ = !lean_is_exclusive(v_b_5542_);
if (v_isSharedCheck_5568_ == 0)
{
v___x_5547_ = v_b_5542_;
v_isShared_5548_ = v_isSharedCheck_5568_;
goto v_resetjp_5546_;
}
else
{
lean_inc(v_snd_5545_);
lean_inc(v_fst_5544_);
lean_dec(v_b_5542_);
v___x_5547_ = lean_box(0);
v_isShared_5548_ = v_isSharedCheck_5568_;
goto v_resetjp_5546_;
}
v_resetjp_5546_:
{
lean_object* v___x_5549_; lean_object* v___x_5550_; lean_object* v___x_5551_; lean_object* v___x_5553_; 
v___x_5549_ = lean_array_fget_borrowed(v___x_5537_, v_a_5541_);
v___x_5550_ = lean_array_get_size(v___x_5549_);
v___x_5551_ = lean_unsigned_to_nat(0u);
if (v_isShared_5548_ == 0)
{
v___x_5553_ = v___x_5547_;
goto v_reusejp_5552_;
}
else
{
lean_object* v_reuseFailAlloc_5567_; 
v_reuseFailAlloc_5567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5567_, 0, v_fst_5544_);
lean_ctor_set(v_reuseFailAlloc_5567_, 1, v_snd_5545_);
v___x_5553_ = v_reuseFailAlloc_5567_;
goto v_reusejp_5552_;
}
v_reusejp_5552_:
{
lean_object* v___x_5554_; lean_object* v_fst_5555_; lean_object* v_snd_5556_; lean_object* v___x_5558_; uint8_t v_isShared_5559_; uint8_t v_isSharedCheck_5566_; 
v___x_5554_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg(v___x_5550_, v___x_5549_, v_fixedParamPerms_5540_, v_a_5541_, v___x_5538_, v___x_5539_, v___x_5551_, v___x_5553_);
v_fst_5555_ = lean_ctor_get(v___x_5554_, 0);
v_snd_5556_ = lean_ctor_get(v___x_5554_, 1);
v_isSharedCheck_5566_ = !lean_is_exclusive(v___x_5554_);
if (v_isSharedCheck_5566_ == 0)
{
v___x_5558_ = v___x_5554_;
v_isShared_5559_ = v_isSharedCheck_5566_;
goto v_resetjp_5557_;
}
else
{
lean_inc(v_snd_5556_);
lean_inc(v_fst_5555_);
lean_dec(v___x_5554_);
v___x_5558_ = lean_box(0);
v_isShared_5559_ = v_isSharedCheck_5566_;
goto v_resetjp_5557_;
}
v_resetjp_5557_:
{
lean_object* v___x_5561_; 
if (v_isShared_5559_ == 0)
{
v___x_5561_ = v___x_5558_;
goto v_reusejp_5560_;
}
else
{
lean_object* v_reuseFailAlloc_5565_; 
v_reuseFailAlloc_5565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5565_, 0, v_fst_5555_);
lean_ctor_set(v_reuseFailAlloc_5565_, 1, v_snd_5556_);
v___x_5561_ = v_reuseFailAlloc_5565_;
goto v_reusejp_5560_;
}
v_reusejp_5560_:
{
lean_object* v___x_5562_; lean_object* v___x_5563_; lean_object* v___x_5564_; 
v___x_5562_ = lean_unsigned_to_nat(1u);
v___x_5563_ = lean_nat_add(v_a_5541_, v___x_5562_);
v___x_5564_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg(v_upperBound_5536_, v___x_5537_, v_fixedParamPerms_5540_, v___x_5538_, v___x_5539_, v___x_5563_, v___x_5561_);
return v___x_5564_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg___boxed(lean_object* v_upperBound_5569_, lean_object* v___x_5570_, lean_object* v___x_5571_, lean_object* v___x_5572_, lean_object* v_fixedParamPerms_5573_, lean_object* v_a_5574_, lean_object* v_b_5575_){
_start:
{
lean_object* v_res_5576_; 
v_res_5576_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg(v_upperBound_5569_, v___x_5570_, v___x_5571_, v___x_5572_, v_fixedParamPerms_5573_, v_a_5574_, v_b_5575_);
lean_dec(v_a_5574_);
lean_dec_ref(v_fixedParamPerms_5573_);
lean_dec(v___x_5572_);
lean_dec(v___x_5571_);
lean_dec_ref(v___x_5570_);
lean_dec(v_upperBound_5569_);
return v_res_5576_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg(lean_object* v___x_5577_, lean_object* v___x_5578_, lean_object* v___x_5579_, lean_object* v_fixedParamPerms_5580_, lean_object* v_a_5581_){
_start:
{
lean_object* v_snd_5582_; uint8_t v___x_5583_; 
v_snd_5582_ = lean_ctor_get(v_a_5581_, 1);
v___x_5583_ = lean_unbox(v_snd_5582_);
if (v___x_5583_ == 0)
{
lean_object* v_fst_5584_; lean_object* v___x_5586_; uint8_t v_isShared_5587_; uint8_t v_isSharedCheck_5591_; 
lean_inc(v_snd_5582_);
v_fst_5584_ = lean_ctor_get(v_a_5581_, 0);
v_isSharedCheck_5591_ = !lean_is_exclusive(v_a_5581_);
if (v_isSharedCheck_5591_ == 0)
{
lean_object* v_unused_5592_; 
v_unused_5592_ = lean_ctor_get(v_a_5581_, 1);
lean_dec(v_unused_5592_);
v___x_5586_ = v_a_5581_;
v_isShared_5587_ = v_isSharedCheck_5591_;
goto v_resetjp_5585_;
}
else
{
lean_inc(v_fst_5584_);
lean_dec(v_a_5581_);
v___x_5586_ = lean_box(0);
v_isShared_5587_ = v_isSharedCheck_5591_;
goto v_resetjp_5585_;
}
v_resetjp_5585_:
{
lean_object* v___x_5589_; 
if (v_isShared_5587_ == 0)
{
v___x_5589_ = v___x_5586_;
goto v_reusejp_5588_;
}
else
{
lean_object* v_reuseFailAlloc_5590_; 
v_reuseFailAlloc_5590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5590_, 0, v_fst_5584_);
lean_ctor_set(v_reuseFailAlloc_5590_, 1, v_snd_5582_);
v___x_5589_ = v_reuseFailAlloc_5590_;
goto v_reusejp_5588_;
}
v_reusejp_5588_:
{
return v___x_5589_;
}
}
}
else
{
lean_object* v_fst_5593_; lean_object* v___x_5595_; uint8_t v_isShared_5596_; uint8_t v_isSharedCheck_5614_; 
v_fst_5593_ = lean_ctor_get(v_a_5581_, 0);
v_isSharedCheck_5614_ = !lean_is_exclusive(v_a_5581_);
if (v_isSharedCheck_5614_ == 0)
{
lean_object* v_unused_5615_; 
v_unused_5615_ = lean_ctor_get(v_a_5581_, 1);
lean_dec(v_unused_5615_);
v___x_5595_ = v_a_5581_;
v_isShared_5596_ = v_isSharedCheck_5614_;
goto v_resetjp_5594_;
}
else
{
lean_inc(v_fst_5593_);
lean_dec(v_a_5581_);
v___x_5595_ = lean_box(0);
v_isShared_5596_ = v_isSharedCheck_5614_;
goto v_resetjp_5594_;
}
v_resetjp_5594_:
{
uint8_t v_changed_5597_; lean_object* v___x_5598_; lean_object* v___x_5599_; lean_object* v___x_5601_; 
v_changed_5597_ = 0;
v___x_5598_ = lean_unsigned_to_nat(0u);
v___x_5599_ = lean_box(v_changed_5597_);
if (v_isShared_5596_ == 0)
{
lean_ctor_set(v___x_5595_, 1, v___x_5599_);
v___x_5601_ = v___x_5595_;
goto v_reusejp_5600_;
}
else
{
lean_object* v_reuseFailAlloc_5613_; 
v_reuseFailAlloc_5613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5613_, 0, v_fst_5593_);
lean_ctor_set(v_reuseFailAlloc_5613_, 1, v___x_5599_);
v___x_5601_ = v_reuseFailAlloc_5613_;
goto v_reusejp_5600_;
}
v_reusejp_5600_:
{
lean_object* v___x_5602_; lean_object* v_fst_5603_; lean_object* v_snd_5604_; lean_object* v___x_5606_; uint8_t v_isShared_5607_; uint8_t v_isSharedCheck_5612_; 
v___x_5602_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg(v___x_5577_, v___x_5578_, v___x_5579_, v___x_5577_, v_fixedParamPerms_5580_, v___x_5598_, v___x_5601_);
v_fst_5603_ = lean_ctor_get(v___x_5602_, 0);
v_snd_5604_ = lean_ctor_get(v___x_5602_, 1);
v_isSharedCheck_5612_ = !lean_is_exclusive(v___x_5602_);
if (v_isSharedCheck_5612_ == 0)
{
v___x_5606_ = v___x_5602_;
v_isShared_5607_ = v_isSharedCheck_5612_;
goto v_resetjp_5605_;
}
else
{
lean_inc(v_snd_5604_);
lean_inc(v_fst_5603_);
lean_dec(v___x_5602_);
v___x_5606_ = lean_box(0);
v_isShared_5607_ = v_isSharedCheck_5612_;
goto v_resetjp_5605_;
}
v_resetjp_5605_:
{
lean_object* v___x_5609_; 
if (v_isShared_5607_ == 0)
{
v___x_5609_ = v___x_5606_;
goto v_reusejp_5608_;
}
else
{
lean_object* v_reuseFailAlloc_5611_; 
v_reuseFailAlloc_5611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5611_, 0, v_fst_5603_);
lean_ctor_set(v_reuseFailAlloc_5611_, 1, v_snd_5604_);
v___x_5609_ = v_reuseFailAlloc_5611_;
goto v_reusejp_5608_;
}
v_reusejp_5608_:
{
v_a_5581_ = v___x_5609_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg___boxed(lean_object* v___x_5616_, lean_object* v___x_5617_, lean_object* v___x_5618_, lean_object* v_fixedParamPerms_5619_, lean_object* v_a_5620_){
_start:
{
lean_object* v_res_5621_; 
v_res_5621_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg(v___x_5616_, v___x_5617_, v___x_5618_, v_fixedParamPerms_5619_, v_a_5620_);
lean_dec_ref(v_fixedParamPerms_5619_);
lean_dec(v___x_5618_);
lean_dec_ref(v___x_5617_);
lean_dec(v___x_5616_);
return v_res_5621_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg(lean_object* v_upperBound_5622_, lean_object* v_a_5623_, lean_object* v_b_5624_){
_start:
{
lean_object* v_a_5626_; uint8_t v___x_5630_; 
v___x_5630_ = lean_nat_dec_lt(v_a_5623_, v_upperBound_5622_);
if (v___x_5630_ == 0)
{
lean_dec(v_a_5623_);
return v_b_5624_;
}
else
{
lean_object* v_snd_5631_; lean_object* v_snd_5632_; lean_object* v_snd_5633_; lean_object* v_snd_5634_; lean_object* v_fst_5635_; lean_object* v___x_5637_; uint8_t v_isShared_5638_; uint8_t v_isSharedCheck_5747_; 
v_snd_5631_ = lean_ctor_get(v_b_5624_, 1);
lean_inc(v_snd_5631_);
v_snd_5632_ = lean_ctor_get(v_snd_5631_, 1);
lean_inc(v_snd_5632_);
v_snd_5633_ = lean_ctor_get(v_snd_5632_, 1);
lean_inc(v_snd_5633_);
v_snd_5634_ = lean_ctor_get(v_snd_5633_, 1);
lean_inc(v_snd_5634_);
v_fst_5635_ = lean_ctor_get(v_b_5624_, 0);
v_isSharedCheck_5747_ = !lean_is_exclusive(v_b_5624_);
if (v_isSharedCheck_5747_ == 0)
{
lean_object* v_unused_5748_; 
v_unused_5748_ = lean_ctor_get(v_b_5624_, 1);
lean_dec(v_unused_5748_);
v___x_5637_ = v_b_5624_;
v_isShared_5638_ = v_isSharedCheck_5747_;
goto v_resetjp_5636_;
}
else
{
lean_inc(v_fst_5635_);
lean_dec(v_b_5624_);
v___x_5637_ = lean_box(0);
v_isShared_5638_ = v_isSharedCheck_5747_;
goto v_resetjp_5636_;
}
v_resetjp_5636_:
{
lean_object* v_fst_5639_; lean_object* v___x_5641_; uint8_t v_isShared_5642_; uint8_t v_isSharedCheck_5745_; 
v_fst_5639_ = lean_ctor_get(v_snd_5631_, 0);
v_isSharedCheck_5745_ = !lean_is_exclusive(v_snd_5631_);
if (v_isSharedCheck_5745_ == 0)
{
lean_object* v_unused_5746_; 
v_unused_5746_ = lean_ctor_get(v_snd_5631_, 1);
lean_dec(v_unused_5746_);
v___x_5641_ = v_snd_5631_;
v_isShared_5642_ = v_isSharedCheck_5745_;
goto v_resetjp_5640_;
}
else
{
lean_inc(v_fst_5639_);
lean_dec(v_snd_5631_);
v___x_5641_ = lean_box(0);
v_isShared_5642_ = v_isSharedCheck_5745_;
goto v_resetjp_5640_;
}
v_resetjp_5640_:
{
lean_object* v_fst_5643_; lean_object* v___x_5645_; uint8_t v_isShared_5646_; uint8_t v_isSharedCheck_5743_; 
v_fst_5643_ = lean_ctor_get(v_snd_5632_, 0);
v_isSharedCheck_5743_ = !lean_is_exclusive(v_snd_5632_);
if (v_isSharedCheck_5743_ == 0)
{
lean_object* v_unused_5744_; 
v_unused_5744_ = lean_ctor_get(v_snd_5632_, 1);
lean_dec(v_unused_5744_);
v___x_5645_ = v_snd_5632_;
v_isShared_5646_ = v_isSharedCheck_5743_;
goto v_resetjp_5644_;
}
else
{
lean_inc(v_fst_5643_);
lean_dec(v_snd_5632_);
v___x_5645_ = lean_box(0);
v_isShared_5646_ = v_isSharedCheck_5743_;
goto v_resetjp_5644_;
}
v_resetjp_5644_:
{
lean_object* v_fst_5647_; lean_object* v___x_5649_; uint8_t v_isShared_5650_; uint8_t v_isSharedCheck_5741_; 
v_fst_5647_ = lean_ctor_get(v_snd_5633_, 0);
v_isSharedCheck_5741_ = !lean_is_exclusive(v_snd_5633_);
if (v_isSharedCheck_5741_ == 0)
{
lean_object* v_unused_5742_; 
v_unused_5742_ = lean_ctor_get(v_snd_5633_, 1);
lean_dec(v_unused_5742_);
v___x_5649_ = v_snd_5633_;
v_isShared_5650_ = v_isSharedCheck_5741_;
goto v_resetjp_5648_;
}
else
{
lean_inc(v_fst_5647_);
lean_dec(v_snd_5633_);
v___x_5649_ = lean_box(0);
v_isShared_5650_ = v_isSharedCheck_5741_;
goto v_resetjp_5648_;
}
v_resetjp_5648_:
{
lean_object* v_array_5651_; lean_object* v_start_5652_; lean_object* v_stop_5653_; uint8_t v___x_5654_; 
v_array_5651_ = lean_ctor_get(v_snd_5634_, 0);
v_start_5652_ = lean_ctor_get(v_snd_5634_, 1);
v_stop_5653_ = lean_ctor_get(v_snd_5634_, 2);
v___x_5654_ = lean_nat_dec_lt(v_start_5652_, v_stop_5653_);
if (v___x_5654_ == 0)
{
lean_object* v___x_5656_; 
lean_dec(v_a_5623_);
if (v_isShared_5650_ == 0)
{
v___x_5656_ = v___x_5649_;
goto v_reusejp_5655_;
}
else
{
lean_object* v_reuseFailAlloc_5666_; 
v_reuseFailAlloc_5666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5666_, 0, v_fst_5647_);
lean_ctor_set(v_reuseFailAlloc_5666_, 1, v_snd_5634_);
v___x_5656_ = v_reuseFailAlloc_5666_;
goto v_reusejp_5655_;
}
v_reusejp_5655_:
{
lean_object* v___x_5658_; 
if (v_isShared_5646_ == 0)
{
lean_ctor_set(v___x_5645_, 1, v___x_5656_);
v___x_5658_ = v___x_5645_;
goto v_reusejp_5657_;
}
else
{
lean_object* v_reuseFailAlloc_5665_; 
v_reuseFailAlloc_5665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5665_, 0, v_fst_5643_);
lean_ctor_set(v_reuseFailAlloc_5665_, 1, v___x_5656_);
v___x_5658_ = v_reuseFailAlloc_5665_;
goto v_reusejp_5657_;
}
v_reusejp_5657_:
{
lean_object* v___x_5660_; 
if (v_isShared_5642_ == 0)
{
lean_ctor_set(v___x_5641_, 1, v___x_5658_);
v___x_5660_ = v___x_5641_;
goto v_reusejp_5659_;
}
else
{
lean_object* v_reuseFailAlloc_5664_; 
v_reuseFailAlloc_5664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5664_, 0, v_fst_5639_);
lean_ctor_set(v_reuseFailAlloc_5664_, 1, v___x_5658_);
v___x_5660_ = v_reuseFailAlloc_5664_;
goto v_reusejp_5659_;
}
v_reusejp_5659_:
{
lean_object* v___x_5662_; 
if (v_isShared_5638_ == 0)
{
lean_ctor_set(v___x_5637_, 1, v___x_5660_);
v___x_5662_ = v___x_5637_;
goto v_reusejp_5661_;
}
else
{
lean_object* v_reuseFailAlloc_5663_; 
v_reuseFailAlloc_5663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5663_, 0, v_fst_5635_);
lean_ctor_set(v_reuseFailAlloc_5663_, 1, v___x_5660_);
v___x_5662_ = v_reuseFailAlloc_5663_;
goto v_reusejp_5661_;
}
v_reusejp_5661_:
{
return v___x_5662_;
}
}
}
}
}
else
{
lean_object* v___x_5668_; uint8_t v_isShared_5669_; uint8_t v_isSharedCheck_5737_; 
lean_inc(v_stop_5653_);
lean_inc(v_start_5652_);
lean_inc_ref(v_array_5651_);
v_isSharedCheck_5737_ = !lean_is_exclusive(v_snd_5634_);
if (v_isSharedCheck_5737_ == 0)
{
lean_object* v_unused_5738_; lean_object* v_unused_5739_; lean_object* v_unused_5740_; 
v_unused_5738_ = lean_ctor_get(v_snd_5634_, 2);
lean_dec(v_unused_5738_);
v_unused_5739_ = lean_ctor_get(v_snd_5634_, 1);
lean_dec(v_unused_5739_);
v_unused_5740_ = lean_ctor_get(v_snd_5634_, 0);
lean_dec(v_unused_5740_);
v___x_5668_ = v_snd_5634_;
v_isShared_5669_ = v_isSharedCheck_5737_;
goto v_resetjp_5667_;
}
else
{
lean_dec(v_snd_5634_);
v___x_5668_ = lean_box(0);
v_isShared_5669_ = v_isSharedCheck_5737_;
goto v_resetjp_5667_;
}
v_resetjp_5667_:
{
lean_object* v_array_5670_; lean_object* v_start_5671_; lean_object* v_stop_5672_; lean_object* v___x_5673_; lean_object* v___x_5674_; lean_object* v___x_5675_; lean_object* v___x_5677_; 
v_array_5670_ = lean_ctor_get(v_fst_5647_, 0);
v_start_5671_ = lean_ctor_get(v_fst_5647_, 1);
v_stop_5672_ = lean_ctor_get(v_fst_5647_, 2);
v___x_5673_ = lean_array_fget(v_array_5651_, v_start_5652_);
v___x_5674_ = lean_unsigned_to_nat(1u);
v___x_5675_ = lean_nat_add(v_start_5652_, v___x_5674_);
lean_dec(v_start_5652_);
if (v_isShared_5669_ == 0)
{
lean_ctor_set(v___x_5668_, 1, v___x_5675_);
v___x_5677_ = v___x_5668_;
goto v_reusejp_5676_;
}
else
{
lean_object* v_reuseFailAlloc_5736_; 
v_reuseFailAlloc_5736_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5736_, 0, v_array_5651_);
lean_ctor_set(v_reuseFailAlloc_5736_, 1, v___x_5675_);
lean_ctor_set(v_reuseFailAlloc_5736_, 2, v_stop_5653_);
v___x_5677_ = v_reuseFailAlloc_5736_;
goto v_reusejp_5676_;
}
v_reusejp_5676_:
{
uint8_t v___x_5678_; 
v___x_5678_ = lean_nat_dec_lt(v_start_5671_, v_stop_5672_);
if (v___x_5678_ == 0)
{
lean_object* v___x_5680_; 
lean_dec(v___x_5673_);
lean_dec(v_a_5623_);
if (v_isShared_5650_ == 0)
{
lean_ctor_set(v___x_5649_, 1, v___x_5677_);
v___x_5680_ = v___x_5649_;
goto v_reusejp_5679_;
}
else
{
lean_object* v_reuseFailAlloc_5690_; 
v_reuseFailAlloc_5690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5690_, 0, v_fst_5647_);
lean_ctor_set(v_reuseFailAlloc_5690_, 1, v___x_5677_);
v___x_5680_ = v_reuseFailAlloc_5690_;
goto v_reusejp_5679_;
}
v_reusejp_5679_:
{
lean_object* v___x_5682_; 
if (v_isShared_5646_ == 0)
{
lean_ctor_set(v___x_5645_, 1, v___x_5680_);
v___x_5682_ = v___x_5645_;
goto v_reusejp_5681_;
}
else
{
lean_object* v_reuseFailAlloc_5689_; 
v_reuseFailAlloc_5689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5689_, 0, v_fst_5643_);
lean_ctor_set(v_reuseFailAlloc_5689_, 1, v___x_5680_);
v___x_5682_ = v_reuseFailAlloc_5689_;
goto v_reusejp_5681_;
}
v_reusejp_5681_:
{
lean_object* v___x_5684_; 
if (v_isShared_5642_ == 0)
{
lean_ctor_set(v___x_5641_, 1, v___x_5682_);
v___x_5684_ = v___x_5641_;
goto v_reusejp_5683_;
}
else
{
lean_object* v_reuseFailAlloc_5688_; 
v_reuseFailAlloc_5688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5688_, 0, v_fst_5639_);
lean_ctor_set(v_reuseFailAlloc_5688_, 1, v___x_5682_);
v___x_5684_ = v_reuseFailAlloc_5688_;
goto v_reusejp_5683_;
}
v_reusejp_5683_:
{
lean_object* v___x_5686_; 
if (v_isShared_5638_ == 0)
{
lean_ctor_set(v___x_5637_, 1, v___x_5684_);
v___x_5686_ = v___x_5637_;
goto v_reusejp_5685_;
}
else
{
lean_object* v_reuseFailAlloc_5687_; 
v_reuseFailAlloc_5687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5687_, 0, v_fst_5635_);
lean_ctor_set(v_reuseFailAlloc_5687_, 1, v___x_5684_);
v___x_5686_ = v_reuseFailAlloc_5687_;
goto v_reusejp_5685_;
}
v_reusejp_5685_:
{
return v___x_5686_;
}
}
}
}
}
else
{
lean_object* v___x_5692_; uint8_t v_isShared_5693_; uint8_t v_isSharedCheck_5732_; 
lean_inc(v_stop_5672_);
lean_inc(v_start_5671_);
lean_inc_ref(v_array_5670_);
v_isSharedCheck_5732_ = !lean_is_exclusive(v_fst_5647_);
if (v_isSharedCheck_5732_ == 0)
{
lean_object* v_unused_5733_; lean_object* v_unused_5734_; lean_object* v_unused_5735_; 
v_unused_5733_ = lean_ctor_get(v_fst_5647_, 2);
lean_dec(v_unused_5733_);
v_unused_5734_ = lean_ctor_get(v_fst_5647_, 1);
lean_dec(v_unused_5734_);
v_unused_5735_ = lean_ctor_get(v_fst_5647_, 0);
lean_dec(v_unused_5735_);
v___x_5692_ = v_fst_5647_;
v_isShared_5693_ = v_isSharedCheck_5732_;
goto v_resetjp_5691_;
}
else
{
lean_dec(v_fst_5647_);
v___x_5692_ = lean_box(0);
v_isShared_5693_ = v_isSharedCheck_5732_;
goto v_resetjp_5691_;
}
v_resetjp_5691_:
{
lean_object* v___x_5694_; lean_object* v___x_5695_; lean_object* v___x_5697_; 
v___x_5694_ = lean_array_fget(v_array_5670_, v_start_5671_);
v___x_5695_ = lean_nat_add(v_start_5671_, v___x_5674_);
lean_dec(v_start_5671_);
if (v_isShared_5693_ == 0)
{
lean_ctor_set(v___x_5692_, 1, v___x_5695_);
v___x_5697_ = v___x_5692_;
goto v_reusejp_5696_;
}
else
{
lean_object* v_reuseFailAlloc_5731_; 
v_reuseFailAlloc_5731_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5731_, 0, v_array_5670_);
lean_ctor_set(v_reuseFailAlloc_5731_, 1, v___x_5695_);
lean_ctor_set(v_reuseFailAlloc_5731_, 2, v_stop_5672_);
v___x_5697_ = v_reuseFailAlloc_5731_;
goto v_reusejp_5696_;
}
v_reusejp_5696_:
{
uint8_t v___x_5698_; 
v___x_5698_ = lean_unbox(v___x_5694_);
lean_dec(v___x_5694_);
if (v___x_5698_ == 0)
{
lean_object* v___x_5699_; lean_object* v___x_5700_; lean_object* v___x_5701_; lean_object* v___x_5702_; lean_object* v___x_5704_; 
v___x_5699_ = lean_array_get_size(v_fst_5643_);
v___x_5700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5700_, 0, v___x_5699_);
v___x_5701_ = lean_array_push(v_fst_5635_, v___x_5700_);
v___x_5702_ = lean_array_push(v_fst_5643_, v___x_5673_);
if (v_isShared_5650_ == 0)
{
lean_ctor_set(v___x_5649_, 1, v___x_5677_);
lean_ctor_set(v___x_5649_, 0, v___x_5697_);
v___x_5704_ = v___x_5649_;
goto v_reusejp_5703_;
}
else
{
lean_object* v_reuseFailAlloc_5714_; 
v_reuseFailAlloc_5714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5714_, 0, v___x_5697_);
lean_ctor_set(v_reuseFailAlloc_5714_, 1, v___x_5677_);
v___x_5704_ = v_reuseFailAlloc_5714_;
goto v_reusejp_5703_;
}
v_reusejp_5703_:
{
lean_object* v___x_5706_; 
if (v_isShared_5646_ == 0)
{
lean_ctor_set(v___x_5645_, 1, v___x_5704_);
lean_ctor_set(v___x_5645_, 0, v___x_5702_);
v___x_5706_ = v___x_5645_;
goto v_reusejp_5705_;
}
else
{
lean_object* v_reuseFailAlloc_5713_; 
v_reuseFailAlloc_5713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5713_, 0, v___x_5702_);
lean_ctor_set(v_reuseFailAlloc_5713_, 1, v___x_5704_);
v___x_5706_ = v_reuseFailAlloc_5713_;
goto v_reusejp_5705_;
}
v_reusejp_5705_:
{
lean_object* v___x_5708_; 
if (v_isShared_5642_ == 0)
{
lean_ctor_set(v___x_5641_, 1, v___x_5706_);
v___x_5708_ = v___x_5641_;
goto v_reusejp_5707_;
}
else
{
lean_object* v_reuseFailAlloc_5712_; 
v_reuseFailAlloc_5712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5712_, 0, v_fst_5639_);
lean_ctor_set(v_reuseFailAlloc_5712_, 1, v___x_5706_);
v___x_5708_ = v_reuseFailAlloc_5712_;
goto v_reusejp_5707_;
}
v_reusejp_5707_:
{
lean_object* v___x_5710_; 
if (v_isShared_5638_ == 0)
{
lean_ctor_set(v___x_5637_, 1, v___x_5708_);
lean_ctor_set(v___x_5637_, 0, v___x_5701_);
v___x_5710_ = v___x_5637_;
goto v_reusejp_5709_;
}
else
{
lean_object* v_reuseFailAlloc_5711_; 
v_reuseFailAlloc_5711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5711_, 0, v___x_5701_);
lean_ctor_set(v_reuseFailAlloc_5711_, 1, v___x_5708_);
v___x_5710_ = v_reuseFailAlloc_5711_;
goto v_reusejp_5709_;
}
v_reusejp_5709_:
{
v_a_5626_ = v___x_5710_;
goto v___jp_5625_;
}
}
}
}
}
else
{
lean_object* v___x_5715_; lean_object* v___x_5716_; lean_object* v___x_5717_; lean_object* v___x_5718_; lean_object* v___x_5720_; 
v___x_5715_ = lean_box(0);
v___x_5716_ = lean_array_push(v_fst_5635_, v___x_5715_);
v___x_5717_ = l_Lean_Expr_fvarId_x21(v___x_5673_);
lean_dec(v___x_5673_);
v___x_5718_ = lean_array_push(v_fst_5639_, v___x_5717_);
if (v_isShared_5650_ == 0)
{
lean_ctor_set(v___x_5649_, 1, v___x_5677_);
lean_ctor_set(v___x_5649_, 0, v___x_5697_);
v___x_5720_ = v___x_5649_;
goto v_reusejp_5719_;
}
else
{
lean_object* v_reuseFailAlloc_5730_; 
v_reuseFailAlloc_5730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5730_, 0, v___x_5697_);
lean_ctor_set(v_reuseFailAlloc_5730_, 1, v___x_5677_);
v___x_5720_ = v_reuseFailAlloc_5730_;
goto v_reusejp_5719_;
}
v_reusejp_5719_:
{
lean_object* v___x_5722_; 
if (v_isShared_5646_ == 0)
{
lean_ctor_set(v___x_5645_, 1, v___x_5720_);
v___x_5722_ = v___x_5645_;
goto v_reusejp_5721_;
}
else
{
lean_object* v_reuseFailAlloc_5729_; 
v_reuseFailAlloc_5729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5729_, 0, v_fst_5643_);
lean_ctor_set(v_reuseFailAlloc_5729_, 1, v___x_5720_);
v___x_5722_ = v_reuseFailAlloc_5729_;
goto v_reusejp_5721_;
}
v_reusejp_5721_:
{
lean_object* v___x_5724_; 
if (v_isShared_5642_ == 0)
{
lean_ctor_set(v___x_5641_, 1, v___x_5722_);
lean_ctor_set(v___x_5641_, 0, v___x_5718_);
v___x_5724_ = v___x_5641_;
goto v_reusejp_5723_;
}
else
{
lean_object* v_reuseFailAlloc_5728_; 
v_reuseFailAlloc_5728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5728_, 0, v___x_5718_);
lean_ctor_set(v_reuseFailAlloc_5728_, 1, v___x_5722_);
v___x_5724_ = v_reuseFailAlloc_5728_;
goto v_reusejp_5723_;
}
v_reusejp_5723_:
{
lean_object* v___x_5726_; 
if (v_isShared_5638_ == 0)
{
lean_ctor_set(v___x_5637_, 1, v___x_5724_);
lean_ctor_set(v___x_5637_, 0, v___x_5716_);
v___x_5726_ = v___x_5637_;
goto v_reusejp_5725_;
}
else
{
lean_object* v_reuseFailAlloc_5727_; 
v_reuseFailAlloc_5727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5727_, 0, v___x_5716_);
lean_ctor_set(v_reuseFailAlloc_5727_, 1, v___x_5724_);
v___x_5726_ = v_reuseFailAlloc_5727_;
goto v_reusejp_5725_;
}
v_reusejp_5725_:
{
v_a_5626_ = v___x_5726_;
goto v___jp_5625_;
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
v___jp_5625_:
{
lean_object* v___x_5627_; lean_object* v___x_5628_; 
v___x_5627_ = lean_unsigned_to_nat(1u);
v___x_5628_ = lean_nat_add(v_a_5623_, v___x_5627_);
lean_dec(v_a_5623_);
v_a_5623_ = v___x_5628_;
v_b_5624_ = v_a_5626_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg___boxed(lean_object* v_upperBound_5749_, lean_object* v_a_5750_, lean_object* v_b_5751_){
_start:
{
lean_object* v_res_5752_; 
v_res_5752_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg(v_upperBound_5749_, v_a_5750_, v_b_5751_);
lean_dec(v_upperBound_5749_);
return v_res_5752_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_erase_spec__11(lean_object* v_as_5753_, size_t v_i_5754_, size_t v_stop_5755_){
_start:
{
uint8_t v___x_5756_; 
v___x_5756_ = lean_usize_dec_eq(v_i_5754_, v_stop_5755_);
if (v___x_5756_ == 0)
{
lean_object* v___x_5757_; uint8_t v___x_5758_; 
v___x_5757_ = lean_array_uget_borrowed(v_as_5753_, v_i_5754_);
v___x_5758_ = l_Lean_Expr_isFVar(v___x_5757_);
if (v___x_5758_ == 0)
{
uint8_t v___x_5759_; 
v___x_5759_ = 1;
return v___x_5759_;
}
else
{
size_t v___x_5760_; size_t v___x_5761_; 
v___x_5760_ = ((size_t)1ULL);
v___x_5761_ = lean_usize_add(v_i_5754_, v___x_5760_);
v_i_5754_ = v___x_5761_;
goto _start;
}
}
else
{
uint8_t v___x_5763_; 
v___x_5763_ = 0;
return v___x_5763_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_erase_spec__11___boxed(lean_object* v_as_5764_, lean_object* v_i_5765_, lean_object* v_stop_5766_){
_start:
{
size_t v_i_boxed_5767_; size_t v_stop_boxed_5768_; uint8_t v_res_5769_; lean_object* v_r_5770_; 
v_i_boxed_5767_ = lean_unbox_usize(v_i_5765_);
lean_dec(v_i_5765_);
v_stop_boxed_5768_ = lean_unbox_usize(v_stop_5766_);
lean_dec(v_stop_5766_);
v_res_5769_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_erase_spec__11(v_as_5764_, v_i_boxed_5767_, v_stop_boxed_5768_);
lean_dec_ref(v_as_5764_);
v_r_5770_ = lean_box(v_res_5769_);
return v_r_5770_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__1(lean_object* v___x_5771_, size_t v_sz_5772_, size_t v_i_5773_, lean_object* v_bs_5774_){
_start:
{
uint8_t v___x_5775_; 
v___x_5775_ = lean_usize_dec_lt(v_i_5773_, v_sz_5772_);
if (v___x_5775_ == 0)
{
return v_bs_5774_;
}
else
{
lean_object* v_v_5776_; lean_object* v___x_5777_; lean_object* v_bs_x27_5778_; lean_object* v___y_5780_; 
v_v_5776_ = lean_array_uget(v_bs_5774_, v_i_5773_);
v___x_5777_ = lean_unsigned_to_nat(0u);
v_bs_x27_5778_ = lean_array_uset(v_bs_5774_, v_i_5773_, v___x_5777_);
if (lean_obj_tag(v_v_5776_) == 0)
{
v___y_5780_ = v_v_5776_;
goto v___jp_5779_;
}
else
{
lean_object* v_val_5785_; lean_object* v___x_5786_; lean_object* v___x_5787_; 
v_val_5785_ = lean_ctor_get(v_v_5776_, 0);
lean_inc(v_val_5785_);
lean_dec_ref_known(v_v_5776_, 1);
v___x_5786_ = lean_box(0);
v___x_5787_ = lean_array_get_borrowed(v___x_5786_, v___x_5771_, v_val_5785_);
lean_dec(v_val_5785_);
lean_inc(v___x_5787_);
v___y_5780_ = v___x_5787_;
goto v___jp_5779_;
}
v___jp_5779_:
{
size_t v___x_5781_; size_t v___x_5782_; lean_object* v___x_5783_; 
v___x_5781_ = ((size_t)1ULL);
v___x_5782_ = lean_usize_add(v_i_5773_, v___x_5781_);
v___x_5783_ = lean_array_uset(v_bs_x27_5778_, v_i_5773_, v___y_5780_);
v_i_5773_ = v___x_5782_;
v_bs_5774_ = v___x_5783_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__1___boxed(lean_object* v___x_5788_, lean_object* v_sz_5789_, lean_object* v_i_5790_, lean_object* v_bs_5791_){
_start:
{
size_t v_sz_boxed_5792_; size_t v_i_boxed_5793_; lean_object* v_res_5794_; 
v_sz_boxed_5792_ = lean_unbox_usize(v_sz_5789_);
lean_dec(v_sz_5789_);
v_i_boxed_5793_ = lean_unbox_usize(v_i_5790_);
lean_dec(v_i_5790_);
v_res_5794_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__1(v___x_5788_, v_sz_boxed_5792_, v_i_boxed_5793_, v_bs_5791_);
lean_dec_ref(v___x_5788_);
return v_res_5794_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__2(lean_object* v___x_5795_, size_t v_sz_5796_, size_t v_i_5797_, lean_object* v_bs_5798_){
_start:
{
uint8_t v___x_5799_; 
v___x_5799_ = lean_usize_dec_lt(v_i_5797_, v_sz_5796_);
if (v___x_5799_ == 0)
{
return v_bs_5798_;
}
else
{
lean_object* v_v_5800_; lean_object* v___x_5801_; lean_object* v_bs_x27_5802_; size_t v_sz_5803_; size_t v___x_5804_; lean_object* v___x_5805_; size_t v___x_5806_; size_t v___x_5807_; lean_object* v___x_5808_; 
v_v_5800_ = lean_array_uget(v_bs_5798_, v_i_5797_);
v___x_5801_ = lean_unsigned_to_nat(0u);
v_bs_x27_5802_ = lean_array_uset(v_bs_5798_, v_i_5797_, v___x_5801_);
v_sz_5803_ = lean_array_size(v_v_5800_);
v___x_5804_ = ((size_t)0ULL);
v___x_5805_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__1(v___x_5795_, v_sz_5803_, v___x_5804_, v_v_5800_);
v___x_5806_ = ((size_t)1ULL);
v___x_5807_ = lean_usize_add(v_i_5797_, v___x_5806_);
v___x_5808_ = lean_array_uset(v_bs_x27_5802_, v_i_5797_, v___x_5805_);
v_i_5797_ = v___x_5807_;
v_bs_5798_ = v___x_5808_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__2___boxed(lean_object* v___x_5810_, lean_object* v_sz_5811_, lean_object* v_i_5812_, lean_object* v_bs_5813_){
_start:
{
size_t v_sz_boxed_5814_; size_t v_i_boxed_5815_; lean_object* v_res_5816_; 
v_sz_boxed_5814_ = lean_unbox_usize(v_sz_5811_);
lean_dec(v_sz_5811_);
v_i_boxed_5815_ = lean_unbox_usize(v_i_5812_);
lean_dec(v_i_5812_);
v_res_5816_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__2(v___x_5810_, v_sz_boxed_5814_, v_i_boxed_5815_, v_bs_5813_);
lean_dec_ref(v___x_5810_);
return v_res_5816_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__2(void){
_start:
{
lean_object* v___x_5819_; lean_object* v___x_5820_; lean_object* v___x_5821_; lean_object* v___x_5822_; lean_object* v___x_5823_; lean_object* v___x_5824_; 
v___x_5819_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__1));
v___x_5820_ = lean_unsigned_to_nat(6u);
v___x_5821_ = lean_unsigned_to_nat(463u);
v___x_5822_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__0));
v___x_5823_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5824_ = l_mkPanicMessageWithDecl(v___x_5823_, v___x_5822_, v___x_5821_, v___x_5820_, v___x_5819_);
return v___x_5824_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4(lean_object* v___x_5825_, lean_object* v___x_5826_, lean_object* v___x_5827_, lean_object* v_as_5828_, size_t v_sz_5829_, size_t v_i_5830_, lean_object* v_b_5831_){
_start:
{
lean_object* v_a_5833_; uint8_t v___x_5837_; 
v___x_5837_ = lean_usize_dec_lt(v_i_5830_, v_sz_5829_);
if (v___x_5837_ == 0)
{
return v_b_5831_;
}
else
{
lean_object* v_a_5838_; lean_object* v___x_5839_; uint8_t v___x_5840_; 
v_a_5838_ = lean_array_uget_borrowed(v_as_5828_, v_i_5830_);
v___x_5839_ = lean_array_get_size(v___x_5825_);
v___x_5840_ = lean_nat_dec_lt(v_a_5838_, v___x_5839_);
if (v___x_5840_ == 0)
{
lean_object* v___x_5841_; lean_object* v___x_5842_; 
lean_dec_ref(v_b_5831_);
v___x_5841_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__2);
v___x_5842_ = l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__3(v___x_5841_);
if (lean_obj_tag(v___x_5842_) == 0)
{
lean_object* v_a_5843_; 
v_a_5843_ = lean_ctor_get(v___x_5842_, 0);
lean_inc(v_a_5843_);
lean_dec_ref_known(v___x_5842_, 1);
return v_a_5843_;
}
else
{
lean_object* v_a_5844_; 
v_a_5844_ = lean_ctor_get(v___x_5842_, 0);
lean_inc(v_a_5844_);
lean_dec_ref_known(v___x_5842_, 1);
v_a_5833_ = v_a_5844_;
goto v___jp_5832_;
}
}
else
{
lean_object* v___x_5845_; lean_object* v___x_5846_; 
v___x_5845_ = lean_box(0);
v___x_5846_ = lean_array_get_borrowed(v___x_5845_, v___x_5825_, v_a_5838_);
if (lean_obj_tag(v___x_5846_) == 1)
{
lean_object* v_val_5847_; uint8_t v_changed_5848_; lean_object* v___x_5849_; lean_object* v___x_5850_; 
v_val_5847_ = lean_ctor_get(v___x_5846_, 0);
v_changed_5848_ = lean_nat_dec_eq(v___x_5826_, v___x_5827_);
v___x_5849_ = lean_box(v_changed_5848_);
v___x_5850_ = lean_array_set(v_b_5831_, v_val_5847_, v___x_5849_);
v_a_5833_ = v___x_5850_;
goto v___jp_5832_;
}
else
{
v_a_5833_ = v_b_5831_;
goto v___jp_5832_;
}
}
}
v___jp_5832_:
{
size_t v___x_5834_; size_t v___x_5835_; 
v___x_5834_ = ((size_t)1ULL);
v___x_5835_ = lean_usize_add(v_i_5830_, v___x_5834_);
v_i_5830_ = v___x_5835_;
v_b_5831_ = v_a_5833_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___boxed(lean_object* v___x_5851_, lean_object* v___x_5852_, lean_object* v___x_5853_, lean_object* v_as_5854_, lean_object* v_sz_5855_, lean_object* v_i_5856_, lean_object* v_b_5857_){
_start:
{
size_t v_sz_boxed_5858_; size_t v_i_boxed_5859_; lean_object* v_res_5860_; 
v_sz_boxed_5858_ = lean_unbox_usize(v_sz_5855_);
lean_dec(v_sz_5855_);
v_i_boxed_5859_ = lean_unbox_usize(v_i_5856_);
lean_dec(v_i_5856_);
v_res_5860_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4(v___x_5851_, v___x_5852_, v___x_5853_, v_as_5854_, v_sz_boxed_5858_, v_i_boxed_5859_, v_b_5857_);
lean_dec_ref(v_as_5854_);
lean_dec(v___x_5853_);
lean_dec(v___x_5852_);
lean_dec_ref(v___x_5851_);
return v_res_5860_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg(lean_object* v_upperBound_5861_, lean_object* v___x_5862_, lean_object* v___x_5863_, lean_object* v_a_5864_, lean_object* v_b_5865_){
_start:
{
uint8_t v___x_5866_; 
v___x_5866_ = lean_nat_dec_lt(v_a_5864_, v_upperBound_5861_);
if (v___x_5866_ == 0)
{
lean_dec(v_a_5864_);
return v_b_5865_;
}
else
{
lean_object* v_snd_5867_; lean_object* v_snd_5868_; lean_object* v_fst_5869_; lean_object* v___x_5871_; uint8_t v_isShared_5872_; uint8_t v_isSharedCheck_5935_; 
v_snd_5867_ = lean_ctor_get(v_b_5865_, 1);
lean_inc(v_snd_5867_);
v_snd_5868_ = lean_ctor_get(v_snd_5867_, 1);
lean_inc(v_snd_5868_);
v_fst_5869_ = lean_ctor_get(v_b_5865_, 0);
v_isSharedCheck_5935_ = !lean_is_exclusive(v_b_5865_);
if (v_isSharedCheck_5935_ == 0)
{
lean_object* v_unused_5936_; 
v_unused_5936_ = lean_ctor_get(v_b_5865_, 1);
lean_dec(v_unused_5936_);
v___x_5871_ = v_b_5865_;
v_isShared_5872_ = v_isSharedCheck_5935_;
goto v_resetjp_5870_;
}
else
{
lean_inc(v_fst_5869_);
lean_dec(v_b_5865_);
v___x_5871_ = lean_box(0);
v_isShared_5872_ = v_isSharedCheck_5935_;
goto v_resetjp_5870_;
}
v_resetjp_5870_:
{
lean_object* v_fst_5873_; lean_object* v___x_5875_; uint8_t v_isShared_5876_; uint8_t v_isSharedCheck_5933_; 
v_fst_5873_ = lean_ctor_get(v_snd_5867_, 0);
v_isSharedCheck_5933_ = !lean_is_exclusive(v_snd_5867_);
if (v_isSharedCheck_5933_ == 0)
{
lean_object* v_unused_5934_; 
v_unused_5934_ = lean_ctor_get(v_snd_5867_, 1);
lean_dec(v_unused_5934_);
v___x_5875_ = v_snd_5867_;
v_isShared_5876_ = v_isSharedCheck_5933_;
goto v_resetjp_5874_;
}
else
{
lean_inc(v_fst_5873_);
lean_dec(v_snd_5867_);
v___x_5875_ = lean_box(0);
v_isShared_5876_ = v_isSharedCheck_5933_;
goto v_resetjp_5874_;
}
v_resetjp_5874_:
{
lean_object* v_array_5877_; lean_object* v_start_5878_; lean_object* v_stop_5879_; uint8_t v___x_5880_; 
v_array_5877_ = lean_ctor_get(v_snd_5868_, 0);
v_start_5878_ = lean_ctor_get(v_snd_5868_, 1);
v_stop_5879_ = lean_ctor_get(v_snd_5868_, 2);
v___x_5880_ = lean_nat_dec_lt(v_start_5878_, v_stop_5879_);
if (v___x_5880_ == 0)
{
lean_object* v___x_5882_; 
lean_dec(v_a_5864_);
if (v_isShared_5876_ == 0)
{
v___x_5882_ = v___x_5875_;
goto v_reusejp_5881_;
}
else
{
lean_object* v_reuseFailAlloc_5886_; 
v_reuseFailAlloc_5886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5886_, 0, v_fst_5873_);
lean_ctor_set(v_reuseFailAlloc_5886_, 1, v_snd_5868_);
v___x_5882_ = v_reuseFailAlloc_5886_;
goto v_reusejp_5881_;
}
v_reusejp_5881_:
{
lean_object* v___x_5884_; 
if (v_isShared_5872_ == 0)
{
lean_ctor_set(v___x_5871_, 1, v___x_5882_);
v___x_5884_ = v___x_5871_;
goto v_reusejp_5883_;
}
else
{
lean_object* v_reuseFailAlloc_5885_; 
v_reuseFailAlloc_5885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5885_, 0, v_fst_5869_);
lean_ctor_set(v_reuseFailAlloc_5885_, 1, v___x_5882_);
v___x_5884_ = v_reuseFailAlloc_5885_;
goto v_reusejp_5883_;
}
v_reusejp_5883_:
{
return v___x_5884_;
}
}
}
else
{
lean_object* v___x_5888_; uint8_t v_isShared_5889_; uint8_t v_isSharedCheck_5929_; 
lean_inc(v_stop_5879_);
lean_inc(v_start_5878_);
lean_inc_ref(v_array_5877_);
v_isSharedCheck_5929_ = !lean_is_exclusive(v_snd_5868_);
if (v_isSharedCheck_5929_ == 0)
{
lean_object* v_unused_5930_; lean_object* v_unused_5931_; lean_object* v_unused_5932_; 
v_unused_5930_ = lean_ctor_get(v_snd_5868_, 2);
lean_dec(v_unused_5930_);
v_unused_5931_ = lean_ctor_get(v_snd_5868_, 1);
lean_dec(v_unused_5931_);
v_unused_5932_ = lean_ctor_get(v_snd_5868_, 0);
lean_dec(v_unused_5932_);
v___x_5888_ = v_snd_5868_;
v_isShared_5889_ = v_isSharedCheck_5929_;
goto v_resetjp_5887_;
}
else
{
lean_dec(v_snd_5868_);
v___x_5888_ = lean_box(0);
v_isShared_5889_ = v_isSharedCheck_5929_;
goto v_resetjp_5887_;
}
v_resetjp_5887_:
{
lean_object* v_array_5890_; lean_object* v_start_5891_; lean_object* v_stop_5892_; lean_object* v___x_5893_; lean_object* v___x_5894_; lean_object* v___x_5895_; lean_object* v___x_5897_; 
v_array_5890_ = lean_ctor_get(v_fst_5873_, 0);
v_start_5891_ = lean_ctor_get(v_fst_5873_, 1);
v_stop_5892_ = lean_ctor_get(v_fst_5873_, 2);
v___x_5893_ = lean_array_fget(v_array_5877_, v_start_5878_);
v___x_5894_ = lean_unsigned_to_nat(1u);
v___x_5895_ = lean_nat_add(v_start_5878_, v___x_5894_);
lean_dec(v_start_5878_);
if (v_isShared_5889_ == 0)
{
lean_ctor_set(v___x_5888_, 1, v___x_5895_);
v___x_5897_ = v___x_5888_;
goto v_reusejp_5896_;
}
else
{
lean_object* v_reuseFailAlloc_5928_; 
v_reuseFailAlloc_5928_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5928_, 0, v_array_5877_);
lean_ctor_set(v_reuseFailAlloc_5928_, 1, v___x_5895_);
lean_ctor_set(v_reuseFailAlloc_5928_, 2, v_stop_5879_);
v___x_5897_ = v_reuseFailAlloc_5928_;
goto v_reusejp_5896_;
}
v_reusejp_5896_:
{
uint8_t v___x_5898_; 
v___x_5898_ = lean_nat_dec_lt(v_start_5891_, v_stop_5892_);
if (v___x_5898_ == 0)
{
lean_object* v___x_5900_; 
lean_dec(v___x_5893_);
lean_dec(v_a_5864_);
if (v_isShared_5876_ == 0)
{
lean_ctor_set(v___x_5875_, 1, v___x_5897_);
v___x_5900_ = v___x_5875_;
goto v_reusejp_5899_;
}
else
{
lean_object* v_reuseFailAlloc_5904_; 
v_reuseFailAlloc_5904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5904_, 0, v_fst_5873_);
lean_ctor_set(v_reuseFailAlloc_5904_, 1, v___x_5897_);
v___x_5900_ = v_reuseFailAlloc_5904_;
goto v_reusejp_5899_;
}
v_reusejp_5899_:
{
lean_object* v___x_5902_; 
if (v_isShared_5872_ == 0)
{
lean_ctor_set(v___x_5871_, 1, v___x_5900_);
v___x_5902_ = v___x_5871_;
goto v_reusejp_5901_;
}
else
{
lean_object* v_reuseFailAlloc_5903_; 
v_reuseFailAlloc_5903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5903_, 0, v_fst_5869_);
lean_ctor_set(v_reuseFailAlloc_5903_, 1, v___x_5900_);
v___x_5902_ = v_reuseFailAlloc_5903_;
goto v_reusejp_5901_;
}
v_reusejp_5901_:
{
return v___x_5902_;
}
}
}
else
{
lean_object* v___x_5906_; uint8_t v_isShared_5907_; uint8_t v_isSharedCheck_5924_; 
lean_inc(v_stop_5892_);
lean_inc(v_start_5891_);
lean_inc_ref(v_array_5890_);
v_isSharedCheck_5924_ = !lean_is_exclusive(v_fst_5873_);
if (v_isSharedCheck_5924_ == 0)
{
lean_object* v_unused_5925_; lean_object* v_unused_5926_; lean_object* v_unused_5927_; 
v_unused_5925_ = lean_ctor_get(v_fst_5873_, 2);
lean_dec(v_unused_5925_);
v_unused_5926_ = lean_ctor_get(v_fst_5873_, 1);
lean_dec(v_unused_5926_);
v_unused_5927_ = lean_ctor_get(v_fst_5873_, 0);
lean_dec(v_unused_5927_);
v___x_5906_ = v_fst_5873_;
v_isShared_5907_ = v_isSharedCheck_5924_;
goto v_resetjp_5905_;
}
else
{
lean_dec(v_fst_5873_);
v___x_5906_ = lean_box(0);
v_isShared_5907_ = v_isSharedCheck_5924_;
goto v_resetjp_5905_;
}
v_resetjp_5905_:
{
lean_object* v___x_5908_; lean_object* v___x_5909_; lean_object* v___x_5911_; 
v___x_5908_ = lean_array_fget(v_array_5890_, v_start_5891_);
v___x_5909_ = lean_nat_add(v_start_5891_, v___x_5894_);
lean_dec(v_start_5891_);
if (v_isShared_5907_ == 0)
{
lean_ctor_set(v___x_5906_, 1, v___x_5909_);
v___x_5911_ = v___x_5906_;
goto v_reusejp_5910_;
}
else
{
lean_object* v_reuseFailAlloc_5923_; 
v_reuseFailAlloc_5923_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5923_, 0, v_array_5890_);
lean_ctor_set(v_reuseFailAlloc_5923_, 1, v___x_5909_);
lean_ctor_set(v_reuseFailAlloc_5923_, 2, v_stop_5892_);
v___x_5911_ = v_reuseFailAlloc_5923_;
goto v_reusejp_5910_;
}
v_reusejp_5910_:
{
size_t v_sz_5912_; size_t v___x_5913_; lean_object* v___x_5914_; lean_object* v___x_5916_; 
v_sz_5912_ = lean_array_size(v___x_5908_);
v___x_5913_ = ((size_t)0ULL);
v___x_5914_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4(v___x_5893_, v___x_5862_, v___x_5863_, v___x_5908_, v_sz_5912_, v___x_5913_, v_fst_5869_);
lean_dec(v___x_5908_);
lean_dec(v___x_5893_);
if (v_isShared_5876_ == 0)
{
lean_ctor_set(v___x_5875_, 1, v___x_5897_);
lean_ctor_set(v___x_5875_, 0, v___x_5911_);
v___x_5916_ = v___x_5875_;
goto v_reusejp_5915_;
}
else
{
lean_object* v_reuseFailAlloc_5922_; 
v_reuseFailAlloc_5922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5922_, 0, v___x_5911_);
lean_ctor_set(v_reuseFailAlloc_5922_, 1, v___x_5897_);
v___x_5916_ = v_reuseFailAlloc_5922_;
goto v_reusejp_5915_;
}
v_reusejp_5915_:
{
lean_object* v___x_5918_; 
if (v_isShared_5872_ == 0)
{
lean_ctor_set(v___x_5871_, 1, v___x_5916_);
lean_ctor_set(v___x_5871_, 0, v___x_5914_);
v___x_5918_ = v___x_5871_;
goto v_reusejp_5917_;
}
else
{
lean_object* v_reuseFailAlloc_5921_; 
v_reuseFailAlloc_5921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5921_, 0, v___x_5914_);
lean_ctor_set(v_reuseFailAlloc_5921_, 1, v___x_5916_);
v___x_5918_ = v_reuseFailAlloc_5921_;
goto v_reusejp_5917_;
}
v_reusejp_5917_:
{
lean_object* v___x_5919_; 
v___x_5919_ = lean_nat_add(v_a_5864_, v___x_5894_);
lean_dec(v_a_5864_);
v_a_5864_ = v___x_5919_;
v_b_5865_ = v___x_5918_;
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg___boxed(lean_object* v_upperBound_5937_, lean_object* v___x_5938_, lean_object* v___x_5939_, lean_object* v_a_5940_, lean_object* v_b_5941_){
_start:
{
lean_object* v_res_5942_; 
v_res_5942_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg(v_upperBound_5937_, v___x_5938_, v___x_5939_, v_a_5940_, v_b_5941_);
lean_dec(v___x_5939_);
lean_dec(v___x_5938_);
lean_dec(v_upperBound_5937_);
return v_res_5942_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerms_erase___closed__1(void){
_start:
{
lean_object* v___x_5944_; lean_object* v___x_5945_; lean_object* v___x_5946_; lean_object* v___x_5947_; lean_object* v___x_5948_; lean_object* v___x_5949_; 
v___x_5944_ = ((lean_object*)(l_Lean_Elab_FixedParamPerms_erase___closed__0));
v___x_5945_ = lean_unsigned_to_nat(2u);
v___x_5946_ = lean_unsigned_to_nat(457u);
v___x_5947_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__0));
v___x_5948_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5949_ = l_mkPanicMessageWithDecl(v___x_5948_, v___x_5947_, v___x_5946_, v___x_5945_, v___x_5944_);
return v___x_5949_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerms_erase___closed__3(void){
_start:
{
lean_object* v___x_5951_; lean_object* v___x_5952_; lean_object* v___x_5953_; lean_object* v___x_5954_; lean_object* v___x_5955_; lean_object* v___x_5956_; 
v___x_5951_ = ((lean_object*)(l_Lean_Elab_FixedParamPerms_erase___closed__2));
v___x_5952_ = lean_unsigned_to_nat(2u);
v___x_5953_ = lean_unsigned_to_nat(458u);
v___x_5954_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__0));
v___x_5955_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5956_ = l_mkPanicMessageWithDecl(v___x_5955_, v___x_5954_, v___x_5953_, v___x_5952_, v___x_5951_);
return v___x_5956_;
}
}
static lean_object* _init_l_Lean_Elab_FixedParamPerms_erase___closed__5(void){
_start:
{
lean_object* v___x_5958_; lean_object* v___x_5959_; lean_object* v___x_5960_; lean_object* v___x_5961_; lean_object* v___x_5962_; lean_object* v___x_5963_; 
v___x_5958_ = ((lean_object*)(l_Lean_Elab_FixedParamPerms_erase___closed__4));
v___x_5959_ = lean_unsigned_to_nat(2u);
v___x_5960_ = lean_unsigned_to_nat(456u);
v___x_5961_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_FixedParamPerms_erase_spec__4___closed__0));
v___x_5962_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__8___redArg___lam__2___closed__0));
v___x_5963_ = l_mkPanicMessageWithDecl(v___x_5962_, v___x_5961_, v___x_5960_, v___x_5959_, v___x_5958_);
return v___x_5963_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerms_erase(lean_object* v_fixedParamPerms_5964_, lean_object* v_xs_5965_, lean_object* v_toErase_5966_){
_start:
{
lean_object* v___x_5967_; lean_object* v___x_5968_; uint8_t v___x_6052_; 
v___x_5967_ = lean_unsigned_to_nat(0u);
v___x_5968_ = lean_array_get_size(v_xs_5965_);
v___x_6052_ = lean_nat_dec_lt(v___x_5967_, v___x_5968_);
if (v___x_6052_ == 0)
{
goto v___jp_5969_;
}
else
{
if (v___x_6052_ == 0)
{
goto v___jp_5969_;
}
else
{
size_t v___x_6053_; size_t v___x_6054_; uint8_t v___x_6055_; 
v___x_6053_ = ((size_t)0ULL);
v___x_6054_ = lean_usize_of_nat(v___x_5968_);
v___x_6055_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_FixedParamPerms_erase_spec__11(v_xs_5965_, v___x_6053_, v___x_6054_);
if (v___x_6055_ == 0)
{
goto v___jp_5969_;
}
else
{
lean_object* v___x_6056_; lean_object* v___x_6057_; 
lean_dec_ref(v_toErase_5966_);
lean_dec_ref(v_xs_5965_);
lean_dec_ref(v_fixedParamPerms_5964_);
v___x_6056_ = lean_obj_once(&l_Lean_Elab_FixedParamPerms_erase___closed__5, &l_Lean_Elab_FixedParamPerms_erase___closed__5_once, _init_l_Lean_Elab_FixedParamPerms_erase___closed__5);
v___x_6057_ = l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0(v___x_6056_);
return v___x_6057_;
}
}
}
v___jp_5969_:
{
lean_object* v_numFixed_5970_; lean_object* v_perms_5971_; lean_object* v_revDeps_5972_; uint8_t v___x_5973_; 
v_numFixed_5970_ = lean_ctor_get(v_fixedParamPerms_5964_, 0);
v_perms_5971_ = lean_ctor_get(v_fixedParamPerms_5964_, 1);
lean_inc_ref(v_perms_5971_);
v_revDeps_5972_ = lean_ctor_get(v_fixedParamPerms_5964_, 2);
lean_inc_ref(v_revDeps_5972_);
v___x_5973_ = lean_nat_dec_eq(v_numFixed_5970_, v___x_5968_);
if (v___x_5973_ == 0)
{
lean_object* v___x_5974_; lean_object* v___x_5975_; 
lean_dec_ref(v_revDeps_5972_);
lean_dec_ref(v_perms_5971_);
lean_dec_ref(v_toErase_5966_);
lean_dec_ref(v_xs_5965_);
lean_dec_ref(v_fixedParamPerms_5964_);
v___x_5974_ = lean_obj_once(&l_Lean_Elab_FixedParamPerms_erase___closed__1, &l_Lean_Elab_FixedParamPerms_erase___closed__1_once, _init_l_Lean_Elab_FixedParamPerms_erase___closed__1);
v___x_5975_ = l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0(v___x_5974_);
return v___x_5975_;
}
else
{
lean_object* v___x_5976_; lean_object* v___x_5977_; uint8_t v_changed_5978_; 
v___x_5976_ = lean_array_get_size(v_toErase_5966_);
v___x_5977_ = lean_array_get_size(v_perms_5971_);
v_changed_5978_ = lean_nat_dec_eq(v___x_5976_, v___x_5977_);
if (v_changed_5978_ == 0)
{
lean_object* v___x_5979_; lean_object* v___x_5980_; 
lean_dec_ref(v_revDeps_5972_);
lean_dec_ref(v_perms_5971_);
lean_dec_ref(v_toErase_5966_);
lean_dec_ref(v_xs_5965_);
lean_dec_ref(v_fixedParamPerms_5964_);
v___x_5979_ = lean_obj_once(&l_Lean_Elab_FixedParamPerms_erase___closed__3, &l_Lean_Elab_FixedParamPerms_erase___closed__3_once, _init_l_Lean_Elab_FixedParamPerms_erase___closed__3);
v___x_5980_ = l_panic___at___00Lean_Elab_FixedParamPerms_erase_spec__0(v___x_5979_);
return v___x_5980_;
}
else
{
uint8_t v_changed_5981_; lean_object* v___x_5982_; lean_object* v_mask_5983_; lean_object* v___x_5984_; lean_object* v___x_5985_; lean_object* v___x_5986_; lean_object* v___x_5987_; lean_object* v___x_5988_; lean_object* v_fst_5989_; lean_object* v___x_5991_; uint8_t v_isShared_5992_; uint8_t v_isSharedCheck_6050_; 
v_changed_5981_ = 0;
v___x_5982_ = lean_box(v_changed_5981_);
lean_inc(v_numFixed_5970_);
v_mask_5983_ = lean_mk_array(v_numFixed_5970_, v___x_5982_);
v___x_5984_ = l_Array_toSubarray___redArg(v_toErase_5966_, v___x_5967_, v___x_5976_);
lean_inc_ref(v_perms_5971_);
v___x_5985_ = l_Array_toSubarray___redArg(v_perms_5971_, v___x_5967_, v___x_5977_);
v___x_5986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5986_, 0, v___x_5984_);
lean_ctor_set(v___x_5986_, 1, v___x_5985_);
v___x_5987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5987_, 0, v_mask_5983_);
lean_ctor_set(v___x_5987_, 1, v___x_5986_);
v___x_5988_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg(v___x_5976_, v___x_5976_, v___x_5977_, v___x_5967_, v___x_5987_);
v_fst_5989_ = lean_ctor_get(v___x_5988_, 0);
v_isSharedCheck_6050_ = !lean_is_exclusive(v___x_5988_);
if (v_isSharedCheck_6050_ == 0)
{
lean_object* v_unused_6051_; 
v_unused_6051_ = lean_ctor_get(v___x_5988_, 1);
lean_dec(v_unused_6051_);
v___x_5991_ = v___x_5988_;
v_isShared_5992_ = v_isSharedCheck_6050_;
goto v_resetjp_5990_;
}
else
{
lean_inc(v_fst_5989_);
lean_dec(v___x_5988_);
v___x_5991_ = lean_box(0);
v_isShared_5992_ = v_isSharedCheck_6050_;
goto v_resetjp_5990_;
}
v_resetjp_5990_:
{
lean_object* v___x_5993_; lean_object* v___x_5995_; 
v___x_5993_ = lean_box(v_changed_5978_);
if (v_isShared_5992_ == 0)
{
lean_ctor_set(v___x_5991_, 1, v___x_5993_);
v___x_5995_ = v___x_5991_;
goto v_reusejp_5994_;
}
else
{
lean_object* v_reuseFailAlloc_6049_; 
v_reuseFailAlloc_6049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6049_, 0, v_fst_5989_);
lean_ctor_set(v_reuseFailAlloc_6049_, 1, v___x_5993_);
v___x_5995_ = v_reuseFailAlloc_6049_;
goto v_reusejp_5994_;
}
v_reusejp_5994_:
{
lean_object* v___x_5996_; lean_object* v___x_5998_; uint8_t v_isShared_5999_; uint8_t v_isSharedCheck_6045_; 
v___x_5996_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg(v___x_5977_, v_perms_5971_, v___x_5976_, v_fixedParamPerms_5964_, v___x_5995_);
v_isSharedCheck_6045_ = !lean_is_exclusive(v_fixedParamPerms_5964_);
if (v_isSharedCheck_6045_ == 0)
{
lean_object* v_unused_6046_; lean_object* v_unused_6047_; lean_object* v_unused_6048_; 
v_unused_6046_ = lean_ctor_get(v_fixedParamPerms_5964_, 2);
lean_dec(v_unused_6046_);
v_unused_6047_ = lean_ctor_get(v_fixedParamPerms_5964_, 1);
lean_dec(v_unused_6047_);
v_unused_6048_ = lean_ctor_get(v_fixedParamPerms_5964_, 0);
lean_dec(v_unused_6048_);
v___x_5998_ = v_fixedParamPerms_5964_;
v_isShared_5999_ = v_isSharedCheck_6045_;
goto v_resetjp_5997_;
}
else
{
lean_dec(v_fixedParamPerms_5964_);
v___x_5998_ = lean_box(0);
v_isShared_5999_ = v_isSharedCheck_6045_;
goto v_resetjp_5997_;
}
v_resetjp_5997_:
{
lean_object* v_fst_6000_; lean_object* v___x_6002_; uint8_t v_isShared_6003_; uint8_t v_isSharedCheck_6043_; 
v_fst_6000_ = lean_ctor_get(v___x_5996_, 0);
v_isSharedCheck_6043_ = !lean_is_exclusive(v___x_5996_);
if (v_isSharedCheck_6043_ == 0)
{
lean_object* v_unused_6044_; 
v_unused_6044_ = lean_ctor_get(v___x_5996_, 1);
lean_dec(v_unused_6044_);
v___x_6002_ = v___x_5996_;
v_isShared_6003_ = v_isSharedCheck_6043_;
goto v_resetjp_6001_;
}
else
{
lean_inc(v_fst_6000_);
lean_dec(v___x_5996_);
v___x_6002_ = lean_box(0);
v_isShared_6003_ = v_isSharedCheck_6043_;
goto v_resetjp_6001_;
}
v_resetjp_6001_:
{
lean_object* v___x_6004_; lean_object* v___x_6005_; lean_object* v___x_6006_; lean_object* v___x_6007_; lean_object* v___x_6009_; 
v___x_6004_ = lean_array_get_size(v_fst_6000_);
v___x_6005_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamPerms_spec__4___redArg___closed__0));
v___x_6006_ = l_Array_toSubarray___redArg(v_fst_6000_, v___x_5967_, v___x_6004_);
v___x_6007_ = l_Array_toSubarray___redArg(v_xs_5965_, v___x_5967_, v___x_5968_);
if (v_isShared_6003_ == 0)
{
lean_ctor_set(v___x_6002_, 1, v___x_6007_);
lean_ctor_set(v___x_6002_, 0, v___x_6006_);
v___x_6009_ = v___x_6002_;
goto v_reusejp_6008_;
}
else
{
lean_object* v_reuseFailAlloc_6042_; 
v_reuseFailAlloc_6042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6042_, 0, v___x_6006_);
lean_ctor_set(v_reuseFailAlloc_6042_, 1, v___x_6007_);
v___x_6009_ = v_reuseFailAlloc_6042_;
goto v_reusejp_6008_;
}
v_reusejp_6008_:
{
lean_object* v___x_6010_; lean_object* v___x_6011_; lean_object* v___x_6012_; lean_object* v___x_6013_; lean_object* v_snd_6014_; lean_object* v_snd_6015_; lean_object* v_fst_6016_; lean_object* v_fst_6017_; lean_object* v___x_6019_; uint8_t v_isShared_6020_; uint8_t v_isSharedCheck_6040_; 
v___x_6010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6010_, 0, v___x_6005_);
lean_ctor_set(v___x_6010_, 1, v___x_6009_);
v___x_6011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6011_, 0, v___x_6005_);
lean_ctor_set(v___x_6011_, 1, v___x_6010_);
v___x_6012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6012_, 0, v___x_6005_);
lean_ctor_set(v___x_6012_, 1, v___x_6011_);
v___x_6013_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg(v___x_6004_, v___x_5967_, v___x_6012_);
v_snd_6014_ = lean_ctor_get(v___x_6013_, 1);
lean_inc(v_snd_6014_);
v_snd_6015_ = lean_ctor_get(v_snd_6014_, 1);
lean_inc(v_snd_6015_);
v_fst_6016_ = lean_ctor_get(v___x_6013_, 0);
lean_inc(v_fst_6016_);
lean_dec_ref(v___x_6013_);
v_fst_6017_ = lean_ctor_get(v_snd_6014_, 0);
v_isSharedCheck_6040_ = !lean_is_exclusive(v_snd_6014_);
if (v_isSharedCheck_6040_ == 0)
{
lean_object* v_unused_6041_; 
v_unused_6041_ = lean_ctor_get(v_snd_6014_, 1);
lean_dec(v_unused_6041_);
v___x_6019_ = v_snd_6014_;
v_isShared_6020_ = v_isSharedCheck_6040_;
goto v_resetjp_6018_;
}
else
{
lean_inc(v_fst_6017_);
lean_dec(v_snd_6014_);
v___x_6019_ = lean_box(0);
v_isShared_6020_ = v_isSharedCheck_6040_;
goto v_resetjp_6018_;
}
v_resetjp_6018_:
{
lean_object* v_fst_6021_; lean_object* v___x_6023_; uint8_t v_isShared_6024_; uint8_t v_isSharedCheck_6038_; 
v_fst_6021_ = lean_ctor_get(v_snd_6015_, 0);
v_isSharedCheck_6038_ = !lean_is_exclusive(v_snd_6015_);
if (v_isSharedCheck_6038_ == 0)
{
lean_object* v_unused_6039_; 
v_unused_6039_ = lean_ctor_get(v_snd_6015_, 1);
lean_dec(v_unused_6039_);
v___x_6023_ = v_snd_6015_;
v_isShared_6024_ = v_isSharedCheck_6038_;
goto v_resetjp_6022_;
}
else
{
lean_inc(v_fst_6021_);
lean_dec(v_snd_6015_);
v___x_6023_ = lean_box(0);
v_isShared_6024_ = v_isSharedCheck_6038_;
goto v_resetjp_6022_;
}
v_resetjp_6022_:
{
lean_object* v___x_6025_; size_t v_sz_6026_; size_t v___x_6027_; lean_object* v___x_6028_; lean_object* v___x_6030_; 
v___x_6025_ = lean_array_get_size(v_fst_6021_);
v_sz_6026_ = lean_array_size(v_perms_5971_);
v___x_6027_ = ((size_t)0ULL);
v___x_6028_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_FixedParamPerms_erase_spec__2(v_fst_6016_, v_sz_6026_, v___x_6027_, v_perms_5971_);
lean_dec(v_fst_6016_);
if (v_isShared_5999_ == 0)
{
lean_ctor_set(v___x_5998_, 1, v___x_6028_);
lean_ctor_set(v___x_5998_, 0, v___x_6025_);
v___x_6030_ = v___x_5998_;
goto v_reusejp_6029_;
}
else
{
lean_object* v_reuseFailAlloc_6037_; 
v_reuseFailAlloc_6037_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6037_, 0, v___x_6025_);
lean_ctor_set(v_reuseFailAlloc_6037_, 1, v___x_6028_);
lean_ctor_set(v_reuseFailAlloc_6037_, 2, v_revDeps_5972_);
v___x_6030_ = v_reuseFailAlloc_6037_;
goto v_reusejp_6029_;
}
v_reusejp_6029_:
{
lean_object* v___x_6032_; 
if (v_isShared_6024_ == 0)
{
lean_ctor_set(v___x_6023_, 1, v_fst_6017_);
v___x_6032_ = v___x_6023_;
goto v_reusejp_6031_;
}
else
{
lean_object* v_reuseFailAlloc_6036_; 
v_reuseFailAlloc_6036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6036_, 0, v_fst_6021_);
lean_ctor_set(v_reuseFailAlloc_6036_, 1, v_fst_6017_);
v___x_6032_ = v_reuseFailAlloc_6036_;
goto v_reusejp_6031_;
}
v_reusejp_6031_:
{
lean_object* v___x_6034_; 
if (v_isShared_6020_ == 0)
{
lean_ctor_set(v___x_6019_, 1, v___x_6032_);
lean_ctor_set(v___x_6019_, 0, v___x_6030_);
v___x_6034_ = v___x_6019_;
goto v_reusejp_6033_;
}
else
{
lean_object* v_reuseFailAlloc_6035_; 
v_reuseFailAlloc_6035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6035_, 0, v___x_6030_);
lean_ctor_set(v_reuseFailAlloc_6035_, 1, v___x_6032_);
v___x_6034_ = v_reuseFailAlloc_6035_;
goto v_reusejp_6033_;
}
v_reusejp_6033_:
{
return v___x_6034_;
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6(lean_object* v_upperBound_6058_, lean_object* v___x_6059_, lean_object* v_fixedParamPerms_6060_, lean_object* v_next_6061_, lean_object* v___x_6062_, lean_object* v___x_6063_, lean_object* v_inst_6064_, lean_object* v_R_6065_, lean_object* v_a_6066_, lean_object* v_b_6067_, lean_object* v_c_6068_){
_start:
{
lean_object* v___x_6069_; 
v___x_6069_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___redArg(v_upperBound_6058_, v___x_6059_, v_fixedParamPerms_6060_, v_next_6061_, v___x_6062_, v___x_6063_, v_a_6066_, v_b_6067_);
return v___x_6069_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6___boxed(lean_object* v_upperBound_6070_, lean_object* v___x_6071_, lean_object* v_fixedParamPerms_6072_, lean_object* v_next_6073_, lean_object* v___x_6074_, lean_object* v___x_6075_, lean_object* v_inst_6076_, lean_object* v_R_6077_, lean_object* v_a_6078_, lean_object* v_b_6079_, lean_object* v_c_6080_){
_start:
{
lean_object* v_res_6081_; 
v_res_6081_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__6(v_upperBound_6070_, v___x_6071_, v_fixedParamPerms_6072_, v_next_6073_, v___x_6074_, v___x_6075_, v_inst_6076_, v_R_6077_, v_a_6078_, v_b_6079_, v_c_6080_);
lean_dec(v___x_6075_);
lean_dec(v___x_6074_);
lean_dec(v_next_6073_);
lean_dec_ref(v_fixedParamPerms_6072_);
lean_dec_ref(v___x_6071_);
lean_dec(v_upperBound_6070_);
return v_res_6081_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7(lean_object* v_upperBound_6082_, lean_object* v___x_6083_, lean_object* v___x_6084_, lean_object* v___x_6085_, lean_object* v_fixedParamPerms_6086_, lean_object* v_inst_6087_, lean_object* v_R_6088_, lean_object* v_a_6089_, lean_object* v_b_6090_, lean_object* v_c_6091_){
_start:
{
lean_object* v___x_6092_; 
v___x_6092_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___redArg(v_upperBound_6082_, v___x_6083_, v___x_6084_, v___x_6085_, v_fixedParamPerms_6086_, v_a_6089_, v_b_6090_);
return v___x_6092_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7___boxed(lean_object* v_upperBound_6093_, lean_object* v___x_6094_, lean_object* v___x_6095_, lean_object* v___x_6096_, lean_object* v_fixedParamPerms_6097_, lean_object* v_inst_6098_, lean_object* v_R_6099_, lean_object* v_a_6100_, lean_object* v_b_6101_, lean_object* v_c_6102_){
_start:
{
lean_object* v_res_6103_; 
v_res_6103_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7(v_upperBound_6093_, v___x_6094_, v___x_6095_, v___x_6096_, v_fixedParamPerms_6097_, v_inst_6098_, v_R_6099_, v_a_6100_, v_b_6101_, v_c_6102_);
lean_dec(v_a_6100_);
lean_dec_ref(v_fixedParamPerms_6097_);
lean_dec(v___x_6096_);
lean_dec(v___x_6095_);
lean_dec_ref(v___x_6094_);
lean_dec(v_upperBound_6093_);
return v_res_6103_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8(lean_object* v___x_6104_, lean_object* v___x_6105_, lean_object* v___x_6106_, lean_object* v_fixedParamPerms_6107_, lean_object* v_inst_6108_, lean_object* v_a_6109_){
_start:
{
lean_object* v___x_6110_; 
v___x_6110_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___redArg(v___x_6104_, v___x_6105_, v___x_6106_, v_fixedParamPerms_6107_, v_a_6109_);
return v___x_6110_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8___boxed(lean_object* v___x_6111_, lean_object* v___x_6112_, lean_object* v___x_6113_, lean_object* v_fixedParamPerms_6114_, lean_object* v_inst_6115_, lean_object* v_a_6116_){
_start:
{
lean_object* v_res_6117_; 
v_res_6117_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_FixedParamPerms_erase_spec__8(v___x_6111_, v___x_6112_, v___x_6113_, v_fixedParamPerms_6114_, v_inst_6115_, v_a_6116_);
lean_dec_ref(v_fixedParamPerms_6114_);
lean_dec(v___x_6113_);
lean_dec_ref(v___x_6112_);
lean_dec(v___x_6111_);
return v_res_6117_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9(lean_object* v_upperBound_6118_, lean_object* v_inst_6119_, lean_object* v_R_6120_, lean_object* v_a_6121_, lean_object* v_b_6122_, lean_object* v_c_6123_){
_start:
{
lean_object* v___x_6124_; 
v___x_6124_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___redArg(v_upperBound_6118_, v_a_6121_, v_b_6122_);
return v___x_6124_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9___boxed(lean_object* v_upperBound_6125_, lean_object* v_inst_6126_, lean_object* v_R_6127_, lean_object* v_a_6128_, lean_object* v_b_6129_, lean_object* v_c_6130_){
_start:
{
lean_object* v_res_6131_; 
v_res_6131_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__9(v_upperBound_6125_, v_inst_6126_, v_R_6127_, v_a_6128_, v_b_6129_, v_c_6130_);
lean_dec(v_upperBound_6125_);
return v_res_6131_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10(lean_object* v_upperBound_6132_, lean_object* v___x_6133_, lean_object* v___x_6134_, lean_object* v_inst_6135_, lean_object* v_R_6136_, lean_object* v_a_6137_, lean_object* v_b_6138_, lean_object* v_c_6139_){
_start:
{
lean_object* v___x_6140_; 
v___x_6140_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___redArg(v_upperBound_6132_, v___x_6133_, v___x_6134_, v_a_6137_, v_b_6138_);
return v___x_6140_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10___boxed(lean_object* v_upperBound_6141_, lean_object* v___x_6142_, lean_object* v___x_6143_, lean_object* v_inst_6144_, lean_object* v_R_6145_, lean_object* v_a_6146_, lean_object* v_b_6147_, lean_object* v_c_6148_){
_start:
{
lean_object* v_res_6149_; 
v_res_6149_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__10(v_upperBound_6141_, v___x_6142_, v___x_6143_, v_inst_6144_, v_R_6145_, v_a_6146_, v_b_6147_, v_c_6148_);
lean_dec(v___x_6143_);
lean_dec(v___x_6142_);
lean_dec(v_upperBound_6141_);
return v_res_6149_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7(lean_object* v_upperBound_6150_, lean_object* v___x_6151_, lean_object* v_fixedParamPerms_6152_, lean_object* v___x_6153_, lean_object* v___x_6154_, lean_object* v_inst_6155_, lean_object* v_R_6156_, lean_object* v_a_6157_, lean_object* v_b_6158_, lean_object* v_c_6159_){
_start:
{
lean_object* v___x_6160_; 
v___x_6160_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___redArg(v_upperBound_6150_, v___x_6151_, v_fixedParamPerms_6152_, v___x_6153_, v___x_6154_, v_a_6157_, v_b_6158_);
return v___x_6160_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7___boxed(lean_object* v_upperBound_6161_, lean_object* v___x_6162_, lean_object* v_fixedParamPerms_6163_, lean_object* v___x_6164_, lean_object* v___x_6165_, lean_object* v_inst_6166_, lean_object* v_R_6167_, lean_object* v_a_6168_, lean_object* v_b_6169_, lean_object* v_c_6170_){
_start:
{
lean_object* v_res_6171_; 
v_res_6171_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Elab_FixedParamPerms_erase_spec__7_spec__7(v_upperBound_6161_, v___x_6162_, v_fixedParamPerms_6163_, v___x_6164_, v___x_6165_, v_inst_6166_, v_R_6167_, v_a_6168_, v_b_6169_, v_c_6170_);
lean_dec(v___x_6165_);
lean_dec(v___x_6164_);
lean_dec_ref(v_fixedParamPerms_6163_);
lean_dec_ref(v___x_6162_);
lean_dec(v_upperBound_6161_);
return v_res_6171_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_6229_; uint8_t v___x_6230_; lean_object* v___x_6231_; lean_object* v___x_6232_; 
v___x_6229_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_getFixedParamsInfo_spec__5___redArg___closed__3));
v___x_6230_ = 0;
v___x_6231_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn___closed__23_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_));
v___x_6232_ = l_Lean_registerTraceClass(v___x_6229_, v___x_6230_, v___x_6231_);
return v___x_6232_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2____boxed(lean_object* v_a_6233_){
_start:
{
lean_object* v_res_6234_; 
v_res_6234_ = l___private_Lean_Elab_PreDefinition_FixedParams_0__initFn_00___x40_Lean_Elab_PreDefinition_FixedParams_791000795____hygCtx___hyg_2_();
return v_res_6234_;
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
