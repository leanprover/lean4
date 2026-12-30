// Lean compiler output
// Module: Lean.Meta.LazyDiscrTree
// Imports: public import Lean.Meta.CompletionName public import Lean.Meta.DiscrTree import Init.Omega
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_isRecCore(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
uint8_t l_Lean_Meta_DiscrTree_hasNoindexAnnotation(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_DiscrTree_reduceDT(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
struct lean_results_1 l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_ParamInfo_isImplicit(lean_object*);
uint8_t l_Lean_Meta_ParamInfo_isStrictImplicit(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkMVar(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
uint8_t l_Lean_Expr_isRawNatLit(lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_isClass(lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_mkNoindexAnnotation(lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
uint8_t l_Lean_Expr_isHeadBetaTarget(lean_object*, uint8_t);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Expr_updateAppN(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
uint8_t l_IO_CancelToken_isSet(lean_object*);
extern lean_object* l_Lean_interruptExceptionId;
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
uint8_t l_Lean_instBEqLiteral_beq(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t l_Lean_Literal_hash(lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_getFirstDiscrPos(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
struct lean_results_1 l_Lean_Meta_throwIsDefEqStuck___redArg();
struct lean_results_1 l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_getReducibilityStatusCore(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isMatcherAppCore_x3f(lean_object*, lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
struct lean_results_1 l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
extern lean_object* l_Lean_firstFrontendMacroScope;
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
extern lean_object* l_Lean_instInhabitedModuleData_default;
lean_object* l_Lean_AsyncConstantInfo_ofConstantInfo(lean_object*);
uint8_t l_Lean_AsyncConstantInfo_isUnsafe(lean_object*);
uint8_t l_Lean_Meta_allowCompletion(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Name_isInternalDetail(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Config_toConfigWithKey(lean_object*);
extern lean_object* l_Lean_Options_empty;
extern lean_object* l_Lean_NameSet_empty;
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_inheritedTraceOptions;
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
lean_object* lean_io_as_task(lean_object*, lean_object*);
lean_object* lean_task_get_own(lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg___boxed(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_BaseIO_asTask___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* l_Lean_Name_reprPrec(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lean_instReprLiteral_repr(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getLocalConstantInfos(lean_object*, uint8_t);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_logError___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_const_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_const_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_fvar_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_fvar_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_lit_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_lit_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_star_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_star_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_other_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_other_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_arrow_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_arrow_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_proj_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_proj_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_instInhabitedKey_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedKey_default___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instInhabitedKey_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedKey_default = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instInhabitedKey_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedKey = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instInhabitedKey_default___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instBEqKey_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_instBEqKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LazyDiscrTree_instBEqKey_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_instBEqKey___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instBEqKey___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_LazyDiscrTree_instBEqKey = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instBEqKey___closed__0_value;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Meta.LazyDiscrTree.Key.arrow"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__0_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__0_value)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__1 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__1_value;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Meta.LazyDiscrTree.Key.other"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__2 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__2_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__2_value)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__3 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__3_value;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Meta.LazyDiscrTree.Key.star"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__4 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__4_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__4_value)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__5 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__5_value;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Meta.LazyDiscrTree.Key.const"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__6 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__6_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__6_value)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__7 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__7_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__7_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__8 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__8_value;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Meta.LazyDiscrTree.Key.fvar"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__11 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__11_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__11_value)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__12 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__12_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__12_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__13 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__13_value;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Meta.LazyDiscrTree.Key.lit"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__14 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__14_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__14_value)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__15 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__15_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__15_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__16 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__16_value;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Meta.LazyDiscrTree.Key.proj"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__17 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__17_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__17_value)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__18 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__18_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__18_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__19 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__19_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_instReprKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LazyDiscrTree_instReprKey_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instReprKey___closed__0_value;
LEAN_EXPORT uint64_t l_Lean_Meta_LazyDiscrTree_Key_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_Key_instHashable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LazyDiscrTree_Key_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_Key_instHashable___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_Key_instHashable___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_LazyDiscrTree_Key_instHashable = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_Key_instHashable___closed__0_value;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_MatchClone_tmpMVarId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "_discr_tree_tmp"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_tmpMVarId___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_tmpMVarId___closed__0_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_tmpMVarId___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_tmpMVarId___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 72, 223, 190, 190, 84, 146, 120)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_tmpMVarId___closed__1 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_tmpMVarId___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_tmpMVarId = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_tmpMVarId___closed__1_value;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_MatchClone_tmpStar___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_tmpStar___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_tmpStar;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_ignoreArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_ignoreArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_pushArgsAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_pushArgsAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__0_value;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zero"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__1 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__1_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__1_value),LEAN_SCALAR_PTR_LITERAL(51, 81, 163, 94, 71, 156, 90, 186)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__2 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__2_value;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__3 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__3_value;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__4 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__4_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__3_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__4_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__5 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__5_value;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "succ"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__6 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__6_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__6_value),LEAN_SCALAR_PTR_LITERAL(93, 165, 73, 246, 125, 40, 156, 223)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__7 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f_loop___closed__0 = (const lean_object*)&l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f_loop___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f_loop(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f(lean_object*);
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__0_value;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__1 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__1_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__1_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__2 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__2_value;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "add"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__3 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__3_value;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Add"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__4 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__4_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__4_value),LEAN_SCALAR_PTR_LITERAL(123, 91, 0, 102, 155, 93, 69, 240)}};
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__3_value),LEAN_SCALAR_PTR_LITERAL(50, 34, 112, 179, 66, 45, 192, 92)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__5 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__5_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__3_value),LEAN_SCALAR_PTR_LITERAL(210, 189, 86, 121, 130, 22, 242, 236)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__6 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_shouldAddAsStar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_shouldAddAsStar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__0;
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__1;
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__0_value;
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__1 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0_value)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0_value)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__1 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_getMatchKeyArgs(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getMatchKeyArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2;
static const lean_array_object l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__4;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie(lean_object*);
static const lean_array_object l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Trie_pushPending___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Trie_pushPending(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabited___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_instInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_instInhabited___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabited(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LazyDiscrTree_pushArgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_pushArgs___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_pushArgs___closed__0_value;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_pushArgs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_pushArgs___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_pushArgs(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_initCapacity;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_rootKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_rootKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_buildPath(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_buildPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_patternPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LazyDiscrTree_pushArgs___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_patternPath___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_patternPath___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_patternPath(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_patternPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_targetPath___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_targetPath___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_targetPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LazyDiscrTree_targetPath___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_targetPath___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_targetPath___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_targetPath(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_targetPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_runMatch___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_runMatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_setTrie___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_setTrie___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_setTrie(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_setTrie___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_evalLazyEntry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_evalLazyEntries(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntries___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_evalNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalNode___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_evalNode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalNode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_dropKeyAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeyAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_dropKeyAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeyAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_dropKey___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKey___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_dropKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_push(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_push___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_size(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_size___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__0_value;
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__1_value;
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__2_value;
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__3 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__3_value;
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__4 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__4_value;
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__5 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__5_value;
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__6 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__6_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__0_value),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__1_value)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__7 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__7_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__7_value),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__2_value),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__3_value),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__4_value),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__5_value)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__8 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__8_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__8_value),((lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__6_value)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__9 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_LazyDiscrTree_instInhabitedPartialMatch_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPartialMatch_default___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instInhabitedPartialMatch_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_instInhabitedPartialMatch_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_LazyDiscrTree_instInhabitedPartialMatch_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPartialMatch_default___closed__1 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instInhabitedPartialMatch_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPartialMatch_default = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instInhabitedPartialMatch_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPartialMatch = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instInhabitedPartialMatch_default___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getMatchLoop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getStarResult___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getStarResult(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushRootCase(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushRootCase___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getMatchCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getMatch___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatch___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getMatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___lam__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Array_append___redArg___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_LazyDiscrTree_ImportData_new___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_ImportData_new___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_ImportData_new___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_ImportData_new();
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_ImportData_new___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__1;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__3;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__4;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__5;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__6;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Cache_empty(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_isAccessiblePrivateName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_isAccessiblePrivateName___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "sorryAx"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__0_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 190, 164, 146, 38, 179, 69, 72)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__1 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__1_value;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "noConfusionType"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__2 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__2_value;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inj"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__3 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__3_value;
LEAN_EXPORT uint8_t l_Lean_Meta_LazyDiscrTree_blacklistInsertion(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_blacklistInsertion___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__2;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__4;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__5;
static const lean_array_object l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__7;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__8_value;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__9;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__10;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__11;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__12;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__13;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_append___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_append(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LazyDiscrTree_InitResults_append, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_instAppend(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_toFlat___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_toFlat___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_toFlat(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_toFlat___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_loadImportedModule(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_loadImportedModule___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_dropKeys___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeys___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_dropKeys(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeys___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_collectSubtreeAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_extractKeyAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeyAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_extractKeyAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeyAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_extractKey___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKey___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_extractKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeys___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_extractKeys(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeys___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Processing failure with "};
static const lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " in "};
static const lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3;
static const lean_string_object l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = ":\n  "};
static const lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__0;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createTreeCtx(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "lazy discriminator import initialization"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findImportMatches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "build module discriminator tree"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_createModuleTreeRef(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "lazy discriminator local search"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findModuleMatches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findMatchesExt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatchesExt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_findMatches___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LazyDiscrTree_findMatches___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_findMatches___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findMatches___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findMatches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Meta_LazyDiscrTree_Key_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
switch(lean_obj_tag(v_t_5_))
{
case 0:
{
lean_object* v_a_7_; lean_object* v_a_8_; lean_object* v___x_9_; 
v_a_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_a_7_);
v_a_8_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_a_8_);
lean_dec_ref_known(v_t_5_, 2);
v___x_9_ = lean_apply_2(v_k_6_, v_a_7_, v_a_8_);
return v___x_9_;
}
case 1:
{
lean_object* v_a_10_; lean_object* v_a_11_; lean_object* v___x_12_; 
v_a_10_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_a_10_);
v_a_11_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_a_11_);
lean_dec_ref_known(v_t_5_, 2);
v___x_12_ = lean_apply_2(v_k_6_, v_a_10_, v_a_11_);
return v___x_12_;
}
case 2:
{
lean_object* v_a_13_; lean_object* v___x_14_; 
v_a_13_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_a_13_);
lean_dec_ref_known(v_t_5_, 1);
v___x_14_ = lean_apply_1(v_k_6_, v_a_13_);
return v___x_14_;
}
case 6:
{
lean_object* v_a_15_; lean_object* v_a_16_; lean_object* v_a_17_; lean_object* v___x_18_; 
v_a_15_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_a_15_);
v_a_16_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_a_16_);
v_a_17_ = lean_ctor_get(v_t_5_, 2);
lean_inc(v_a_17_);
lean_dec_ref_known(v_t_5_, 3);
v___x_18_ = lean_apply_3(v_k_6_, v_a_15_, v_a_16_, v_a_17_);
return v___x_18_;
}
default: 
{
lean_dec(v_t_5_);
return v_k_6_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_ctorElim(lean_object* v_motive_19_, lean_object* v_ctorIdx_20_, lean_object* v_t_21_, lean_object* v_h_22_, lean_object* v_k_23_){
_start:
{
lean_object* v___x_24_; 
v___x_24_ = l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(v_t_21_, v_k_23_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_ctorElim___boxed(lean_object* v_motive_25_, lean_object* v_ctorIdx_26_, lean_object* v_t_27_, lean_object* v_h_28_, lean_object* v_k_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_Lean_Meta_LazyDiscrTree_Key_ctorElim(v_motive_25_, v_ctorIdx_26_, v_t_27_, v_h_28_, v_k_29_);
lean_dec(v_ctorIdx_26_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_const_elim___redArg(lean_object* v_t_31_, lean_object* v_const_32_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(v_t_31_, v_const_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_const_elim(lean_object* v_motive_34_, lean_object* v_t_35_, lean_object* v_h_36_, lean_object* v_const_37_){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(v_t_35_, v_const_37_);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_fvar_elim___redArg(lean_object* v_t_39_, lean_object* v_fvar_40_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(v_t_39_, v_fvar_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_fvar_elim(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_fvar_45_){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(v_t_43_, v_fvar_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_lit_elim___redArg(lean_object* v_t_47_, lean_object* v_lit_48_){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(v_t_47_, v_lit_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_lit_elim(lean_object* v_motive_50_, lean_object* v_t_51_, lean_object* v_h_52_, lean_object* v_lit_53_){
_start:
{
lean_object* v___x_54_; 
v___x_54_ = l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(v_t_51_, v_lit_53_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_star_elim___redArg(lean_object* v_t_55_, lean_object* v_star_56_){
_start:
{
lean_object* v___x_57_; 
v___x_57_ = l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(v_t_55_, v_star_56_);
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_star_elim(lean_object* v_motive_58_, lean_object* v_t_59_, lean_object* v_h_60_, lean_object* v_star_61_){
_start:
{
lean_object* v___x_62_; 
v___x_62_ = l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(v_t_59_, v_star_61_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_other_elim___redArg(lean_object* v_t_63_, lean_object* v_other_64_){
_start:
{
lean_object* v___x_65_; 
v___x_65_ = l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(v_t_63_, v_other_64_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_other_elim(lean_object* v_motive_66_, lean_object* v_t_67_, lean_object* v_h_68_, lean_object* v_other_69_){
_start:
{
lean_object* v___x_70_; 
v___x_70_ = l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(v_t_67_, v_other_69_);
return v___x_70_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_arrow_elim___redArg(lean_object* v_t_71_, lean_object* v_arrow_72_){
_start:
{
lean_object* v___x_73_; 
v___x_73_ = l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(v_t_71_, v_arrow_72_);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_arrow_elim(lean_object* v_motive_74_, lean_object* v_t_75_, lean_object* v_h_76_, lean_object* v_arrow_77_){
_start:
{
lean_object* v___x_78_; 
v___x_78_ = l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(v_t_75_, v_arrow_77_);
return v___x_78_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_proj_elim___redArg(lean_object* v_t_79_, lean_object* v_proj_80_){
_start:
{
lean_object* v___x_81_; 
v___x_81_ = l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(v_t_79_, v_proj_80_);
return v___x_81_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_proj_elim(lean_object* v_motive_82_, lean_object* v_t_83_, lean_object* v_h_84_, lean_object* v_proj_85_){
_start:
{
lean_object* v___x_86_; 
v___x_86_ = l_Lean_Meta_LazyDiscrTree_Key_ctorElim___redArg(v_t_83_, v_proj_85_);
return v___x_86_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(lean_object* v_x_92_, lean_object* v_x_93_){
_start:
{
switch(lean_obj_tag(v_x_92_))
{
case 0:
{
if (lean_obj_tag(v_x_93_) == 0)
{
lean_object* v_a_94_; lean_object* v_a_95_; lean_object* v_a_96_; lean_object* v_a_97_; uint8_t v___x_98_; 
v_a_94_ = lean_ctor_get(v_x_92_, 0);
v_a_95_ = lean_ctor_get(v_x_92_, 1);
v_a_96_ = lean_ctor_get(v_x_93_, 0);
v_a_97_ = lean_ctor_get(v_x_93_, 1);
v___x_98_ = lean_name_eq(v_a_94_, v_a_96_);
if (v___x_98_ == 0)
{
return v___x_98_;
}
else
{
uint8_t v___x_99_; 
v___x_99_ = lean_nat_dec_eq(v_a_95_, v_a_97_);
return v___x_99_;
}
}
else
{
uint8_t v___x_100_; 
v___x_100_ = 0;
return v___x_100_;
}
}
case 1:
{
if (lean_obj_tag(v_x_93_) == 1)
{
lean_object* v_a_101_; lean_object* v_a_102_; lean_object* v_a_103_; lean_object* v_a_104_; uint8_t v___x_105_; 
v_a_101_ = lean_ctor_get(v_x_92_, 0);
v_a_102_ = lean_ctor_get(v_x_92_, 1);
v_a_103_ = lean_ctor_get(v_x_93_, 0);
v_a_104_ = lean_ctor_get(v_x_93_, 1);
v___x_105_ = l_Lean_instBEqFVarId_beq(v_a_101_, v_a_103_);
if (v___x_105_ == 0)
{
return v___x_105_;
}
else
{
uint8_t v___x_106_; 
v___x_106_ = lean_nat_dec_eq(v_a_102_, v_a_104_);
return v___x_106_;
}
}
else
{
uint8_t v___x_107_; 
v___x_107_ = 0;
return v___x_107_;
}
}
case 2:
{
if (lean_obj_tag(v_x_93_) == 2)
{
lean_object* v_a_108_; lean_object* v_a_109_; uint8_t v___x_110_; 
v_a_108_ = lean_ctor_get(v_x_92_, 0);
v_a_109_ = lean_ctor_get(v_x_93_, 0);
v___x_110_ = l_Lean_instBEqLiteral_beq(v_a_108_, v_a_109_);
return v___x_110_;
}
else
{
uint8_t v___x_111_; 
v___x_111_ = 0;
return v___x_111_;
}
}
case 3:
{
if (lean_obj_tag(v_x_93_) == 3)
{
uint8_t v___x_112_; 
v___x_112_ = 1;
return v___x_112_;
}
else
{
uint8_t v___x_113_; 
v___x_113_ = 0;
return v___x_113_;
}
}
case 4:
{
if (lean_obj_tag(v_x_93_) == 4)
{
uint8_t v___x_114_; 
v___x_114_ = 1;
return v___x_114_;
}
else
{
uint8_t v___x_115_; 
v___x_115_ = 0;
return v___x_115_;
}
}
case 5:
{
if (lean_obj_tag(v_x_93_) == 5)
{
uint8_t v___x_116_; 
v___x_116_ = 1;
return v___x_116_;
}
else
{
uint8_t v___x_117_; 
v___x_117_ = 0;
return v___x_117_;
}
}
case 6:
{
if (lean_obj_tag(v_x_93_) == 6)
{
lean_object* v_a_118_; lean_object* v_a_119_; lean_object* v_a_120_; lean_object* v_a_121_; lean_object* v_a_122_; lean_object* v_a_123_; uint8_t v___x_124_; 
v_a_118_ = lean_ctor_get(v_x_92_, 0);
v_a_119_ = lean_ctor_get(v_x_92_, 1);
v_a_120_ = lean_ctor_get(v_x_92_, 2);
v_a_121_ = lean_ctor_get(v_x_93_, 0);
v_a_122_ = lean_ctor_get(v_x_93_, 1);
v_a_123_ = lean_ctor_get(v_x_93_, 2);
v___x_124_ = lean_name_eq(v_a_118_, v_a_121_);
if (v___x_124_ == 0)
{
return v___x_124_;
}
else
{
uint8_t v___x_125_; 
v___x_125_ = lean_nat_dec_eq(v_a_119_, v_a_122_);
if (v___x_125_ == 0)
{
return v___x_125_;
}
else
{
uint8_t v___x_126_; 
v___x_126_ = lean_nat_dec_eq(v_a_120_, v_a_123_);
return v___x_126_;
}
}
}
else
{
uint8_t v___x_127_; 
v___x_127_ = 0;
return v___x_127_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instBEqKey_beq___boxed(lean_object* v_x_128_, lean_object* v_x_129_){
_start:
{
uint8_t v_res_130_; lean_object* v_r_131_; 
v_res_130_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_x_128_, v_x_129_);
lean_dec(v_x_129_);
lean_dec(v_x_128_);
v_r_131_ = lean_box(v_res_130_);
return v_r_131_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9(void){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_149_ = lean_unsigned_to_nat(2u);
v___x_150_ = lean_nat_to_int(v___x_149_);
return v___x_150_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10(void){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; 
v___x_151_ = lean_unsigned_to_nat(1u);
v___x_152_ = lean_nat_to_int(v___x_151_);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr(lean_object* v_x_171_, lean_object* v_prec_172_){
_start:
{
lean_object* v___y_174_; lean_object* v___y_181_; lean_object* v___y_188_; 
switch(lean_obj_tag(v_x_171_))
{
case 0:
{
lean_object* v_a_194_; lean_object* v_a_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_220_; 
v_a_194_ = lean_ctor_get(v_x_171_, 0);
v_a_195_ = lean_ctor_get(v_x_171_, 1);
v_isSharedCheck_220_ = !lean_is_exclusive(v_x_171_);
if (v_isSharedCheck_220_ == 0)
{
v___x_197_ = v_x_171_;
v_isShared_198_ = v_isSharedCheck_220_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_a_195_);
lean_inc(v_a_194_);
lean_dec(v_x_171_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_220_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
lean_object* v___y_200_; lean_object* v___x_216_; uint8_t v___x_217_; 
v___x_216_ = lean_unsigned_to_nat(1024u);
v___x_217_ = lean_nat_dec_le(v___x_216_, v_prec_172_);
if (v___x_217_ == 0)
{
lean_object* v___x_218_; 
v___x_218_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9, &l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9_once, _init_l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9);
v___y_200_ = v___x_218_;
goto v___jp_199_;
}
else
{
lean_object* v___x_219_; 
v___x_219_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10, &l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10_once, _init_l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10);
v___y_200_ = v___x_219_;
goto v___jp_199_;
}
v___jp_199_:
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_206_; 
v___x_201_ = lean_box(1);
v___x_202_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__8));
v___x_203_ = lean_unsigned_to_nat(1024u);
v___x_204_ = l_Lean_Name_reprPrec(v_a_194_, v___x_203_);
if (v_isShared_198_ == 0)
{
lean_ctor_set_tag(v___x_197_, 5);
lean_ctor_set(v___x_197_, 1, v___x_204_);
lean_ctor_set(v___x_197_, 0, v___x_202_);
v___x_206_ = v___x_197_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v___x_202_);
lean_ctor_set(v_reuseFailAlloc_215_, 1, v___x_204_);
v___x_206_ = v_reuseFailAlloc_215_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; uint8_t v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_207_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_207_, 0, v___x_206_);
lean_ctor_set(v___x_207_, 1, v___x_201_);
v___x_208_ = l_Nat_reprFast(v_a_195_);
lean_dec(v_a_195_);
v___x_209_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_209_, 0, v___x_208_);
v___x_210_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_210_, 0, v___x_207_);
lean_ctor_set(v___x_210_, 1, v___x_209_);
lean_inc(v___y_200_);
v___x_211_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_211_, 0, v___y_200_);
lean_ctor_set(v___x_211_, 1, v___x_210_);
v___x_212_ = 0;
v___x_213_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_213_, 0, v___x_211_);
lean_ctor_set_uint8(v___x_213_, sizeof(void*)*1, v___x_212_);
v___x_214_ = l_Repr_addAppParen(v___x_213_, v_prec_172_);
return v___x_214_;
}
}
}
}
case 1:
{
lean_object* v_a_221_; lean_object* v_a_222_; lean_object* v___x_224_; uint8_t v_isShared_225_; uint8_t v_isSharedCheck_247_; 
v_a_221_ = lean_ctor_get(v_x_171_, 0);
v_a_222_ = lean_ctor_get(v_x_171_, 1);
v_isSharedCheck_247_ = !lean_is_exclusive(v_x_171_);
if (v_isSharedCheck_247_ == 0)
{
v___x_224_ = v_x_171_;
v_isShared_225_ = v_isSharedCheck_247_;
goto v_resetjp_223_;
}
else
{
lean_inc(v_a_222_);
lean_inc(v_a_221_);
lean_dec(v_x_171_);
v___x_224_ = lean_box(0);
v_isShared_225_ = v_isSharedCheck_247_;
goto v_resetjp_223_;
}
v_resetjp_223_:
{
lean_object* v___y_227_; lean_object* v___x_243_; uint8_t v___x_244_; 
v___x_243_ = lean_unsigned_to_nat(1024u);
v___x_244_ = lean_nat_dec_le(v___x_243_, v_prec_172_);
if (v___x_244_ == 0)
{
lean_object* v___x_245_; 
v___x_245_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9, &l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9_once, _init_l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9);
v___y_227_ = v___x_245_;
goto v___jp_226_;
}
else
{
lean_object* v___x_246_; 
v___x_246_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10, &l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10_once, _init_l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10);
v___y_227_ = v___x_246_;
goto v___jp_226_;
}
v___jp_226_:
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_233_; 
v___x_228_ = lean_box(1);
v___x_229_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__13));
v___x_230_ = lean_unsigned_to_nat(1024u);
v___x_231_ = l_Lean_Name_reprPrec(v_a_221_, v___x_230_);
if (v_isShared_225_ == 0)
{
lean_ctor_set_tag(v___x_224_, 5);
lean_ctor_set(v___x_224_, 1, v___x_231_);
lean_ctor_set(v___x_224_, 0, v___x_229_);
v___x_233_ = v___x_224_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v___x_229_);
lean_ctor_set(v_reuseFailAlloc_242_, 1, v___x_231_);
v___x_233_ = v_reuseFailAlloc_242_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; uint8_t v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; 
v___x_234_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_234_, 0, v___x_233_);
lean_ctor_set(v___x_234_, 1, v___x_228_);
v___x_235_ = l_Nat_reprFast(v_a_222_);
lean_dec(v_a_222_);
v___x_236_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_236_, 0, v___x_235_);
v___x_237_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_237_, 0, v___x_234_);
lean_ctor_set(v___x_237_, 1, v___x_236_);
lean_inc(v___y_227_);
v___x_238_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_238_, 0, v___y_227_);
lean_ctor_set(v___x_238_, 1, v___x_237_);
v___x_239_ = 0;
v___x_240_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_240_, 0, v___x_238_);
lean_ctor_set_uint8(v___x_240_, sizeof(void*)*1, v___x_239_);
v___x_241_ = l_Repr_addAppParen(v___x_240_, v_prec_172_);
return v___x_241_;
}
}
}
}
case 2:
{
lean_object* v_a_248_; lean_object* v___y_250_; lean_object* v___x_259_; uint8_t v___x_260_; 
v_a_248_ = lean_ctor_get(v_x_171_, 0);
lean_inc_ref(v_a_248_);
lean_dec_ref_known(v_x_171_, 1);
v___x_259_ = lean_unsigned_to_nat(1024u);
v___x_260_ = lean_nat_dec_le(v___x_259_, v_prec_172_);
if (v___x_260_ == 0)
{
lean_object* v___x_261_; 
v___x_261_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9, &l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9_once, _init_l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9);
v___y_250_ = v___x_261_;
goto v___jp_249_;
}
else
{
lean_object* v___x_262_; 
v___x_262_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10, &l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10_once, _init_l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10);
v___y_250_ = v___x_262_;
goto v___jp_249_;
}
v___jp_249_:
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; uint8_t v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_251_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__16));
v___x_252_ = lean_unsigned_to_nat(1024u);
v___x_253_ = l_Lean_instReprLiteral_repr(v_a_248_, v___x_252_);
v___x_254_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_254_, 0, v___x_251_);
lean_ctor_set(v___x_254_, 1, v___x_253_);
lean_inc(v___y_250_);
v___x_255_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_255_, 0, v___y_250_);
lean_ctor_set(v___x_255_, 1, v___x_254_);
v___x_256_ = 0;
v___x_257_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_257_, 0, v___x_255_);
lean_ctor_set_uint8(v___x_257_, sizeof(void*)*1, v___x_256_);
v___x_258_ = l_Repr_addAppParen(v___x_257_, v_prec_172_);
return v___x_258_;
}
}
case 3:
{
lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_263_ = lean_unsigned_to_nat(1024u);
v___x_264_ = lean_nat_dec_le(v___x_263_, v_prec_172_);
if (v___x_264_ == 0)
{
lean_object* v___x_265_; 
v___x_265_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9, &l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9_once, _init_l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9);
v___y_188_ = v___x_265_;
goto v___jp_187_;
}
else
{
lean_object* v___x_266_; 
v___x_266_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10, &l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10_once, _init_l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10);
v___y_188_ = v___x_266_;
goto v___jp_187_;
}
}
case 4:
{
lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_267_ = lean_unsigned_to_nat(1024u);
v___x_268_ = lean_nat_dec_le(v___x_267_, v_prec_172_);
if (v___x_268_ == 0)
{
lean_object* v___x_269_; 
v___x_269_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9, &l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9_once, _init_l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9);
v___y_181_ = v___x_269_;
goto v___jp_180_;
}
else
{
lean_object* v___x_270_; 
v___x_270_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10, &l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10_once, _init_l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10);
v___y_181_ = v___x_270_;
goto v___jp_180_;
}
}
case 5:
{
lean_object* v___x_271_; uint8_t v___x_272_; 
v___x_271_ = lean_unsigned_to_nat(1024u);
v___x_272_ = lean_nat_dec_le(v___x_271_, v_prec_172_);
if (v___x_272_ == 0)
{
lean_object* v___x_273_; 
v___x_273_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9, &l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9_once, _init_l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9);
v___y_174_ = v___x_273_;
goto v___jp_173_;
}
else
{
lean_object* v___x_274_; 
v___x_274_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10, &l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10_once, _init_l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10);
v___y_174_ = v___x_274_;
goto v___jp_173_;
}
}
case 6:
{
lean_object* v_a_275_; lean_object* v_a_276_; lean_object* v_a_277_; lean_object* v___y_279_; lean_object* v___x_297_; uint8_t v___x_298_; 
v_a_275_ = lean_ctor_get(v_x_171_, 0);
lean_inc(v_a_275_);
v_a_276_ = lean_ctor_get(v_x_171_, 1);
lean_inc(v_a_276_);
v_a_277_ = lean_ctor_get(v_x_171_, 2);
lean_inc(v_a_277_);
lean_dec_ref_known(v_x_171_, 3);
v___x_297_ = lean_unsigned_to_nat(1024u);
v___x_298_ = lean_nat_dec_le(v___x_297_, v_prec_172_);
if (v___x_298_ == 0)
{
lean_object* v___x_299_; 
v___x_299_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9, &l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9_once, _init_l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__9);
v___y_279_ = v___x_299_;
goto v___jp_278_;
}
else
{
lean_object* v___x_300_; 
v___x_300_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10, &l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10_once, _init_l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__10);
v___y_279_ = v___x_300_;
goto v___jp_278_;
}
v___jp_278_:
{
lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; uint8_t v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; 
v___x_280_ = lean_box(1);
v___x_281_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__19));
v___x_282_ = lean_unsigned_to_nat(1024u);
v___x_283_ = l_Lean_Name_reprPrec(v_a_275_, v___x_282_);
v___x_284_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_284_, 0, v___x_281_);
lean_ctor_set(v___x_284_, 1, v___x_283_);
v___x_285_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_285_, 0, v___x_284_);
lean_ctor_set(v___x_285_, 1, v___x_280_);
v___x_286_ = l_Nat_reprFast(v_a_276_);
lean_dec(v_a_276_);
v___x_287_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_287_, 0, v___x_286_);
v___x_288_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_288_, 0, v___x_285_);
lean_ctor_set(v___x_288_, 1, v___x_287_);
v___x_289_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_289_, 0, v___x_288_);
lean_ctor_set(v___x_289_, 1, v___x_280_);
v___x_290_ = l_Nat_reprFast(v_a_277_);
lean_dec(v_a_277_);
v___x_291_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_291_, 0, v___x_290_);
v___x_292_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_292_, 0, v___x_289_);
lean_ctor_set(v___x_292_, 1, v___x_291_);
lean_inc(v___y_279_);
v___x_293_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_293_, 0, v___y_279_);
lean_ctor_set(v___x_293_, 1, v___x_292_);
v___x_294_ = 0;
v___x_295_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_295_, 0, v___x_293_);
lean_ctor_set_uint8(v___x_295_, sizeof(void*)*1, v___x_294_);
v___x_296_ = l_Repr_addAppParen(v___x_295_, v_prec_172_);
return v___x_296_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_173_:
{
lean_object* v___x_175_; lean_object* v___x_176_; uint8_t v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v___x_175_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__1));
lean_inc(v___y_174_);
v___x_176_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_176_, 0, v___y_174_);
lean_ctor_set(v___x_176_, 1, v___x_175_);
v___x_177_ = 0;
v___x_178_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_178_, 0, v___x_176_);
lean_ctor_set_uint8(v___x_178_, sizeof(void*)*1, v___x_177_);
v___x_179_ = l_Repr_addAppParen(v___x_178_, v_prec_172_);
return v___x_179_;
}
v___jp_180_:
{
lean_object* v___x_182_; lean_object* v___x_183_; uint8_t v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v___x_182_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__3));
lean_inc(v___y_181_);
v___x_183_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_183_, 0, v___y_181_);
lean_ctor_set(v___x_183_, 1, v___x_182_);
v___x_184_ = 0;
v___x_185_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_185_, 0, v___x_183_);
lean_ctor_set_uint8(v___x_185_, sizeof(void*)*1, v___x_184_);
v___x_186_ = l_Repr_addAppParen(v___x_185_, v_prec_172_);
return v___x_186_;
}
v___jp_187_:
{
lean_object* v___x_189_; lean_object* v___x_190_; uint8_t v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; 
v___x_189_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instReprKey_repr___closed__5));
lean_inc(v___y_188_);
v___x_190_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_190_, 0, v___y_188_);
lean_ctor_set(v___x_190_, 1, v___x_189_);
v___x_191_ = 0;
v___x_192_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_192_, 0, v___x_190_);
lean_ctor_set_uint8(v___x_192_, sizeof(void*)*1, v___x_191_);
v___x_193_ = l_Repr_addAppParen(v___x_192_, v_prec_172_);
return v___x_193_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instReprKey_repr___boxed(lean_object* v_x_301_, lean_object* v_prec_302_){
_start:
{
lean_object* v_res_303_; 
v_res_303_ = l_Lean_Meta_LazyDiscrTree_instReprKey_repr(v_x_301_, v_prec_302_);
lean_dec(v_prec_302_);
return v_res_303_;
}
}
LEAN_EXPORT uint64_t l_Lean_Meta_LazyDiscrTree_Key_hash(lean_object* v_x_306_){
_start:
{
switch(lean_obj_tag(v_x_306_))
{
case 0:
{
lean_object* v_a_307_; lean_object* v_a_308_; uint64_t v___x_309_; uint64_t v___y_311_; 
v_a_307_ = lean_ctor_get(v_x_306_, 0);
v_a_308_ = lean_ctor_get(v_x_306_, 1);
v___x_309_ = 5237ULL;
if (lean_obj_tag(v_a_307_) == 0)
{
uint64_t v___x_315_; 
v___x_315_ = 1723ULL;
v___y_311_ = v___x_315_;
goto v___jp_310_;
}
else
{
uint64_t v_hash_316_; 
v_hash_316_ = lean_ctor_get_uint64(v_a_307_, sizeof(void*)*2);
v___y_311_ = v_hash_316_;
goto v___jp_310_;
}
v___jp_310_:
{
uint64_t v___x_312_; uint64_t v___x_313_; uint64_t v___x_314_; 
v___x_312_ = lean_uint64_of_nat(v_a_308_);
v___x_313_ = lean_uint64_mix_hash(v___y_311_, v___x_312_);
v___x_314_ = lean_uint64_mix_hash(v___x_309_, v___x_313_);
return v___x_314_;
}
}
case 1:
{
lean_object* v_a_317_; lean_object* v_a_318_; uint64_t v___x_319_; uint64_t v___x_320_; uint64_t v___x_321_; uint64_t v___x_322_; uint64_t v___x_323_; 
v_a_317_ = lean_ctor_get(v_x_306_, 0);
v_a_318_ = lean_ctor_get(v_x_306_, 1);
v___x_319_ = 3541ULL;
v___x_320_ = l_Lean_instHashableFVarId_hash(v_a_317_);
v___x_321_ = lean_uint64_of_nat(v_a_318_);
v___x_322_ = lean_uint64_mix_hash(v___x_320_, v___x_321_);
v___x_323_ = lean_uint64_mix_hash(v___x_319_, v___x_322_);
return v___x_323_;
}
case 2:
{
lean_object* v_a_324_; uint64_t v___x_325_; uint64_t v___x_326_; uint64_t v___x_327_; 
v_a_324_ = lean_ctor_get(v_x_306_, 0);
v___x_325_ = 1879ULL;
v___x_326_ = l_Lean_Literal_hash(v_a_324_);
v___x_327_ = lean_uint64_mix_hash(v___x_325_, v___x_326_);
return v___x_327_;
}
case 3:
{
uint64_t v___x_328_; 
v___x_328_ = 7883ULL;
return v___x_328_;
}
case 4:
{
uint64_t v___x_329_; 
v___x_329_ = 2411ULL;
return v___x_329_;
}
case 5:
{
uint64_t v___x_330_; 
v___x_330_ = 17ULL;
return v___x_330_;
}
case 6:
{
lean_object* v_a_331_; lean_object* v_a_332_; lean_object* v_a_333_; uint64_t v___x_334_; uint64_t v___y_336_; 
v_a_331_ = lean_ctor_get(v_x_306_, 0);
v_a_332_ = lean_ctor_get(v_x_306_, 1);
v_a_333_ = lean_ctor_get(v_x_306_, 2);
v___x_334_ = lean_uint64_of_nat(v_a_333_);
if (lean_obj_tag(v_a_331_) == 0)
{
uint64_t v___x_340_; 
v___x_340_ = 1723ULL;
v___y_336_ = v___x_340_;
goto v___jp_335_;
}
else
{
uint64_t v_hash_341_; 
v_hash_341_ = lean_ctor_get_uint64(v_a_331_, sizeof(void*)*2);
v___y_336_ = v_hash_341_;
goto v___jp_335_;
}
v___jp_335_:
{
uint64_t v___x_337_; uint64_t v___x_338_; uint64_t v___x_339_; 
v___x_337_ = lean_uint64_of_nat(v_a_332_);
v___x_338_ = lean_uint64_mix_hash(v___y_336_, v___x_337_);
v___x_339_ = lean_uint64_mix_hash(v___x_334_, v___x_338_);
return v___x_339_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Key_hash___boxed(lean_object* v_x_342_){
_start:
{
uint64_t v_res_343_; lean_object* v_r_344_; 
v_res_343_ = l_Lean_Meta_LazyDiscrTree_Key_hash(v_x_342_);
lean_dec(v_x_342_);
v_r_344_ = lean_box_uint64(v_res_343_);
return v_r_344_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_MatchClone_tmpStar___closed__0(void){
_start:
{
lean_object* v___x_351_; lean_object* v___x_352_; 
v___x_351_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_tmpMVarId));
v___x_352_ = l_Lean_mkMVar(v___x_351_);
return v___x_352_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_MatchClone_tmpStar(void){
_start:
{
lean_object* v___x_353_; 
v___x_353_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_MatchClone_tmpStar___closed__0, &l_Lean_Meta_LazyDiscrTree_MatchClone_tmpStar___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_MatchClone_tmpStar___closed__0);
return v___x_353_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_ignoreArg(lean_object* v_a_354_, lean_object* v_i_355_, lean_object* v_infos_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_){
_start:
{
lean_object* v___x_362_; uint8_t v___x_363_; 
v___x_362_ = lean_array_get_size(v_infos_356_);
v___x_363_ = lean_nat_dec_lt(v_i_355_, v___x_362_);
if (v___x_363_ == 0)
{
return l_Lean_Meta_isProof(v_a_354_, v_a_357_, v_a_358_, v_a_359_, v_a_360_);
}
else
{
lean_object* v_info_366_; uint8_t v_isInstance_367_; uint8_t v___y_369_; 
v_info_366_ = lean_array_fget_borrowed(v_infos_356_, v_i_355_);
v_isInstance_367_ = lean_ctor_get_uint8(v_info_366_, sizeof(void*)*1 + 4);
if (v_isInstance_367_ == 0)
{
uint8_t v___x_377_; 
v___x_377_ = l_Lean_Meta_ParamInfo_isImplicit(v_info_366_);
if (v___x_377_ == 0)
{
uint8_t v___x_378_; 
v___x_378_ = l_Lean_Meta_ParamInfo_isStrictImplicit(v_info_366_);
if (v___x_378_ == 0)
{
return l_Lean_Meta_isProof(v_a_354_, v_a_357_, v_a_358_, v_a_359_, v_a_360_);
}
else
{
v___y_369_ = v___x_378_;
goto v___jp_368_;
}
}
else
{
v___y_369_ = v___x_363_;
goto v___jp_368_;
}
}
else
{
uint8_t v_tag_381_; lean_object* v___x_382_; 
lean_dec_ref(v_a_354_);
v_tag_381_ = 0;
v___x_382_ = lean_box(v___x_363_);
struct lean_results_1 _res = {v___x_382_, v_tag_381_};
return _res;
}
v___jp_368_:
{
lean_object* v___y_370_; uint8_t v___y_371_; 
{
struct lean_results_1 _res = l_Lean_Meta_isType(v_a_354_, v_a_357_, v_a_358_, v_a_359_, v_a_360_);
v___y_370_ = _res.v0;
v___y_371_ = _res.v1;
}
if (v___y_371_ == 0)
{
uint8_t v___x_372_; 
v___x_372_ = lean_unbox(v___y_370_);
lean_dec(v___y_370_);
if (v___x_372_ == 0)
{
uint8_t v_tag_373_; lean_object* v___x_374_; 
v_tag_373_ = 0;
v___x_374_ = lean_box(v___y_369_);
struct lean_results_1 _res = {v___x_374_, v_tag_373_};
return _res;
}
else
{
uint8_t v_tag_375_; lean_object* v___x_376_; 
v_tag_375_ = 0;
v___x_376_ = lean_box(v_isInstance_367_);
struct lean_results_1 _res = {v___x_376_, v_tag_375_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_370_, v___y_371_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_ignoreArg___boxed(lean_object* v_a_383_, lean_object* v_i_384_, lean_object* v_infos_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_){
_start:
{
lean_object* v_res_391_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_ignoreArg(v_a_383_, v_i_384_, v_infos_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_);
v_res_391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_391_, 0, _res.v0);
}
lean_dec(v_a_389_);
lean_dec_ref(v_a_388_);
lean_dec(v_a_387_);
lean_dec_ref(v_a_386_);
lean_dec_ref(v_infos_385_);
lean_dec(v_i_384_);
return v_res_391_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_pushArgsAux(lean_object* v_infos_392_, lean_object* v_x_393_, lean_object* v_x_394_, lean_object* v_x_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_){
_start:
{
if (lean_ptr_tag(v_x_394_) == 5)
{
lean_object* v_fn_401_; lean_object* v_arg_402_; lean_object* v___y_403_; uint8_t v___y_404_; 
v_fn_401_ = lean_ctor_get(v_x_394_, 0);
lean_inc_ref(v_fn_401_);
v_arg_402_ = lean_ctor_get(v_x_394_, 1);
lean_inc_ref_n(v_arg_402_, 2);
lean_dec_ref_known(v_x_394_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_ignoreArg(v_arg_402_, v_x_393_, v_infos_392_, v_a_396_, v_a_397_, v_a_398_, v_a_399_);
v___y_403_ = _res.v0;
v___y_404_ = _res.v1;
}
if (v___y_404_ == 0)
{
uint8_t v___x_405_; 
v___x_405_ = lean_unbox(v___y_403_);
lean_dec(v___y_403_);
if (v___x_405_ == 0)
{
lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_406_ = lean_unsigned_to_nat(1u);
v___x_407_ = lean_nat_sub(v_x_393_, v___x_406_);
lean_dec(v_x_393_);
v___x_408_ = lean_array_push(v_x_395_, v_arg_402_);
v_x_393_ = v___x_407_;
v_x_394_ = v_fn_401_;
v_x_395_ = v___x_408_;
goto _start;
}
else
{
lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; 
lean_dec_ref(v_arg_402_);
v___x_411_ = lean_unsigned_to_nat(1u);
v___x_412_ = lean_nat_sub(v_x_393_, v___x_411_);
lean_dec(v_x_393_);
v___x_413_ = l_Lean_Meta_LazyDiscrTree_MatchClone_tmpStar;
v___x_414_ = lean_array_push(v_x_395_, v___x_413_);
v_x_393_ = v___x_412_;
v_x_394_ = v_fn_401_;
v_x_395_ = v___x_414_;
goto _start;
}
}
else
{
uint8_t v_tag_417_; 
lean_dec_ref(v_arg_402_);
lean_dec_ref(v_fn_401_);
lean_dec_ref(v_x_395_);
lean_dec(v_x_393_);
v_tag_417_ = 1;
struct lean_results_1 _res = {v___y_403_, v_tag_417_};
return _res;
}
}
else
{
uint8_t v_tag_418_; 
lean_dec_ref(v_x_394_);
lean_dec(v_x_393_);
v_tag_418_ = 0;
struct lean_results_1 _res = {v_x_395_, v_tag_418_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_pushArgsAux___boxed(lean_object* v_infos_419_, lean_object* v_x_420_, lean_object* v_x_421_, lean_object* v_x_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_){
_start:
{
lean_object* v_res_428_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_pushArgsAux(v_infos_419_, v_x_420_, v_x_421_, v_x_422_, v_a_423_, v_a_424_, v_a_425_, v_a_426_);
v_res_428_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_428_, 0, _res.v0);
}
lean_dec(v_a_426_);
lean_dec_ref(v_a_425_);
lean_dec(v_a_424_);
lean_dec_ref(v_a_423_);
lean_dec_ref(v_infos_419_);
return v_res_428_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral(lean_object* v_e_443_){
_start:
{
uint8_t v___x_444_; uint8_t v___x_445_; 
v___x_444_ = l_Lean_Expr_isRawNatLit(v_e_443_);
v___x_445_ = 1;
if (v___x_444_ == 0)
{
lean_object* v_f_446_; uint8_t v___x_447_; 
v_f_446_ = l_Lean_Expr_getAppFn(v_e_443_);
v___x_447_ = l_Lean_Expr_isConst(v_f_446_);
if (v___x_447_ == 0)
{
lean_dec_ref(v_f_446_);
lean_dec_ref(v_e_443_);
return v___x_444_;
}
else
{
lean_object* v_fName_448_; lean_object* v___x_466_; uint8_t v___x_467_; 
v_fName_448_ = l_Lean_Expr_constName_x21(v_f_446_);
lean_dec_ref(v_f_446_);
v___x_466_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__7));
v___x_467_ = lean_name_eq(v_fName_448_, v___x_466_);
if (v___x_467_ == 0)
{
goto v___jp_455_;
}
else
{
lean_object* v___x_468_; lean_object* v___x_469_; uint8_t v___x_470_; 
v___x_468_ = l_Lean_Expr_getAppNumArgs(v_e_443_);
v___x_469_ = lean_unsigned_to_nat(1u);
v___x_470_ = lean_nat_dec_eq(v___x_468_, v___x_469_);
lean_dec(v___x_468_);
if (v___x_470_ == 0)
{
goto v___jp_455_;
}
else
{
lean_object* v___x_471_; 
lean_dec(v_fName_448_);
v___x_471_ = l_Lean_Expr_appArg_x21(v_e_443_);
lean_dec_ref(v_e_443_);
v_e_443_ = v___x_471_;
goto _start;
}
}
v___jp_449_:
{
lean_object* v___x_450_; uint8_t v___x_451_; 
v___x_450_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__2));
v___x_451_ = lean_name_eq(v_fName_448_, v___x_450_);
lean_dec(v_fName_448_);
if (v___x_451_ == 0)
{
lean_dec_ref(v_e_443_);
return v___x_444_;
}
else
{
lean_object* v___x_452_; lean_object* v___x_453_; uint8_t v___x_454_; 
v___x_452_ = l_Lean_Expr_getAppNumArgs(v_e_443_);
lean_dec_ref(v_e_443_);
v___x_453_ = lean_unsigned_to_nat(0u);
v___x_454_ = lean_nat_dec_eq(v___x_452_, v___x_453_);
lean_dec(v___x_452_);
if (v___x_454_ == 0)
{
return v___x_454_;
}
else
{
return v___x_445_;
}
}
}
v___jp_455_:
{
lean_object* v___x_456_; uint8_t v___x_457_; 
v___x_456_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__5));
v___x_457_ = lean_name_eq(v_fName_448_, v___x_456_);
if (v___x_457_ == 0)
{
goto v___jp_449_;
}
else
{
lean_object* v___x_458_; lean_object* v___x_459_; uint8_t v___x_460_; 
v___x_458_ = l_Lean_Expr_getAppNumArgs(v_e_443_);
v___x_459_ = lean_unsigned_to_nat(3u);
v___x_460_ = lean_nat_dec_eq(v___x_458_, v___x_459_);
if (v___x_460_ == 0)
{
lean_dec(v___x_458_);
goto v___jp_449_;
}
else
{
lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; 
lean_dec(v_fName_448_);
v___x_461_ = lean_unsigned_to_nat(1u);
v___x_462_ = lean_nat_sub(v___x_458_, v___x_461_);
lean_dec(v___x_458_);
v___x_463_ = lean_nat_sub(v___x_462_, v___x_461_);
lean_dec(v___x_462_);
v___x_464_ = l_Lean_Expr_getRevArg_x21(v_e_443_, v___x_463_);
lean_dec_ref(v_e_443_);
v_e_443_ = v___x_464_;
goto _start;
}
}
}
}
}
else
{
lean_dec_ref(v_e_443_);
return v___x_445_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___boxed(lean_object* v_e_473_){
_start:
{
uint8_t v_res_474_; lean_object* v_r_475_; 
v_res_474_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral(v_e_473_);
v_r_475_ = lean_box(v_res_474_);
return v_r_475_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f_loop(lean_object* v_e_478_){
_start:
{
lean_object* v_f_479_; 
v_f_479_ = l_Lean_Expr_getAppFn(v_e_478_);
switch(lean_ptr_tag(v_f_479_))
{
case 9:
{
lean_object* v_a_480_; 
lean_dec_ref(v_e_478_);
v_a_480_ = lean_ctor_get(v_f_479_, 0);
lean_inc_ref(v_a_480_);
lean_dec_ref_known(v_f_479_, 1);
if (lean_ptr_tag(v_a_480_) == 0)
{
lean_object* v_val_481_; lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_488_; 
v_val_481_ = lean_ctor_get(v_a_480_, 0);
v_isSharedCheck_488_ = !lean_is_exclusive(v_a_480_);
if (v_isSharedCheck_488_ == 0)
{
v___x_483_ = v_a_480_;
v_isShared_484_ = v_isSharedCheck_488_;
goto v_resetjp_482_;
}
else
{
lean_inc(v_val_481_);
lean_dec(v_a_480_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_488_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
lean_object* v___x_486_; 
if (v_isShared_484_ == 0)
{
lean_ctor_set_tag(v___x_483_, 1);
v___x_486_ = v___x_483_;
goto v_reusejp_485_;
}
else
{
lean_object* v_reuseFailAlloc_487_; 
v_reuseFailAlloc_487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_487_, 0, v_val_481_);
v___x_486_ = v_reuseFailAlloc_487_;
goto v_reusejp_485_;
}
v_reusejp_485_:
{
return v___x_486_;
}
}
}
else
{
lean_object* v___x_489_; 
lean_dec_ref(v_a_480_);
v___x_489_ = lean_box(0);
return v___x_489_;
}
}
case 4:
{
lean_object* v_declName_490_; lean_object* v___x_511_; uint8_t v___x_512_; 
v_declName_490_ = lean_ctor_get(v_f_479_, 0);
lean_inc(v_declName_490_);
lean_dec_ref_known(v_f_479_, 2);
v___x_511_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__7));
v___x_512_ = lean_name_eq(v_declName_490_, v___x_511_);
if (v___x_512_ == 0)
{
goto v___jp_500_;
}
else
{
lean_object* v___x_513_; lean_object* v___x_514_; uint8_t v___x_515_; 
v___x_513_ = l_Lean_Expr_getAppNumArgs(v_e_478_);
v___x_514_ = lean_unsigned_to_nat(1u);
v___x_515_ = lean_nat_dec_eq(v___x_513_, v___x_514_);
lean_dec(v___x_513_);
if (v___x_515_ == 0)
{
goto v___jp_500_;
}
else
{
lean_object* v___x_516_; lean_object* v___x_517_; 
lean_dec(v_declName_490_);
v___x_516_ = l_Lean_Expr_appArg_x21(v_e_478_);
lean_dec_ref(v_e_478_);
v___x_517_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f_loop(v___x_516_);
if (!lean_is_scalar(v___x_517_))
{
lean_object* v_val_518_; lean_object* v___x_520_; uint8_t v_isShared_521_; uint8_t v_isSharedCheck_526_; 
v_val_518_ = lean_ctor_get(v___x_517_, 0);
v_isSharedCheck_526_ = !lean_is_exclusive(v___x_517_);
if (v_isSharedCheck_526_ == 0)
{
v___x_520_ = v___x_517_;
v_isShared_521_ = v_isSharedCheck_526_;
goto v_resetjp_519_;
}
else
{
lean_inc(v_val_518_);
lean_dec(v___x_517_);
v___x_520_ = lean_box(0);
v_isShared_521_ = v_isSharedCheck_526_;
goto v_resetjp_519_;
}
v_resetjp_519_:
{
lean_object* v___x_522_; lean_object* v___x_524_; 
v___x_522_ = lean_nat_add(v_val_518_, v___x_514_);
lean_dec(v_val_518_);
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 0, v___x_522_);
v___x_524_ = v___x_520_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_525_; 
v_reuseFailAlloc_525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_525_, 0, v___x_522_);
v___x_524_ = v_reuseFailAlloc_525_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
return v___x_524_;
}
}
}
else
{
return v___x_517_;
}
}
}
v___jp_491_:
{
lean_object* v___x_492_; uint8_t v___x_493_; 
v___x_492_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__2));
v___x_493_ = lean_name_eq(v_declName_490_, v___x_492_);
lean_dec(v_declName_490_);
if (v___x_493_ == 0)
{
lean_object* v___x_494_; 
lean_dec_ref(v_e_478_);
v___x_494_ = lean_box(0);
return v___x_494_;
}
else
{
lean_object* v___x_495_; lean_object* v___x_496_; uint8_t v___x_497_; 
v___x_495_ = l_Lean_Expr_getAppNumArgs(v_e_478_);
lean_dec_ref(v_e_478_);
v___x_496_ = lean_unsigned_to_nat(0u);
v___x_497_ = lean_nat_dec_eq(v___x_495_, v___x_496_);
lean_dec(v___x_495_);
if (v___x_497_ == 0)
{
lean_object* v___x_498_; 
v___x_498_ = lean_box(0);
return v___x_498_;
}
else
{
lean_object* v___x_499_; 
v___x_499_ = ((lean_object*)(l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f_loop___closed__0));
return v___x_499_;
}
}
}
v___jp_500_:
{
lean_object* v___x_501_; uint8_t v___x_502_; 
v___x_501_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__5));
v___x_502_ = lean_name_eq(v_declName_490_, v___x_501_);
if (v___x_502_ == 0)
{
goto v___jp_491_;
}
else
{
lean_object* v___x_503_; lean_object* v___x_504_; uint8_t v___x_505_; 
v___x_503_ = l_Lean_Expr_getAppNumArgs(v_e_478_);
v___x_504_ = lean_unsigned_to_nat(3u);
v___x_505_ = lean_nat_dec_eq(v___x_503_, v___x_504_);
if (v___x_505_ == 0)
{
lean_dec(v___x_503_);
goto v___jp_491_;
}
else
{
lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; 
lean_dec(v_declName_490_);
v___x_506_ = lean_unsigned_to_nat(1u);
v___x_507_ = lean_nat_sub(v___x_503_, v___x_506_);
lean_dec(v___x_503_);
v___x_508_ = lean_nat_sub(v___x_507_, v___x_506_);
lean_dec(v___x_507_);
v___x_509_ = l_Lean_Expr_getRevArg_x21(v_e_478_, v___x_508_);
lean_dec_ref(v_e_478_);
v_e_478_ = v___x_509_;
goto _start;
}
}
}
}
default: 
{
lean_object* v___x_527_; 
lean_dec_ref(v_f_479_);
lean_dec_ref(v_e_478_);
v___x_527_ = lean_box(0);
return v___x_527_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f(lean_object* v_e_528_){
_start:
{
uint8_t v___x_529_; 
lean_inc_ref(v_e_528_);
v___x_529_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral(v_e_528_);
if (v___x_529_ == 0)
{
lean_object* v___x_530_; 
lean_dec_ref(v_e_528_);
v___x_530_ = lean_box(0);
return v___x_530_;
}
else
{
lean_object* v___x_531_; 
v___x_531_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f_loop(v_e_528_);
if (lean_obj_tag(v___x_531_) == 1)
{
lean_object* v_val_532_; lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_540_; 
v_val_532_ = lean_ctor_get(v___x_531_, 0);
v_isSharedCheck_540_ = !lean_is_exclusive(v___x_531_);
if (v_isSharedCheck_540_ == 0)
{
v___x_534_ = v___x_531_;
v_isShared_535_ = v_isSharedCheck_540_;
goto v_resetjp_533_;
}
else
{
lean_inc(v_val_532_);
lean_dec(v___x_531_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_540_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
lean_object* v___x_536_; lean_object* v___x_538_; 
v___x_536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_536_, 0, v_val_532_);
if (v_isShared_535_ == 0)
{
lean_ctor_set(v___x_534_, 0, v___x_536_);
v___x_538_ = v___x_534_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v___x_536_);
v___x_538_ = v_reuseFailAlloc_539_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
return v___x_538_;
}
}
}
else
{
lean_object* v___x_541_; 
lean_dec(v___x_531_);
v___x_541_ = lean_box(0);
return v___x_541_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType(lean_object* v_e_544_, lean_object* v_a_545_, lean_object* v_a_546_, lean_object* v_a_547_, lean_object* v_a_548_){
_start:
{
lean_object* v___x_550_; 
v___x_550_ = lean_whnf(v_e_544_, v_a_545_, v_a_546_, v_a_547_, v_a_548_);
if (lean_ptr_tag(v___x_550_) == 0)
{
lean_object* v_a_551_; lean_object* v___x_552_; uint8_t v___x_553_; uint8_t v_tag_554_; lean_object* v___x_555_; 
v_a_551_ = lean_ctor_get(v___x_550_, 0);
lean_inc(v_a_551_);
lean_dec_ref_known(v___x_550_, 1);
v___x_552_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType___closed__0));
v___x_553_ = l_Lean_Expr_isConstOf(v_a_551_, v___x_552_);
lean_dec(v_a_551_);
v_tag_554_ = 0;
v___x_555_ = lean_box(v___x_553_);
struct lean_results_1 _res = {v___x_555_, v_tag_554_};
return _res;
}
else
{
lean_object* v_a_556_; uint8_t v_tag_557_; 
v_a_556_ = lean_ctor_get(v___x_550_, 0);
lean_inc(v_a_556_);
lean_dec_ref_known(v___x_550_, 1);
v_tag_557_ = 1;
struct lean_results_1 _res = {v_a_556_, v_tag_557_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType___boxed(lean_object* v_e_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_){
_start:
{
lean_object* v_res_564_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType(v_e_558_, v_a_559_, v_a_560_, v_a_561_, v_a_562_);
v_res_564_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_564_, 0, _res.v0);
}
lean_dec(v_a_562_);
lean_dec_ref(v_a_561_);
lean_dec(v_a_560_);
lean_dec_ref(v_a_559_);
return v_res_564_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset(lean_object* v_fName_578_, lean_object* v_e_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_){
_start:
{
lean_object* v___x_628_; uint8_t v___x_629_; 
v___x_628_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__6));
v___x_629_ = lean_name_eq(v_fName_578_, v___x_628_);
if (v___x_629_ == 0)
{
goto v___jp_612_;
}
else
{
lean_object* v___x_630_; lean_object* v___x_631_; uint8_t v___x_632_; 
v___x_630_ = l_Lean_Expr_getAppNumArgs(v_e_579_);
v___x_631_ = lean_unsigned_to_nat(2u);
v___x_632_ = lean_nat_dec_eq(v___x_630_, v___x_631_);
lean_dec(v___x_630_);
if (v___x_632_ == 0)
{
goto v___jp_612_;
}
else
{
lean_object* v___x_633_; uint8_t v___x_634_; uint8_t v_tag_635_; lean_object* v___x_636_; 
v___x_633_ = l_Lean_Expr_appArg_x21(v_e_579_);
v___x_634_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral(v___x_633_);
v_tag_635_ = 0;
v___x_636_ = lean_box(v___x_634_);
struct lean_results_1 _res = {v___x_636_, v_tag_635_};
return _res;
}
}
v___jp_585_:
{
lean_object* v___x_586_; uint8_t v___x_587_; 
v___x_586_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__7));
v___x_587_ = lean_name_eq(v_fName_578_, v___x_586_);
if (v___x_587_ == 0)
{
uint8_t v_tag_588_; lean_object* v___x_589_; 
v_tag_588_ = 0;
v___x_589_ = lean_box(v___x_587_);
struct lean_results_1 _res = {v___x_589_, v_tag_588_};
return _res;
}
else
{
lean_object* v___x_590_; lean_object* v___x_591_; uint8_t v___x_592_; uint8_t v_tag_593_; lean_object* v___x_594_; 
v___x_590_ = l_Lean_Expr_getAppNumArgs(v_e_579_);
v___x_591_ = lean_unsigned_to_nat(1u);
v___x_592_ = lean_nat_dec_eq(v___x_590_, v___x_591_);
lean_dec(v___x_590_);
v_tag_593_ = 0;
v___x_594_ = lean_box(v___x_592_);
struct lean_results_1 _res = {v___x_594_, v_tag_593_};
return _res;
}
}
v___jp_595_:
{
lean_object* v___x_596_; uint8_t v___x_597_; 
v___x_596_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__2));
v___x_597_ = lean_name_eq(v_fName_578_, v___x_596_);
if (v___x_597_ == 0)
{
goto v___jp_585_;
}
else
{
lean_object* v___x_598_; lean_object* v___x_599_; uint8_t v___x_600_; 
v___x_598_ = l_Lean_Expr_getAppNumArgs(v_e_579_);
v___x_599_ = lean_unsigned_to_nat(6u);
v___x_600_ = lean_nat_dec_eq(v___x_598_, v___x_599_);
if (v___x_600_ == 0)
{
lean_dec(v___x_598_);
goto v___jp_585_;
}
else
{
lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___y_605_; uint8_t v___y_606_; 
v___x_601_ = lean_unsigned_to_nat(1u);
v___x_602_ = lean_nat_sub(v___x_598_, v___x_601_);
lean_dec(v___x_598_);
v___x_603_ = lean_nat_sub(v___x_602_, v___x_601_);
lean_dec(v___x_602_);
v___x_604_ = l_Lean_Expr_getRevArg_x21(v_e_579_, v___x_603_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType(v___x_604_, v_a_580_, v_a_581_, v_a_582_, v_a_583_);
v___y_605_ = _res.v0;
v___y_606_ = _res.v1;
}
if (v___y_606_ == 0)
{
uint8_t v___x_607_; 
v___x_607_ = lean_unbox(v___y_605_);
if (v___x_607_ == 0)
{
struct lean_results_1 _res = {v___y_605_, v___y_606_};
return _res;
}
else
{
lean_object* v___x_608_; uint8_t v___x_609_; uint8_t v_tag_610_; lean_object* v___x_611_; 
lean_dec(v___y_605_);
v___x_608_ = l_Lean_Expr_appArg_x21(v_e_579_);
v___x_609_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral(v___x_608_);
v_tag_610_ = 0;
v___x_611_ = lean_box(v___x_609_);
struct lean_results_1 _res = {v___x_611_, v_tag_610_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_605_, v___y_606_};
return _res;
}
}
}
}
v___jp_612_:
{
lean_object* v___x_613_; uint8_t v___x_614_; 
v___x_613_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__5));
v___x_614_ = lean_name_eq(v_fName_578_, v___x_613_);
if (v___x_614_ == 0)
{
goto v___jp_595_;
}
else
{
lean_object* v___x_615_; lean_object* v___x_616_; uint8_t v___x_617_; 
v___x_615_ = l_Lean_Expr_getAppNumArgs(v_e_579_);
v___x_616_ = lean_unsigned_to_nat(4u);
v___x_617_ = lean_nat_dec_eq(v___x_615_, v___x_616_);
if (v___x_617_ == 0)
{
lean_dec(v___x_615_);
goto v___jp_595_;
}
else
{
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___y_621_; uint8_t v___y_622_; 
v___x_618_ = lean_unsigned_to_nat(1u);
v___x_619_ = lean_nat_sub(v___x_615_, v___x_618_);
lean_dec(v___x_615_);
v___x_620_ = l_Lean_Expr_getRevArg_x21(v_e_579_, v___x_619_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType(v___x_620_, v_a_580_, v_a_581_, v_a_582_, v_a_583_);
v___y_621_ = _res.v0;
v___y_622_ = _res.v1;
}
if (v___y_622_ == 0)
{
uint8_t v___x_623_; 
v___x_623_ = lean_unbox(v___y_621_);
if (v___x_623_ == 0)
{
struct lean_results_1 _res = {v___y_621_, v___y_622_};
return _res;
}
else
{
lean_object* v___x_624_; uint8_t v___x_625_; uint8_t v_tag_626_; lean_object* v___x_627_; 
lean_dec(v___y_621_);
v___x_624_ = l_Lean_Expr_appArg_x21(v_e_579_);
v___x_625_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral(v___x_624_);
v_tag_626_ = 0;
v___x_627_ = lean_box(v___x_625_);
struct lean_results_1 _res = {v___x_627_, v_tag_626_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_621_, v___y_622_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___boxed(lean_object* v_fName_637_, lean_object* v_e_638_, lean_object* v_a_639_, lean_object* v_a_640_, lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_){
_start:
{
lean_object* v_res_644_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset(v_fName_637_, v_e_638_, v_a_639_, v_a_640_, v_a_641_, v_a_642_);
v_res_644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_644_, 0, _res.v0);
}
lean_dec(v_a_642_);
lean_dec_ref(v_a_641_);
lean_dec(v_a_640_);
lean_dec_ref(v_a_639_);
lean_dec_ref(v_e_638_);
lean_dec(v_fName_637_);
return v_res_644_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_shouldAddAsStar(lean_object* v_fName_645_, lean_object* v_e_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset(v_fName_645_, v_e_646_, v_a_647_, v_a_648_, v_a_649_, v_a_650_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_shouldAddAsStar___boxed(lean_object* v_fName_654_, lean_object* v_e_655_, lean_object* v_a_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_){
_start:
{
lean_object* v_res_661_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_shouldAddAsStar(v_fName_654_, v_e_655_, v_a_656_, v_a_657_, v_a_658_, v_a_659_);
v_res_661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_661_, 0, _res.v0);
}
lean_dec(v_a_659_);
lean_dec_ref(v_a_658_);
lean_dec(v_a_657_);
lean_dec_ref(v_a_656_);
lean_dec_ref(v_e_655_);
lean_dec(v_fName_654_);
return v_res_661_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0(lean_object* v_e_664_, lean_object* v___y_665_, lean_object* v___y_666_){
_start:
{
uint8_t v___x_668_; 
v___x_668_ = l_Lean_Expr_hasLooseBVars(v_e_664_);
if (v___x_668_ == 0)
{
lean_object* v___x_669_; uint8_t v_tag_670_; 
v___x_669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_669_, 0, v_e_664_);
v_tag_670_ = 0;
struct lean_results_1 _res = {v___x_669_, v_tag_670_};
return _res;
}
else
{
uint8_t v___x_671_; uint8_t v___x_672_; 
v___x_671_ = 0;
v___x_672_ = l_Lean_Expr_isHeadBetaTarget(v_e_664_, v___x_671_);
if (v___x_672_ == 0)
{
lean_object* v___x_673_; uint8_t v_tag_674_; 
lean_dec_ref(v_e_664_);
v___x_673_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0___closed__0));
v_tag_674_ = 0;
struct lean_results_1 _res = {v___x_673_, v_tag_674_};
return _res;
}
else
{
lean_object* v___x_675_; lean_object* v___x_676_; uint8_t v_tag_677_; 
v___x_675_ = l_Lean_Expr_headBeta(v_e_664_);
lean_dec_ref(v_e_664_);
v___x_676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_676_, 0, v___x_675_);
v_tag_677_ = 0;
struct lean_results_1 _res = {v___x_676_, v_tag_677_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0___boxed(lean_object* v_e_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_){
_start:
{
lean_object* v_res_682_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0(v_e_678_, v___y_679_, v___y_680_);
v_res_682_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_682_, 0, _res.v0);
}
lean_dec(v___y_680_);
lean_dec_ref(v___y_679_);
return v_res_682_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__1(lean_object* v_e_683_, lean_object* v___y_684_, lean_object* v___y_685_){
_start:
{
lean_object* v___x_687_; uint8_t v_tag_688_; 
v___x_687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_687_, 0, v_e_683_);
v_tag_688_ = 0;
struct lean_results_1 _res = {v___x_687_, v_tag_688_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__1___boxed(lean_object* v_e_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_){
_start:
{
lean_object* v_res_693_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__1(v_e_689_, v___y_690_, v___y_691_);
v_res_693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_693_, 0, _res.v0);
}
lean_dec(v___y_691_);
lean_dec_ref(v___y_690_);
return v_res_693_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; 
v___x_694_ = lean_box(0);
v___x_695_ = l_Lean_interruptExceptionId;
v___x_696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_696_, 0, v___x_695_);
lean_ctor_set(v___x_696_, 1, v___x_694_);
return v___x_696_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg(){
_start:
{
lean_object* v___x_698_; uint8_t v_tag_699_; 
v___x_698_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg___closed__0);
v_tag_699_ = 1;
struct lean_results_1 _res = {v___x_698_, v_tag_699_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object* v___y_700_){
_start:
{
lean_object* v_res_701_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg();
v_res_701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_701_, 0, _res.v0);
}
return v_res_701_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_707_; lean_object* v___x_708_; 
v___x_707_ = l_Lean_maxRecDepthErrorMessage;
v___x_708_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_708_, 0, v___x_707_);
return v___x_708_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__4(void){
_start:
{
lean_object* v___x_709_; lean_object* v___x_710_; 
v___x_709_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__3);
v___x_710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_710_, 0, v___x_709_);
return v___x_710_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; 
v___x_711_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__4);
v___x_712_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__2));
v___x_713_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_713_, 0, v___x_712_);
lean_ctor_set(v___x_713_, 1, v___x_711_);
return v___x_713_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg(lean_object* v_ref_714_){
_start:
{
lean_object* v___x_716_; lean_object* v___x_717_; uint8_t v_tag_718_; 
v___x_716_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__5);
v___x_717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_717_, 0, v_ref_714_);
lean_ctor_set(v___x_717_, 1, v___x_716_);
v_tag_718_ = 1;
struct lean_results_1 _res = {v___x_717_, v_tag_718_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object* v_ref_719_, lean_object* v___y_720_){
_start:
{
lean_object* v_res_721_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_719_);
v_res_721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_721_, 0, _res.v0);
}
return v_res_721_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___redArg(lean_object* v_x_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_){
_start:
{
lean_object* v___y_728_; lean_object* v___y_732_; uint16_t v___y_733_; lean_object* v___y_734_; lean_object* v___y_735_; uint8_t v___y_736_; uint8_t v___y_737_; uint8_t v___y_738_; lean_object* v_toCold_743_; lean_object* v_currRecDepth_744_; lean_object* v_ref_745_; uint16_t v_optionFlags_746_; uint8_t v_suppressElabErrors_747_; uint8_t v_checkDeprecated_748_; uint8_t v_isRecordingDeps_749_; lean_object* v_maxRecDepth_750_; lean_object* v_cancelTk_x3f_751_; 
v_toCold_743_ = lean_ctor_get(v___y_724_, 0);
v_currRecDepth_744_ = lean_ctor_get(v___y_724_, 1);
v_ref_745_ = lean_ctor_get(v___y_724_, 2);
v_optionFlags_746_ = lean_ctor_get_uint16(v___y_724_, sizeof(void*)*3);
v_suppressElabErrors_747_ = lean_ctor_get_uint8(v___y_724_, sizeof(void*)*3 + 2);
v_checkDeprecated_748_ = lean_ctor_get_uint8(v___y_724_, sizeof(void*)*3 + 3);
v_isRecordingDeps_749_ = lean_ctor_get_uint8(v___y_724_, sizeof(void*)*3 + 4);
v_maxRecDepth_750_ = lean_ctor_get(v_toCold_743_, 3);
v_cancelTk_x3f_751_ = lean_ctor_get(v_toCold_743_, 10);
if (lean_obj_tag(v_cancelTk_x3f_751_) == 1)
{
lean_object* v_val_757_; uint8_t v___x_758_; 
v_val_757_ = lean_ctor_get(v_cancelTk_x3f_751_, 0);
v___x_758_ = l_IO_CancelToken_isSet(v_val_757_);
if (v___x_758_ == 0)
{
goto v___jp_752_;
}
else
{
lean_object* v___y_759_; uint8_t v___y_760_; uint8_t v_tag_761_; 
lean_dec_ref(v_x_722_);
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg();
v___y_759_ = _res.v0;
v___y_760_ = _res.v1;
}
v_tag_761_ = 1;
struct lean_results_1 _res = {v___y_759_, v_tag_761_};
return _res;
}
}
else
{
goto v___jp_752_;
}
v___jp_727_:
{
if (lean_ptr_tag(v___y_728_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_728_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_728_);
lean_dec_ref(v___y_728_);
return _res;
}
else
{
lean_object* v_a_729_; uint8_t v_tag_730_; 
v_a_729_ = lean_ctor_get(v___y_728_, 0);
lean_inc(v_a_729_);
lean_dec_ref_known(v___y_728_, 1);
v_tag_730_ = 1;
struct lean_results_1 _res = {v_a_729_, v_tag_730_};
return _res;
}
}
v___jp_731_:
{
lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; 
v___x_739_ = lean_unsigned_to_nat(1u);
v___x_740_ = lean_nat_add(v___y_732_, v___x_739_);
lean_inc_ref(v___y_734_);
v___x_741_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_741_, 0, v___y_734_);
lean_ctor_set(v___x_741_, 1, v___x_740_);
lean_ctor_set(v___x_741_, 2, v___y_735_);
lean_ctor_set_uint16(v___x_741_, sizeof(void*)*3, v___y_733_);
lean_ctor_set_uint8(v___x_741_, sizeof(void*)*3 + 2, v___y_736_);
lean_ctor_set_uint8(v___x_741_, sizeof(void*)*3 + 3, v___y_738_);
lean_ctor_set_uint8(v___x_741_, sizeof(void*)*3 + 4, v___y_737_);
lean_inc(v___y_725_);
lean_inc(v___y_723_);
v___x_742_ = lean_apply_4(v_x_722_, v___y_723_, v___x_741_, v___y_725_, lean_box(0));
v___y_728_ = v___x_742_;
goto v___jp_727_;
}
v___jp_752_:
{
lean_object* v___x_753_; uint8_t v___x_754_; 
v___x_753_ = lean_unsigned_to_nat(0u);
v___x_754_ = lean_nat_dec_eq(v_maxRecDepth_750_, v___x_753_);
if (v___x_754_ == 0)
{
uint8_t v___x_755_; 
v___x_755_ = lean_nat_dec_eq(v_currRecDepth_744_, v_maxRecDepth_750_);
if (v___x_755_ == 0)
{
lean_inc(v_ref_745_);
v___y_732_ = v_currRecDepth_744_;
v___y_733_ = v_optionFlags_746_;
v___y_734_ = v_toCold_743_;
v___y_735_ = v_ref_745_;
v___y_736_ = v_suppressElabErrors_747_;
v___y_737_ = v_isRecordingDeps_749_;
v___y_738_ = v_checkDeprecated_748_;
goto v___jp_731_;
}
else
{
lean_object* v___x_756_; 
lean_dec_ref(v_x_722_);
lean_inc(v_ref_745_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_745_);
v___x_756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_756_, 0, _res.v0);
}
v___y_728_ = v___x_756_;
goto v___jp_727_;
}
}
else
{
lean_inc(v_ref_745_);
v___y_732_ = v_currRecDepth_744_;
v___y_733_ = v_optionFlags_746_;
v___y_734_ = v_toCold_743_;
v___y_735_ = v_ref_745_;
v___y_736_ = v_suppressElabErrors_747_;
v___y_737_ = v_isRecordingDeps_749_;
v___y_738_ = v_checkDeprecated_748_;
goto v___jp_731_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_x_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_){
_start:
{
lean_object* v_res_767_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___redArg(v_x_762_, v___y_763_, v___y_764_, v___y_765_);
v_res_767_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_767_, 0, _res.v0);
}
lean_dec(v___y_765_);
lean_dec_ref(v___y_764_);
lean_dec(v___y_763_);
return v_res_767_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(lean_object* v_x_768_, lean_object* v_x_769_){
_start:
{
if (!lean_is_scalar(v_x_769_))
{
lean_object* v_key_770_; lean_object* v_value_771_; lean_object* v_tail_772_; lean_object* v___x_774_; uint8_t v_isShared_775_; uint8_t v_isSharedCheck_795_; 
v_key_770_ = lean_ctor_get(v_x_769_, 0);
v_value_771_ = lean_ctor_get(v_x_769_, 1);
v_tail_772_ = lean_ctor_get(v_x_769_, 2);
v_isSharedCheck_795_ = !lean_is_exclusive(v_x_769_);
if (v_isSharedCheck_795_ == 0)
{
v___x_774_ = v_x_769_;
v_isShared_775_ = v_isSharedCheck_795_;
goto v_resetjp_773_;
}
else
{
lean_inc(v_tail_772_);
lean_inc(v_value_771_);
lean_inc(v_key_770_);
lean_dec(v_x_769_);
v___x_774_ = lean_box(0);
v_isShared_775_ = v_isSharedCheck_795_;
goto v_resetjp_773_;
}
v_resetjp_773_:
{
lean_object* v___x_776_; uint64_t v___x_777_; uint64_t v___x_778_; uint64_t v___x_779_; uint64_t v_fold_780_; uint64_t v___x_781_; uint64_t v___x_782_; uint64_t v___x_783_; size_t v___x_784_; size_t v___x_785_; size_t v___x_786_; size_t v___x_787_; size_t v___x_788_; lean_object* v___x_789_; lean_object* v___x_791_; 
v___x_776_ = lean_array_get_size(v_x_768_);
v___x_777_ = l_Lean_ExprStructEq_hash(v_key_770_);
v___x_778_ = 32ULL;
v___x_779_ = lean_uint64_shift_right(v___x_777_, v___x_778_);
v_fold_780_ = lean_uint64_xor(v___x_777_, v___x_779_);
v___x_781_ = 16ULL;
v___x_782_ = lean_uint64_shift_right(v_fold_780_, v___x_781_);
v___x_783_ = lean_uint64_xor(v_fold_780_, v___x_782_);
v___x_784_ = lean_uint64_to_usize(v___x_783_);
v___x_785_ = lean_usize_of_nat(v___x_776_);
v___x_786_ = ((size_t)1ULL);
v___x_787_ = lean_usize_sub(v___x_785_, v___x_786_);
v___x_788_ = lean_usize_land(v___x_784_, v___x_787_);
v___x_789_ = lean_array_uget_borrowed(v_x_768_, v___x_788_);
lean_inc(v___x_789_);
if (v_isShared_775_ == 0)
{
lean_ctor_set(v___x_774_, 2, v___x_789_);
v___x_791_ = v___x_774_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v_key_770_);
lean_ctor_set(v_reuseFailAlloc_794_, 1, v_value_771_);
lean_ctor_set(v_reuseFailAlloc_794_, 2, v___x_789_);
v___x_791_ = v_reuseFailAlloc_794_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
lean_object* v___x_792_; 
v___x_792_ = lean_array_uset(v_x_768_, v___x_788_, v___x_791_);
v_x_768_ = v___x_792_;
v_x_769_ = v_tail_772_;
goto _start;
}
}
}
else
{
return v_x_768_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(lean_object* v_i_796_, lean_object* v_source_797_, lean_object* v_target_798_){
_start:
{
lean_object* v___x_799_; uint8_t v___x_800_; 
v___x_799_ = lean_array_get_size(v_source_797_);
v___x_800_ = lean_nat_dec_lt(v_i_796_, v___x_799_);
if (v___x_800_ == 0)
{
lean_dec_ref(v_source_797_);
lean_dec(v_i_796_);
return v_target_798_;
}
else
{
lean_object* v_xs_801_; lean_object* v_es_802_; lean_object* v___x_803_; lean_object* v_source_804_; lean_object* v_target_805_; lean_object* v___x_806_; lean_object* v___x_807_; 
v_xs_801_ = lean_ensure_exclusive_array(v_source_797_);
v_es_802_ = lean_array_fget_borrowed(v_xs_801_, v_i_796_);
v___x_803_ = lean_box(0);
v_source_804_ = lean_array_fset_exclusive_no_dec(v_xs_801_, v_i_796_, v___x_803_);
v_target_805_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_target_798_, v_es_802_);
v___x_806_ = lean_unsigned_to_nat(1u);
v___x_807_ = lean_nat_add(v_i_796_, v___x_806_);
lean_dec(v_i_796_);
v_i_796_ = v___x_807_;
v_source_797_ = v_source_804_;
v_target_798_ = v_target_805_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10___redArg(lean_object* v_data_809_){
_start:
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v_nbuckets_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; 
v___x_810_ = lean_array_get_size(v_data_809_);
v___x_811_ = lean_unsigned_to_nat(2u);
v_nbuckets_812_ = lean_nat_mul(v___x_810_, v___x_811_);
v___x_813_ = lean_unsigned_to_nat(0u);
v___x_814_ = lean_box(0);
v___x_815_ = lean_mk_array(v_nbuckets_812_, v___x_814_);
v___x_816_ = lean_array_propagate_mark(v_data_809_, v___x_815_);
v___x_817_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v___x_813_, v_data_809_, v___x_816_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11___redArg(lean_object* v_a_818_, lean_object* v_b_819_, lean_object* v_x_820_){
_start:
{
if (!lean_is_scalar(v_x_820_))
{
lean_object* v_key_821_; lean_object* v_value_822_; lean_object* v_tail_823_; lean_object* v___x_825_; uint8_t v_isShared_826_; uint8_t v_isSharedCheck_835_; 
v_key_821_ = lean_ctor_get(v_x_820_, 0);
v_value_822_ = lean_ctor_get(v_x_820_, 1);
v_tail_823_ = lean_ctor_get(v_x_820_, 2);
v_isSharedCheck_835_ = !lean_is_exclusive(v_x_820_);
if (v_isSharedCheck_835_ == 0)
{
v___x_825_ = v_x_820_;
v_isShared_826_ = v_isSharedCheck_835_;
goto v_resetjp_824_;
}
else
{
lean_inc(v_tail_823_);
lean_inc(v_value_822_);
lean_inc(v_key_821_);
lean_dec(v_x_820_);
v___x_825_ = lean_box(0);
v_isShared_826_ = v_isSharedCheck_835_;
goto v_resetjp_824_;
}
v_resetjp_824_:
{
uint8_t v___x_827_; 
v___x_827_ = l_Lean_ExprStructEq_beq(v_key_821_, v_a_818_);
if (v___x_827_ == 0)
{
lean_object* v___x_828_; lean_object* v___x_830_; 
v___x_828_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11___redArg(v_a_818_, v_b_819_, v_tail_823_);
if (v_isShared_826_ == 0)
{
lean_ctor_set(v___x_825_, 2, v___x_828_);
v___x_830_ = v___x_825_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_831_; 
v_reuseFailAlloc_831_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_831_, 0, v_key_821_);
lean_ctor_set(v_reuseFailAlloc_831_, 1, v_value_822_);
lean_ctor_set(v_reuseFailAlloc_831_, 2, v___x_828_);
v___x_830_ = v_reuseFailAlloc_831_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
return v___x_830_;
}
}
else
{
lean_object* v___x_833_; 
lean_dec(v_value_822_);
lean_dec(v_key_821_);
if (v_isShared_826_ == 0)
{
lean_ctor_set(v___x_825_, 1, v_b_819_);
lean_ctor_set(v___x_825_, 0, v_a_818_);
v___x_833_ = v___x_825_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v_a_818_);
lean_ctor_set(v_reuseFailAlloc_834_, 1, v_b_819_);
lean_ctor_set(v_reuseFailAlloc_834_, 2, v_tail_823_);
v___x_833_ = v_reuseFailAlloc_834_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
return v___x_833_;
}
}
}
}
else
{
lean_dec(v_b_819_);
lean_dec_ref(v_a_818_);
return v_x_820_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg(lean_object* v_a_836_, lean_object* v_x_837_){
_start:
{
if (!lean_is_scalar(v_x_837_))
{
lean_object* v_key_839_; lean_object* v_tail_840_; uint8_t v___x_841_; 
v_key_839_ = lean_ctor_get(v_x_837_, 0);
v_tail_840_ = lean_ctor_get(v_x_837_, 2);
v___x_841_ = l_Lean_ExprStructEq_beq(v_key_839_, v_a_836_);
if (v___x_841_ == 0)
{
v_x_837_ = v_tail_840_;
goto _start;
}
else
{
return v___x_841_;
}
}
else
{
uint8_t v___x_838_; 
v___x_838_ = 0;
return v___x_838_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg___boxed(lean_object* v_a_843_, lean_object* v_x_844_){
_start:
{
uint8_t v_res_845_; lean_object* v_r_846_; 
v_res_845_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg(v_a_843_, v_x_844_);
lean_dec(v_x_844_);
lean_dec_ref(v_a_843_);
v_r_846_ = lean_box(v_res_845_);
return v_r_846_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5___redArg(lean_object* v_m_847_, lean_object* v_a_848_, lean_object* v_b_849_){
_start:
{
lean_object* v_size_850_; lean_object* v_buckets_851_; lean_object* v___x_853_; uint8_t v_isShared_854_; uint8_t v_isSharedCheck_894_; 
v_size_850_ = lean_ctor_get(v_m_847_, 0);
v_buckets_851_ = lean_ctor_get(v_m_847_, 1);
v_isSharedCheck_894_ = !lean_is_exclusive(v_m_847_);
if (v_isSharedCheck_894_ == 0)
{
v___x_853_ = v_m_847_;
v_isShared_854_ = v_isSharedCheck_894_;
goto v_resetjp_852_;
}
else
{
lean_inc(v_buckets_851_);
lean_inc(v_size_850_);
lean_dec(v_m_847_);
v___x_853_ = lean_box(0);
v_isShared_854_ = v_isSharedCheck_894_;
goto v_resetjp_852_;
}
v_resetjp_852_:
{
lean_object* v___x_855_; uint64_t v___x_856_; uint64_t v___x_857_; uint64_t v___x_858_; uint64_t v_fold_859_; uint64_t v___x_860_; uint64_t v___x_861_; uint64_t v___x_862_; size_t v___x_863_; size_t v___x_864_; size_t v___x_865_; size_t v___x_866_; size_t v___x_867_; lean_object* v_bkt_868_; uint8_t v___x_869_; 
v___x_855_ = lean_array_get_size(v_buckets_851_);
v___x_856_ = l_Lean_ExprStructEq_hash(v_a_848_);
v___x_857_ = 32ULL;
v___x_858_ = lean_uint64_shift_right(v___x_856_, v___x_857_);
v_fold_859_ = lean_uint64_xor(v___x_856_, v___x_858_);
v___x_860_ = 16ULL;
v___x_861_ = lean_uint64_shift_right(v_fold_859_, v___x_860_);
v___x_862_ = lean_uint64_xor(v_fold_859_, v___x_861_);
v___x_863_ = lean_uint64_to_usize(v___x_862_);
v___x_864_ = lean_usize_of_nat(v___x_855_);
v___x_865_ = ((size_t)1ULL);
v___x_866_ = lean_usize_sub(v___x_864_, v___x_865_);
v___x_867_ = lean_usize_land(v___x_863_, v___x_866_);
v_bkt_868_ = lean_array_uget_borrowed(v_buckets_851_, v___x_867_);
v___x_869_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg(v_a_848_, v_bkt_868_);
if (v___x_869_ == 0)
{
lean_object* v___x_870_; lean_object* v_size_x27_871_; lean_object* v___x_872_; lean_object* v_buckets_x27_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; uint8_t v___x_879_; 
v___x_870_ = lean_unsigned_to_nat(1u);
v_size_x27_871_ = lean_nat_add(v_size_850_, v___x_870_);
lean_dec(v_size_850_);
lean_inc(v_bkt_868_);
v___x_872_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_872_, 0, v_a_848_);
lean_ctor_set(v___x_872_, 1, v_b_849_);
lean_ctor_set(v___x_872_, 2, v_bkt_868_);
v_buckets_x27_873_ = lean_array_uset(v_buckets_851_, v___x_867_, v___x_872_);
v___x_874_ = lean_unsigned_to_nat(4u);
v___x_875_ = lean_nat_mul(v_size_x27_871_, v___x_874_);
v___x_876_ = lean_unsigned_to_nat(3u);
v___x_877_ = lean_nat_div(v___x_875_, v___x_876_);
lean_dec(v___x_875_);
v___x_878_ = lean_array_get_size(v_buckets_x27_873_);
v___x_879_ = lean_nat_dec_le(v___x_877_, v___x_878_);
lean_dec(v___x_877_);
if (v___x_879_ == 0)
{
lean_object* v_val_880_; lean_object* v___x_882_; 
v_val_880_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10___redArg(v_buckets_x27_873_);
if (v_isShared_854_ == 0)
{
lean_ctor_set(v___x_853_, 1, v_val_880_);
lean_ctor_set(v___x_853_, 0, v_size_x27_871_);
v___x_882_ = v___x_853_;
goto v_reusejp_881_;
}
else
{
lean_object* v_reuseFailAlloc_883_; 
v_reuseFailAlloc_883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_883_, 0, v_size_x27_871_);
lean_ctor_set(v_reuseFailAlloc_883_, 1, v_val_880_);
v___x_882_ = v_reuseFailAlloc_883_;
goto v_reusejp_881_;
}
v_reusejp_881_:
{
return v___x_882_;
}
}
else
{
lean_object* v___x_885_; 
if (v_isShared_854_ == 0)
{
lean_ctor_set(v___x_853_, 1, v_buckets_x27_873_);
lean_ctor_set(v___x_853_, 0, v_size_x27_871_);
v___x_885_ = v___x_853_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_886_; 
v_reuseFailAlloc_886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_886_, 0, v_size_x27_871_);
lean_ctor_set(v_reuseFailAlloc_886_, 1, v_buckets_x27_873_);
v___x_885_ = v_reuseFailAlloc_886_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
return v___x_885_;
}
}
}
else
{
lean_object* v___x_887_; lean_object* v_buckets_x27_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_892_; 
lean_inc(v_bkt_868_);
v___x_887_ = lean_box(0);
v_buckets_x27_888_ = lean_array_uset(v_buckets_851_, v___x_867_, v___x_887_);
v___x_889_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11___redArg(v_a_848_, v_b_849_, v_bkt_868_);
v___x_890_ = lean_array_uset(v_buckets_x27_888_, v___x_867_, v___x_889_);
if (v_isShared_854_ == 0)
{
lean_ctor_set(v___x_853_, 1, v___x_890_);
v___x_892_ = v___x_853_;
goto v_reusejp_891_;
}
else
{
lean_object* v_reuseFailAlloc_893_; 
v_reuseFailAlloc_893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_893_, 0, v_size_850_);
lean_ctor_set(v_reuseFailAlloc_893_, 1, v___x_890_);
v___x_892_ = v_reuseFailAlloc_893_;
goto v_reusejp_891_;
}
v_reusejp_891_:
{
return v___x_892_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__2(lean_object* v_a_895_, lean_object* v_e_896_, lean_object* v_a_897_){
_start:
{
lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; 
v___x_899_ = lean_st_ref_take(v_a_895_);
v___x_900_ = lean_box(0);
v___x_901_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5___redArg(v___x_899_, v_e_896_, v_a_897_);
v___x_902_ = lean_st_ref_put(v_a_895_, v___x_901_);
return v___x_900_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__2___boxed(lean_object* v_a_903_, lean_object* v_e_904_, lean_object* v_a_905_, lean_object* v___y_906_){
_start:
{
lean_object* v_res_907_; 
v_res_907_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__2(v_a_903_, v_e_904_, v_a_905_);
lean_dec(v_a_903_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_908_, lean_object* v_x_909_){
_start:
{
if (!lean_is_scalar(v_x_909_))
{
lean_object* v_key_911_; lean_object* v_value_912_; lean_object* v_tail_913_; uint8_t v___x_914_; 
v_key_911_ = lean_ctor_get(v_x_909_, 0);
v_value_912_ = lean_ctor_get(v_x_909_, 1);
v_tail_913_ = lean_ctor_get(v_x_909_, 2);
v___x_914_ = l_Lean_ExprStructEq_beq(v_key_911_, v_a_908_);
if (v___x_914_ == 0)
{
v_x_909_ = v_tail_913_;
goto _start;
}
else
{
lean_object* v___x_916_; 
lean_inc(v_value_912_);
v___x_916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_916_, 0, v_value_912_);
return v___x_916_;
}
}
else
{
lean_object* v___x_910_; 
v___x_910_ = lean_box(0);
return v___x_910_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_917_, lean_object* v_x_918_){
_start:
{
lean_object* v_res_919_; 
v_res_919_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg(v_a_917_, v_x_918_);
lean_dec(v_x_918_);
lean_dec_ref(v_a_917_);
return v_res_919_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg(lean_object* v_m_920_, lean_object* v_a_921_){
_start:
{
lean_object* v_buckets_922_; lean_object* v___x_923_; uint64_t v___x_924_; uint64_t v___x_925_; uint64_t v___x_926_; uint64_t v_fold_927_; uint64_t v___x_928_; uint64_t v___x_929_; uint64_t v___x_930_; size_t v___x_931_; size_t v___x_932_; size_t v___x_933_; size_t v___x_934_; size_t v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
v_buckets_922_ = lean_ctor_get(v_m_920_, 1);
v___x_923_ = lean_array_get_size(v_buckets_922_);
v___x_924_ = l_Lean_ExprStructEq_hash(v_a_921_);
v___x_925_ = 32ULL;
v___x_926_ = lean_uint64_shift_right(v___x_924_, v___x_925_);
v_fold_927_ = lean_uint64_xor(v___x_924_, v___x_926_);
v___x_928_ = 16ULL;
v___x_929_ = lean_uint64_shift_right(v_fold_927_, v___x_928_);
v___x_930_ = lean_uint64_xor(v_fold_927_, v___x_929_);
v___x_931_ = lean_uint64_to_usize(v___x_930_);
v___x_932_ = lean_usize_of_nat(v___x_923_);
v___x_933_ = ((size_t)1ULL);
v___x_934_ = lean_usize_sub(v___x_932_, v___x_933_);
v___x_935_ = lean_usize_land(v___x_931_, v___x_934_);
v___x_936_ = lean_array_uget_borrowed(v_buckets_922_, v___x_935_);
v___x_937_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg(v_a_921_, v___x_936_);
return v___x_937_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_938_, lean_object* v_a_939_){
_start:
{
lean_object* v_res_940_; 
v_res_940_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg(v_m_938_, v_a_939_);
lean_dec_ref(v_a_939_);
lean_dec_ref(v_m_938_);
return v_res_940_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0(lean_object* v_00_u03b1_941_, lean_object* v_x_942_, lean_object* v___y_943_, lean_object* v___y_944_){
_start:
{
lean_object* v___x_946_; uint8_t v_tag_947_; 
v___x_946_ = lean_apply_1(v_x_942_, lean_box(0));
v_tag_947_ = 0;
struct lean_results_1 _res = {v___x_946_, v_tag_947_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0___boxed(lean_object* v_00_u03b1_948_, lean_object* v_x_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_){
_start:
{
lean_object* v_res_953_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0(v_00_u03b1_948_, v_x_949_, v___y_950_, v___y_951_);
v_res_953_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_953_, 0, _res.v0);
}
lean_dec(v___y_951_);
lean_dec_ref(v___y_950_);
return v_res_953_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__3(lean_object* v_pre_955_, lean_object* v_post_956_, size_t v_sz_957_, size_t v_i_958_, lean_object* v_bs_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_){
_start:
{
uint8_t v___x_964_; 
v___x_964_ = lean_usize_dec_lt(v_i_958_, v_sz_957_);
if (v___x_964_ == 0)
{
uint8_t v_tag_965_; 
lean_dec_ref(v_post_956_);
lean_dec_ref(v_pre_955_);
v_tag_965_ = 0;
struct lean_results_1 _res = {v_bs_959_, v_tag_965_};
return _res;
}
else
{
lean_object* v_v_966_; lean_object* v___x_967_; lean_object* v_bs_x27_968_; lean_object* v___y_969_; uint8_t v___y_970_; 
v_v_966_ = lean_array_uget(v_bs_959_, v_i_958_);
v___x_967_ = lean_unsigned_to_nat(0u);
v_bs_x27_968_ = lean_array_uset(v_bs_959_, v_i_958_, v___x_967_);
lean_inc_ref(v_post_956_);
lean_inc_ref(v_pre_955_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_955_, v_post_956_, v_v_966_, v___y_960_, v___y_961_, v___y_962_);
v___y_969_ = _res.v0;
v___y_970_ = _res.v1;
}
if (v___y_970_ == 0)
{
size_t v___x_971_; size_t v___x_972_; lean_object* v___x_973_; 
v___x_971_ = ((size_t)1ULL);
v___x_972_ = lean_usize_add(v_i_958_, v___x_971_);
v___x_973_ = lean_array_uset(v_bs_x27_968_, v_i_958_, v___y_969_);
v_i_958_ = v___x_972_;
v_bs_959_ = v___x_973_;
goto _start;
}
else
{
uint8_t v_tag_976_; 
lean_dec_ref(v_bs_x27_968_);
lean_dec_ref(v_post_956_);
lean_dec_ref(v_pre_955_);
v_tag_976_ = 1;
struct lean_results_1 _res = {v___y_969_, v_tag_976_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1(lean_object* v___x_979_, lean_object* v_pre_980_, lean_object* v_e_981_, lean_object* v_post_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_){
_start:
{
lean_object* v___y_987_; uint8_t v___y_988_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_979_, v___y_984_, v___y_985_);
v___y_987_ = _res.v0;
v___y_988_ = _res.v1;
}
if (v___y_988_ == 0)
{
lean_object* v___x_989_; 
lean_dec(v___y_987_);
lean_inc_ref(v_pre_980_);
lean_inc(v___y_985_);
lean_inc_ref(v___y_984_);
lean_inc_ref(v_e_981_);
v___x_989_ = lean_apply_4(v_pre_980_, v_e_981_, v___y_984_, v___y_985_, lean_box(0));
if (lean_ptr_tag(v___x_989_) == 0)
{
lean_object* v_a_990_; lean_object* v___y_992_; lean_object* v_f_993_; lean_object* v_args_994_; lean_object* v___y_1006_; 
v_a_990_ = lean_ctor_get(v___x_989_, 0);
lean_inc(v_a_990_);
lean_dec_ref_known(v___x_989_, 1);
switch(lean_obj_tag(v_a_990_))
{
case 0:
{
lean_object* v_e_1122_; uint8_t v_tag_1123_; 
lean_dec_ref(v_post_982_);
lean_dec_ref(v_e_981_);
lean_dec_ref(v_pre_980_);
v_e_1122_ = lean_ctor_get(v_a_990_, 0);
lean_inc_ref(v_e_1122_);
lean_dec_ref_known(v_a_990_, 1);
v_tag_1123_ = 0;
struct lean_results_1 _res = {v_e_1122_, v_tag_1123_};
return _res;
}
case 1:
{
lean_object* v_e_1124_; lean_object* v___y_1125_; uint8_t v___y_1126_; 
lean_dec_ref(v_e_981_);
v_e_1124_ = lean_ctor_get(v_a_990_, 0);
lean_inc_ref(v_e_1124_);
lean_dec_ref_known(v_a_990_, 1);
lean_inc_ref(v_post_982_);
lean_inc_ref(v_pre_980_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_980_, v_post_982_, v_e_1124_, v___y_983_, v___y_984_, v___y_985_);
v___y_1125_ = _res.v0;
v___y_1126_ = _res.v1;
}
if (v___y_1126_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___y_1125_, v___y_983_, v___y_984_, v___y_985_);
}
else
{
lean_dec_ref(v_post_982_);
lean_dec_ref(v_pre_980_);
struct lean_results_1 _res = {v___y_1125_, v___y_1126_};
return _res;
}
}
case 2:
{
lean_object* v_e_x3f_1129_; 
v_e_x3f_1129_ = lean_ctor_get(v_a_990_, 0);
lean_inc(v_e_x3f_1129_);
lean_dec_ref_known(v_a_990_, 1);
if (!lean_is_scalar(v_e_x3f_1129_))
{
lean_object* v_val_1130_; 
lean_dec_ref(v_e_981_);
v_val_1130_ = lean_ctor_get(v_e_x3f_1129_, 0);
lean_inc(v_val_1130_);
lean_dec_ref_known(v_e_x3f_1129_, 1);
v___y_1006_ = v_val_1130_;
goto v___jp_1005_;
}
else
{
v___y_1006_ = v_e_981_;
goto v___jp_1005_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_991_:
{
lean_object* v___y_995_; uint8_t v___y_996_; 
lean_inc_ref(v_post_982_);
lean_inc_ref(v_pre_980_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_980_, v_post_982_, v_f_993_, v___y_983_, v___y_984_, v___y_985_);
v___y_995_ = _res.v0;
v___y_996_ = _res.v1;
}
if (v___y_996_ == 0)
{
size_t v_sz_997_; size_t v___x_998_; lean_object* v___y_999_; uint8_t v___y_1000_; 
v_sz_997_ = lean_array_size(v_args_994_);
v___x_998_ = ((size_t)0ULL);
lean_inc_ref(v_post_982_);
lean_inc_ref(v_pre_980_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__3(v_pre_980_, v_post_982_, v_sz_997_, v___x_998_, v_args_994_, v___y_983_, v___y_984_, v___y_985_);
v___y_999_ = _res.v0;
v___y_1000_ = _res.v1;
}
if (v___y_1000_ == 0)
{
lean_object* v___x_1001_; 
v___x_1001_ = l_Lean_Expr_updateAppN(v___y_992_, v___y_995_, v___y_999_);
lean_dec(v___y_999_);
lean_dec_ref(v___y_992_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___x_1001_, v___y_983_, v___y_984_, v___y_985_);
}
else
{
uint8_t v_tag_1004_; 
lean_dec(v___y_995_);
lean_dec_ref(v___y_992_);
lean_dec_ref(v_post_982_);
lean_dec_ref(v_pre_980_);
v_tag_1004_ = 1;
struct lean_results_1 _res = {v___y_999_, v_tag_1004_};
return _res;
}
}
else
{
lean_dec_ref(v_args_994_);
lean_dec_ref(v___y_992_);
lean_dec_ref(v_post_982_);
lean_dec_ref(v_pre_980_);
struct lean_results_1 _res = {v___y_995_, v___y_996_};
return _res;
}
}
v___jp_1005_:
{
switch(lean_ptr_tag(v___y_1006_))
{
case 7:
{
lean_object* v_binderName_1007_; lean_object* v_binderType_1008_; lean_object* v_body_1009_; uint8_t v_binderInfo_1010_; lean_object* v___y_1011_; uint8_t v___y_1012_; 
v_binderName_1007_ = lean_ctor_get(v___y_1006_, 0);
v_binderType_1008_ = lean_ctor_get(v___y_1006_, 1);
v_body_1009_ = lean_ctor_get(v___y_1006_, 2);
v_binderInfo_1010_ = lean_ctor_get_uint8(v___y_1006_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1008_);
lean_inc_ref(v_post_982_);
lean_inc_ref(v_pre_980_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_980_, v_post_982_, v_binderType_1008_, v___y_983_, v___y_984_, v___y_985_);
v___y_1011_ = _res.v0;
v___y_1012_ = _res.v1;
}
if (v___y_1012_ == 0)
{
lean_object* v___y_1013_; uint8_t v___y_1014_; 
lean_inc_ref(v_body_1009_);
lean_inc_ref(v_post_982_);
lean_inc_ref(v_pre_980_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_980_, v_post_982_, v_body_1009_, v___y_983_, v___y_984_, v___y_985_);
v___y_1013_ = _res.v0;
v___y_1014_ = _res.v1;
}
if (v___y_1014_ == 0)
{
size_t v___x_1015_; size_t v___x_1016_; uint8_t v___x_1017_; 
v___x_1015_ = lean_ptr_addr(v_binderType_1008_);
v___x_1016_ = lean_ptr_addr(v___y_1011_);
v___x_1017_ = lean_usize_dec_eq(v___x_1015_, v___x_1016_);
if (v___x_1017_ == 0)
{
lean_object* v___x_1018_; 
lean_inc(v_binderName_1007_);
lean_dec_ref_known(v___y_1006_, 3);
v___x_1018_ = l_Lean_Expr_forallE___override(v_binderName_1007_, v___y_1011_, v___y_1013_, v_binderInfo_1010_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___x_1018_, v___y_983_, v___y_984_, v___y_985_);
}
else
{
size_t v___x_1021_; size_t v___x_1022_; uint8_t v___x_1023_; 
v___x_1021_ = lean_ptr_addr(v_body_1009_);
v___x_1022_ = lean_ptr_addr(v___y_1013_);
v___x_1023_ = lean_usize_dec_eq(v___x_1021_, v___x_1022_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; 
lean_inc(v_binderName_1007_);
lean_dec_ref_known(v___y_1006_, 3);
v___x_1024_ = l_Lean_Expr_forallE___override(v_binderName_1007_, v___y_1011_, v___y_1013_, v_binderInfo_1010_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___x_1024_, v___y_983_, v___y_984_, v___y_985_);
}
else
{
uint8_t v___x_1027_; 
v___x_1027_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1010_, v_binderInfo_1010_);
if (v___x_1027_ == 0)
{
lean_object* v___x_1028_; 
lean_inc(v_binderName_1007_);
lean_dec_ref_known(v___y_1006_, 3);
v___x_1028_ = l_Lean_Expr_forallE___override(v_binderName_1007_, v___y_1011_, v___y_1013_, v_binderInfo_1010_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___x_1028_, v___y_983_, v___y_984_, v___y_985_);
}
else
{
lean_dec(v___y_1013_);
lean_dec(v___y_1011_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___y_1006_, v___y_983_, v___y_984_, v___y_985_);
}
}
}
}
else
{
lean_dec(v___y_1011_);
lean_dec_ref_known(v___y_1006_, 3);
lean_dec_ref(v_post_982_);
lean_dec_ref(v_pre_980_);
struct lean_results_1 _res = {v___y_1013_, v___y_1014_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_1006_, 3);
lean_dec_ref(v_post_982_);
lean_dec_ref(v_pre_980_);
struct lean_results_1 _res = {v___y_1011_, v___y_1012_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_1033_; lean_object* v_binderType_1034_; lean_object* v_body_1035_; uint8_t v_binderInfo_1036_; lean_object* v___y_1037_; uint8_t v___y_1038_; 
v_binderName_1033_ = lean_ctor_get(v___y_1006_, 0);
v_binderType_1034_ = lean_ctor_get(v___y_1006_, 1);
v_body_1035_ = lean_ctor_get(v___y_1006_, 2);
v_binderInfo_1036_ = lean_ctor_get_uint8(v___y_1006_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1034_);
lean_inc_ref(v_post_982_);
lean_inc_ref(v_pre_980_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_980_, v_post_982_, v_binderType_1034_, v___y_983_, v___y_984_, v___y_985_);
v___y_1037_ = _res.v0;
v___y_1038_ = _res.v1;
}
if (v___y_1038_ == 0)
{
lean_object* v___y_1039_; uint8_t v___y_1040_; 
lean_inc_ref(v_body_1035_);
lean_inc_ref(v_post_982_);
lean_inc_ref(v_pre_980_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_980_, v_post_982_, v_body_1035_, v___y_983_, v___y_984_, v___y_985_);
v___y_1039_ = _res.v0;
v___y_1040_ = _res.v1;
}
if (v___y_1040_ == 0)
{
size_t v___x_1041_; size_t v___x_1042_; uint8_t v___x_1043_; 
v___x_1041_ = lean_ptr_addr(v_binderType_1034_);
v___x_1042_ = lean_ptr_addr(v___y_1037_);
v___x_1043_ = lean_usize_dec_eq(v___x_1041_, v___x_1042_);
if (v___x_1043_ == 0)
{
lean_object* v___x_1044_; 
lean_inc(v_binderName_1033_);
lean_dec_ref_known(v___y_1006_, 3);
v___x_1044_ = l_Lean_Expr_lam___override(v_binderName_1033_, v___y_1037_, v___y_1039_, v_binderInfo_1036_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___x_1044_, v___y_983_, v___y_984_, v___y_985_);
}
else
{
size_t v___x_1047_; size_t v___x_1048_; uint8_t v___x_1049_; 
v___x_1047_ = lean_ptr_addr(v_body_1035_);
v___x_1048_ = lean_ptr_addr(v___y_1039_);
v___x_1049_ = lean_usize_dec_eq(v___x_1047_, v___x_1048_);
if (v___x_1049_ == 0)
{
lean_object* v___x_1050_; 
lean_inc(v_binderName_1033_);
lean_dec_ref_known(v___y_1006_, 3);
v___x_1050_ = l_Lean_Expr_lam___override(v_binderName_1033_, v___y_1037_, v___y_1039_, v_binderInfo_1036_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___x_1050_, v___y_983_, v___y_984_, v___y_985_);
}
else
{
uint8_t v___x_1053_; 
v___x_1053_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1036_, v_binderInfo_1036_);
if (v___x_1053_ == 0)
{
lean_object* v___x_1054_; 
lean_inc(v_binderName_1033_);
lean_dec_ref_known(v___y_1006_, 3);
v___x_1054_ = l_Lean_Expr_lam___override(v_binderName_1033_, v___y_1037_, v___y_1039_, v_binderInfo_1036_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___x_1054_, v___y_983_, v___y_984_, v___y_985_);
}
else
{
lean_dec(v___y_1039_);
lean_dec(v___y_1037_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___y_1006_, v___y_983_, v___y_984_, v___y_985_);
}
}
}
}
else
{
lean_dec(v___y_1037_);
lean_dec_ref_known(v___y_1006_, 3);
lean_dec_ref(v_post_982_);
lean_dec_ref(v_pre_980_);
struct lean_results_1 _res = {v___y_1039_, v___y_1040_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_1006_, 3);
lean_dec_ref(v_post_982_);
lean_dec_ref(v_pre_980_);
struct lean_results_1 _res = {v___y_1037_, v___y_1038_};
return _res;
}
}
case 8:
{
lean_object* v_declName_1059_; lean_object* v_type_1060_; lean_object* v_value_1061_; lean_object* v_body_1062_; uint8_t v_nondep_1063_; lean_object* v___y_1064_; uint8_t v___y_1065_; 
v_declName_1059_ = lean_ctor_get(v___y_1006_, 0);
v_type_1060_ = lean_ctor_get(v___y_1006_, 1);
v_value_1061_ = lean_ctor_get(v___y_1006_, 2);
v_body_1062_ = lean_ctor_get(v___y_1006_, 3);
v_nondep_1063_ = lean_ctor_get_uint8(v___y_1006_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_1060_);
lean_inc_ref(v_post_982_);
lean_inc_ref(v_pre_980_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_980_, v_post_982_, v_type_1060_, v___y_983_, v___y_984_, v___y_985_);
v___y_1064_ = _res.v0;
v___y_1065_ = _res.v1;
}
if (v___y_1065_ == 0)
{
lean_object* v___y_1066_; uint8_t v___y_1067_; 
lean_inc_ref(v_value_1061_);
lean_inc_ref(v_post_982_);
lean_inc_ref(v_pre_980_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_980_, v_post_982_, v_value_1061_, v___y_983_, v___y_984_, v___y_985_);
v___y_1066_ = _res.v0;
v___y_1067_ = _res.v1;
}
if (v___y_1067_ == 0)
{
lean_object* v___y_1068_; uint8_t v___y_1069_; 
lean_inc_ref(v_body_1062_);
lean_inc_ref(v_post_982_);
lean_inc_ref(v_pre_980_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_980_, v_post_982_, v_body_1062_, v___y_983_, v___y_984_, v___y_985_);
v___y_1068_ = _res.v0;
v___y_1069_ = _res.v1;
}
if (v___y_1069_ == 0)
{
size_t v___x_1070_; size_t v___x_1071_; uint8_t v___x_1072_; 
v___x_1070_ = lean_ptr_addr(v_type_1060_);
v___x_1071_ = lean_ptr_addr(v___y_1064_);
v___x_1072_ = lean_usize_dec_eq(v___x_1070_, v___x_1071_);
if (v___x_1072_ == 0)
{
lean_object* v___x_1073_; 
lean_inc(v_declName_1059_);
lean_dec_ref_known(v___y_1006_, 4);
v___x_1073_ = l_Lean_Expr_letE___override(v_declName_1059_, v___y_1064_, v___y_1066_, v___y_1068_, v_nondep_1063_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___x_1073_, v___y_983_, v___y_984_, v___y_985_);
}
else
{
size_t v___x_1076_; size_t v___x_1077_; uint8_t v___x_1078_; 
v___x_1076_ = lean_ptr_addr(v_value_1061_);
v___x_1077_ = lean_ptr_addr(v___y_1066_);
v___x_1078_ = lean_usize_dec_eq(v___x_1076_, v___x_1077_);
if (v___x_1078_ == 0)
{
lean_object* v___x_1079_; 
lean_inc(v_declName_1059_);
lean_dec_ref_known(v___y_1006_, 4);
v___x_1079_ = l_Lean_Expr_letE___override(v_declName_1059_, v___y_1064_, v___y_1066_, v___y_1068_, v_nondep_1063_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___x_1079_, v___y_983_, v___y_984_, v___y_985_);
}
else
{
size_t v___x_1082_; size_t v___x_1083_; uint8_t v___x_1084_; 
v___x_1082_ = lean_ptr_addr(v_body_1062_);
v___x_1083_ = lean_ptr_addr(v___y_1068_);
v___x_1084_ = lean_usize_dec_eq(v___x_1082_, v___x_1083_);
if (v___x_1084_ == 0)
{
lean_object* v___x_1085_; 
lean_inc(v_declName_1059_);
lean_dec_ref_known(v___y_1006_, 4);
v___x_1085_ = l_Lean_Expr_letE___override(v_declName_1059_, v___y_1064_, v___y_1066_, v___y_1068_, v_nondep_1063_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___x_1085_, v___y_983_, v___y_984_, v___y_985_);
}
else
{
lean_dec(v___y_1068_);
lean_dec(v___y_1066_);
lean_dec(v___y_1064_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___y_1006_, v___y_983_, v___y_984_, v___y_985_);
}
}
}
}
else
{
lean_dec(v___y_1066_);
lean_dec(v___y_1064_);
lean_dec_ref_known(v___y_1006_, 4);
lean_dec_ref(v_post_982_);
lean_dec_ref(v_pre_980_);
struct lean_results_1 _res = {v___y_1068_, v___y_1069_};
return _res;
}
}
else
{
lean_dec(v___y_1064_);
lean_dec_ref_known(v___y_1006_, 4);
lean_dec_ref(v_post_982_);
lean_dec_ref(v_pre_980_);
struct lean_results_1 _res = {v___y_1066_, v___y_1067_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_1006_, 4);
lean_dec_ref(v_post_982_);
lean_dec_ref(v_pre_980_);
struct lean_results_1 _res = {v___y_1064_, v___y_1065_};
return _res;
}
}
case 5:
{
lean_object* v___x_1090_; uint8_t v___x_1091_; 
v___x_1090_ = l_Lean_Expr_getAppFn(v___y_1006_);
v___x_1091_ = l_Lean_Expr_isApp(v___y_1006_);
if (v___x_1091_ == 0)
{
lean_object* v___x_1092_; 
v___x_1092_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___y_992_ = v___y_1006_;
v_f_993_ = v___x_1090_;
v_args_994_ = v___x_1092_;
goto v___jp_991_;
}
else
{
lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1093_ = l_Lean_Expr_getAppNumArgs(v___y_1006_);
v___x_1094_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1093_, v___y_1006_);
lean_dec(v___x_1093_);
v___y_992_ = v___y_1006_;
v_f_993_ = v___x_1090_;
v_args_994_ = v___x_1094_;
goto v___jp_991_;
}
}
case 10:
{
lean_object* v_data_1095_; lean_object* v_expr_1096_; lean_object* v___y_1097_; uint8_t v___y_1098_; 
v_data_1095_ = lean_ctor_get(v___y_1006_, 0);
v_expr_1096_ = lean_ctor_get(v___y_1006_, 1);
lean_inc_ref(v_expr_1096_);
lean_inc_ref(v_post_982_);
lean_inc_ref(v_pre_980_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_980_, v_post_982_, v_expr_1096_, v___y_983_, v___y_984_, v___y_985_);
v___y_1097_ = _res.v0;
v___y_1098_ = _res.v1;
}
if (v___y_1098_ == 0)
{
size_t v___x_1099_; size_t v___x_1100_; uint8_t v___x_1101_; 
v___x_1099_ = lean_ptr_addr(v_expr_1096_);
v___x_1100_ = lean_ptr_addr(v___y_1097_);
v___x_1101_ = lean_usize_dec_eq(v___x_1099_, v___x_1100_);
if (v___x_1101_ == 0)
{
lean_object* v___x_1102_; 
lean_inc(v_data_1095_);
lean_dec_ref_known(v___y_1006_, 2);
v___x_1102_ = l_Lean_Expr_mdata___override(v_data_1095_, v___y_1097_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___x_1102_, v___y_983_, v___y_984_, v___y_985_);
}
else
{
lean_dec(v___y_1097_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___y_1006_, v___y_983_, v___y_984_, v___y_985_);
}
}
else
{
lean_dec_ref_known(v___y_1006_, 2);
lean_dec_ref(v_post_982_);
lean_dec_ref(v_pre_980_);
struct lean_results_1 _res = {v___y_1097_, v___y_1098_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_1107_; lean_object* v_idx_1108_; lean_object* v_struct_1109_; lean_object* v___y_1110_; uint8_t v___y_1111_; 
v_typeName_1107_ = lean_ctor_get(v___y_1006_, 0);
v_idx_1108_ = lean_ctor_get(v___y_1006_, 1);
v_struct_1109_ = lean_ctor_get(v___y_1006_, 2);
lean_inc_ref(v_struct_1109_);
lean_inc_ref(v_post_982_);
lean_inc_ref(v_pre_980_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_980_, v_post_982_, v_struct_1109_, v___y_983_, v___y_984_, v___y_985_);
v___y_1110_ = _res.v0;
v___y_1111_ = _res.v1;
}
if (v___y_1111_ == 0)
{
size_t v___x_1112_; size_t v___x_1113_; uint8_t v___x_1114_; 
v___x_1112_ = lean_ptr_addr(v_struct_1109_);
v___x_1113_ = lean_ptr_addr(v___y_1110_);
v___x_1114_ = lean_usize_dec_eq(v___x_1112_, v___x_1113_);
if (v___x_1114_ == 0)
{
lean_object* v___x_1115_; 
lean_inc(v_idx_1108_);
lean_inc(v_typeName_1107_);
lean_dec_ref_known(v___y_1006_, 3);
v___x_1115_ = l_Lean_Expr_proj___override(v_typeName_1107_, v_idx_1108_, v___y_1110_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___x_1115_, v___y_983_, v___y_984_, v___y_985_);
}
else
{
lean_dec(v___y_1110_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___y_1006_, v___y_983_, v___y_984_, v___y_985_);
}
}
else
{
lean_dec_ref_known(v___y_1006_, 3);
lean_dec_ref(v_post_982_);
lean_dec_ref(v_pre_980_);
struct lean_results_1 _res = {v___y_1110_, v___y_1111_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_980_, v_post_982_, v___y_1006_, v___y_983_, v___y_984_, v___y_985_);
}
}
}
}
else
{
lean_object* v_a_1131_; uint8_t v_tag_1132_; 
lean_dec_ref(v_post_982_);
lean_dec_ref(v_e_981_);
lean_dec_ref(v_pre_980_);
v_a_1131_ = lean_ctor_get(v___x_989_, 0);
lean_inc(v_a_1131_);
lean_dec_ref_known(v___x_989_, 1);
v_tag_1132_ = 1;
struct lean_results_1 _res = {v_a_1131_, v_tag_1132_};
return _res;
}
}
else
{
uint8_t v_tag_1133_; 
lean_dec_ref(v_post_982_);
lean_dec_ref(v_e_981_);
lean_dec_ref(v_pre_980_);
v_tag_1133_ = 1;
struct lean_results_1 _res = {v___y_987_, v_tag_1133_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___boxed(lean_object* v___x_1134_, lean_object* v_pre_1135_, lean_object* v_e_1136_, lean_object* v_post_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_){
_start:
{
lean_object* v_res_1142_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1(v___x_1134_, v_pre_1135_, v_e_1136_, v_post_1137_, v___y_1138_, v___y_1139_, v___y_1140_);
v_res_1142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1142_, 0, _res.v0);
}
lean_dec(v___y_1140_);
lean_dec_ref(v___y_1139_);
lean_dec(v___y_1138_);
return v_res_1142_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(lean_object* v_pre_1143_, lean_object* v_post_1144_, lean_object* v_e_1145_, lean_object* v_a_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_){
_start:
{
lean_object* v___x_1150_; lean_object* v___y_1151_; uint8_t v___y_1152_; 
lean_inc(v_a_1146_);
v___x_1150_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1150_, 0, lean_box(0));
lean_closure_set(v___x_1150_, 1, lean_box(0));
lean_closure_set(v___x_1150_, 2, v_a_1146_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0(lean_box(0), v___x_1150_, v___y_1147_, v___y_1148_);
v___y_1151_ = _res.v0;
v___y_1152_ = _res.v1;
}
if (v___y_1152_ == 0)
{
lean_object* v___x_1153_; 
v___x_1153_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg(v___y_1151_, v_e_1145_);
lean_dec(v___y_1151_);
if (!lean_is_scalar(v___x_1153_))
{
lean_object* v_val_1163_; uint8_t v_tag_1164_; 
lean_dec_ref(v_e_1145_);
lean_dec_ref(v_post_1144_);
lean_dec_ref(v_pre_1143_);
v_val_1163_ = lean_ctor_get(v___x_1153_, 0);
lean_inc(v_val_1163_);
lean_dec_ref_known(v___x_1153_, 1);
v_tag_1164_ = 0;
struct lean_results_1 _res = {v_val_1163_, v_tag_1164_};
return _res;
}
else
{
lean_object* v___x_1154_; lean_object* v___f_1155_; lean_object* v___y_1156_; uint8_t v___y_1157_; 
v___x_1154_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___closed__0));
lean_inc_ref(v_e_1145_);
v___f_1155_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___boxed), 8, 4);
lean_closure_set(v___f_1155_, 0, v___x_1154_);
lean_closure_set(v___f_1155_, 1, v_pre_1143_);
lean_closure_set(v___f_1155_, 2, v_e_1145_);
lean_closure_set(v___f_1155_, 3, v_post_1144_);
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___redArg(v___f_1155_, v_a_1146_, v___y_1147_, v___y_1148_);
v___y_1156_ = _res.v0;
v___y_1157_ = _res.v1;
}
if (v___y_1157_ == 0)
{
lean_object* v___f_1158_; lean_object* v___y_1159_; uint8_t v___y_1160_; 
lean_inc(v___y_1156_);
lean_inc(v_a_1146_);
v___f_1158_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_1158_, 0, v_a_1146_);
lean_closure_set(v___f_1158_, 1, v_e_1145_);
lean_closure_set(v___f_1158_, 2, v___y_1156_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0(lean_box(0), v___f_1158_, v___y_1147_, v___y_1148_);
v___y_1159_ = _res.v0;
v___y_1160_ = _res.v1;
}
if (v___y_1160_ == 0)
{
uint8_t v_tag_1161_; 
lean_dec(v___y_1159_);
v_tag_1161_ = 0;
struct lean_results_1 _res = {v___y_1156_, v_tag_1161_};
return _res;
}
else
{
uint8_t v_tag_1162_; 
lean_dec(v___y_1156_);
v_tag_1162_ = 1;
struct lean_results_1 _res = {v___y_1159_, v_tag_1162_};
return _res;
}
}
else
{
lean_dec_ref(v_e_1145_);
struct lean_results_1 _res = {v___y_1156_, v___y_1157_};
return _res;
}
}
}
else
{
uint8_t v_tag_1165_; 
lean_dec_ref(v_e_1145_);
lean_dec_ref(v_post_1144_);
lean_dec_ref(v_pre_1143_);
v_tag_1165_ = 1;
struct lean_results_1 _res = {v___y_1151_, v_tag_1165_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(lean_object* v_pre_1166_, lean_object* v_post_1167_, lean_object* v_e_1168_, lean_object* v_a_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_){
_start:
{
lean_object* v___x_1173_; 
lean_inc_ref(v_post_1167_);
lean_inc(v___y_1171_);
lean_inc_ref(v___y_1170_);
lean_inc_ref(v_e_1168_);
v___x_1173_ = lean_apply_4(v_post_1167_, v_e_1168_, v___y_1170_, v___y_1171_, lean_box(0));
if (lean_ptr_tag(v___x_1173_) == 0)
{
lean_object* v_a_1174_; 
v_a_1174_ = lean_ctor_get(v___x_1173_, 0);
lean_inc(v_a_1174_);
lean_dec_ref_known(v___x_1173_, 1);
switch(lean_obj_tag(v_a_1174_))
{
case 0:
{
lean_object* v_e_1175_; uint8_t v_tag_1176_; 
lean_dec_ref(v_e_1168_);
lean_dec_ref(v_post_1167_);
lean_dec_ref(v_pre_1166_);
v_e_1175_ = lean_ctor_get(v_a_1174_, 0);
lean_inc_ref(v_e_1175_);
lean_dec_ref_known(v_a_1174_, 1);
v_tag_1176_ = 0;
struct lean_results_1 _res = {v_e_1175_, v_tag_1176_};
return _res;
}
case 1:
{
lean_object* v_e_1177_; 
lean_dec_ref(v_e_1168_);
v_e_1177_ = lean_ctor_get(v_a_1174_, 0);
lean_inc_ref(v_e_1177_);
lean_dec_ref_known(v_a_1174_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1166_, v_post_1167_, v_e_1177_, v_a_1169_, v___y_1170_, v___y_1171_);
}
case 2:
{
lean_object* v_e_x3f_1180_; 
lean_dec_ref(v_post_1167_);
lean_dec_ref(v_pre_1166_);
v_e_x3f_1180_ = lean_ctor_get(v_a_1174_, 0);
lean_inc(v_e_x3f_1180_);
lean_dec_ref_known(v_a_1174_, 1);
if (!lean_is_scalar(v_e_x3f_1180_))
{
lean_object* v_val_1182_; uint8_t v_tag_1183_; 
lean_dec_ref(v_e_1168_);
v_val_1182_ = lean_ctor_get(v_e_x3f_1180_, 0);
lean_inc(v_val_1182_);
lean_dec_ref_known(v_e_x3f_1180_, 1);
v_tag_1183_ = 0;
struct lean_results_1 _res = {v_val_1182_, v_tag_1183_};
return _res;
}
else
{
uint8_t v_tag_1181_; 
v_tag_1181_ = 0;
struct lean_results_1 _res = {v_e_1168_, v_tag_1181_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_1184_; uint8_t v_tag_1185_; 
lean_dec_ref(v_e_1168_);
lean_dec_ref(v_post_1167_);
lean_dec_ref(v_pre_1166_);
v_a_1184_ = lean_ctor_get(v___x_1173_, 0);
lean_inc(v_a_1184_);
lean_dec_ref_known(v___x_1173_, 1);
v_tag_1185_ = 1;
struct lean_results_1 _res = {v_a_1184_, v_tag_1185_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2___boxed(lean_object* v_pre_1186_, lean_object* v_post_1187_, lean_object* v_e_1188_, lean_object* v_a_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_){
_start:
{
lean_object* v_res_1193_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1186_, v_post_1187_, v_e_1188_, v_a_1189_, v___y_1190_, v___y_1191_);
v_res_1193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1193_, 0, _res.v0);
}
lean_dec(v___y_1191_);
lean_dec_ref(v___y_1190_);
lean_dec(v_a_1189_);
return v_res_1193_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__3___boxed(lean_object* v_pre_1194_, lean_object* v_post_1195_, lean_object* v_sz_1196_, lean_object* v_i_1197_, lean_object* v_bs_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_){
_start:
{
size_t v_sz_boxed_1203_; size_t v_i_boxed_1204_; lean_object* v_res_1205_; 
v_sz_boxed_1203_ = lean_unbox_usize(v_sz_1196_);
lean_dec(v_sz_1196_);
v_i_boxed_1204_ = lean_unbox_usize(v_i_1197_);
lean_dec(v_i_1197_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__3(v_pre_1194_, v_post_1195_, v_sz_boxed_1203_, v_i_boxed_1204_, v_bs_1198_, v___y_1199_, v___y_1200_, v___y_1201_);
v_res_1205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1205_, 0, _res.v0);
}
lean_dec(v___y_1201_);
lean_dec_ref(v___y_1200_);
lean_dec(v___y_1199_);
return v_res_1205_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___boxed(lean_object* v_pre_1206_, lean_object* v_post_1207_, lean_object* v_e_1208_, lean_object* v_a_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_){
_start:
{
lean_object* v_res_1213_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1206_, v_post_1207_, v_e_1208_, v_a_1209_, v___y_1210_, v___y_1211_);
v_res_1213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1213_, 0, _res.v0);
}
lean_dec(v___y_1211_);
lean_dec_ref(v___y_1210_);
lean_dec(v_a_1209_);
return v_res_1213_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0(lean_object* v_00_u03b1_1214_, lean_object* v_x_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_){
_start:
{
lean_object* v___x_1219_; uint8_t v_tag_1220_; 
v___x_1219_ = lean_apply_1(v_x_1215_, lean_box(0));
v_tag_1220_ = 0;
struct lean_results_1 _res = {v___x_1219_, v_tag_1220_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0___boxed(lean_object* v_00_u03b1_1221_, lean_object* v_x_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_){
_start:
{
lean_object* v_res_1226_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0(v_00_u03b1_1221_, v_x_1222_, v___y_1223_, v___y_1224_);
v_res_1226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1226_, 0, _res.v0);
}
lean_dec(v___y_1224_);
lean_dec_ref(v___y_1223_);
return v_res_1226_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; 
v___x_1227_ = lean_box(0);
v___x_1228_ = lean_unsigned_to_nat(16u);
v___x_1229_ = lean_mk_array(v___x_1228_, v___x_1227_);
return v___x_1229_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; 
v___x_1230_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__0, &l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__0_once, _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__0);
v___x_1231_ = lean_unsigned_to_nat(0u);
v___x_1232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1232_, 0, v___x_1231_);
lean_ctor_set(v___x_1232_, 1, v___x_1230_);
return v___x_1232_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__2(void){
_start:
{
lean_object* v___x_1233_; lean_object* v___x_1234_; 
v___x_1233_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__1, &l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__1_once, _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__1);
v___x_1234_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1234_, 0, lean_box(0));
lean_closure_set(v___x_1234_, 1, lean_box(0));
lean_closure_set(v___x_1234_, 2, v___x_1233_);
return v___x_1234_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0(lean_object* v_input_1235_, lean_object* v_pre_1236_, lean_object* v_post_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_){
_start:
{
lean_object* v___x_1241_; lean_object* v___y_1242_; uint8_t v___y_1243_; lean_object* v___y_1244_; uint8_t v___y_1245_; 
v___x_1241_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__2, &l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__2_once, _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__2);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0(lean_box(0), v___x_1241_, v___y_1238_, v___y_1239_);
v___y_1242_ = _res.v0;
v___y_1243_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1236_, v_post_1237_, v_input_1235_, v___y_1242_, v___y_1238_, v___y_1239_);
v___y_1244_ = _res.v0;
v___y_1245_ = _res.v1;
}
if (v___y_1245_ == 0)
{
lean_object* v___x_1246_; lean_object* v___y_1247_; uint8_t v___y_1248_; uint8_t v_tag_1249_; 
v___x_1246_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1246_, 0, lean_box(0));
lean_closure_set(v___x_1246_, 1, lean_box(0));
lean_closure_set(v___x_1246_, 2, v___y_1242_);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0(lean_box(0), v___x_1246_, v___y_1238_, v___y_1239_);
v___y_1247_ = _res.v0;
v___y_1248_ = _res.v1;
}
lean_dec(v___y_1247_);
v_tag_1249_ = 0;
struct lean_results_1 _res = {v___y_1244_, v_tag_1249_};
return _res;
}
else
{
lean_dec(v___y_1242_);
struct lean_results_1 _res = {v___y_1244_, v___y_1245_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___boxed(lean_object* v_input_1250_, lean_object* v_pre_1251_, lean_object* v_post_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_){
_start:
{
lean_object* v_res_1256_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0(v_input_1250_, v_pre_1251_, v_post_1252_, v___y_1253_, v___y_1254_);
v_res_1256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1256_, 0, _res.v0);
}
lean_dec(v___y_1254_);
lean_dec_ref(v___y_1253_);
return v_res_1256_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta(lean_object* v_e_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_){
_start:
{
lean_object* v___f_1263_; lean_object* v___f_1264_; 
v___f_1263_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__0));
v___f_1264_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__1));
return l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0(v_e_1259_, v___f_1263_, v___f_1264_, v_a_1260_, v_a_1261_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___boxed(lean_object* v_e_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_){
_start:
{
lean_object* v_res_1271_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta(v_e_1267_, v_a_1268_, v_a_1269_);
v_res_1271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1271_, 0, _res.v0);
}
lean_dec(v_a_1269_);
lean_dec_ref(v_a_1268_);
return v_res_1271_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1272_, lean_object* v_m_1273_, lean_object* v_a_1274_){
_start:
{
lean_object* v___x_1275_; 
v___x_1275_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg(v_m_1273_, v_a_1274_);
return v___x_1275_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1276_, lean_object* v_m_1277_, lean_object* v_a_1278_){
_start:
{
lean_object* v_res_1279_; 
v_res_1279_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1(v_00_u03b2_1276_, v_m_1277_, v_a_1278_);
lean_dec_ref(v_a_1278_);
lean_dec_ref(v_m_1277_);
return v_res_1279_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6(lean_object* v_00_u03b1_1280_, lean_object* v_ref_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_1281_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1287_, lean_object* v_ref_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_){
_start:
{
lean_object* v_res_1292_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6(v_00_u03b1_1287_, v_ref_1288_, v___y_1289_, v___y_1290_);
v_res_1292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1292_, 0, _res.v0);
}
lean_dec(v___y_1290_);
lean_dec_ref(v___y_1289_);
return v_res_1292_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7(lean_object* v_00_u03b1_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_){
_start:
{
return l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___boxed(lean_object* v_00_u03b1_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_){
_start:
{
lean_object* v_res_1303_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7(v_00_u03b1_1299_, v___y_1300_, v___y_1301_);
v_res_1303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1303_, 0, _res.v0);
}
lean_dec(v___y_1301_);
lean_dec_ref(v___y_1300_);
return v_res_1303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_1304_, lean_object* v_x_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_){
_start:
{
return l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___redArg(v_x_1305_, v___y_1306_, v___y_1307_, v___y_1308_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_1312_, lean_object* v_x_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_){
_start:
{
lean_object* v_res_1318_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4(v_00_u03b1_1312_, v_x_1313_, v___y_1314_, v___y_1315_, v___y_1316_);
v_res_1318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1318_, 0, _res.v0);
}
lean_dec(v___y_1316_);
lean_dec_ref(v___y_1315_);
lean_dec(v___y_1314_);
return v_res_1318_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5(lean_object* v_00_u03b2_1319_, lean_object* v_m_1320_, lean_object* v_a_1321_, lean_object* v_b_1322_){
_start:
{
lean_object* v___x_1323_; 
v___x_1323_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5___redArg(v_m_1320_, v_a_1321_, v_b_1322_);
return v___x_1323_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1324_, lean_object* v_a_1325_, lean_object* v_x_1326_){
_start:
{
lean_object* v___x_1327_; 
v___x_1327_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1325_, v_x_1326_);
return v___x_1327_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1328_, lean_object* v_a_1329_, lean_object* v_x_1330_){
_start:
{
lean_object* v_res_1331_; 
v_res_1331_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_1328_, v_a_1329_, v_x_1330_);
lean_dec(v_x_1330_);
lean_dec_ref(v_a_1329_);
return v_res_1331_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9(lean_object* v_00_u03b2_1332_, lean_object* v_a_1333_, lean_object* v_x_1334_){
_start:
{
uint8_t v___x_1335_; 
v___x_1335_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg(v_a_1333_, v_x_1334_);
return v___x_1335_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___boxed(lean_object* v_00_u03b2_1336_, lean_object* v_a_1337_, lean_object* v_x_1338_){
_start:
{
uint8_t v_res_1339_; lean_object* v_r_1340_; 
v_res_1339_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9(v_00_u03b2_1336_, v_a_1337_, v_x_1338_);
lean_dec(v_x_1338_);
lean_dec_ref(v_a_1337_);
v_r_1340_ = lean_box(v_res_1339_);
return v_r_1340_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10(lean_object* v_00_u03b2_1341_, lean_object* v_data_1342_){
_start:
{
lean_object* v___x_1343_; 
v___x_1343_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10___redArg(v_data_1342_);
return v___x_1343_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11(lean_object* v_00_u03b2_1344_, lean_object* v_a_1345_, lean_object* v_b_1346_, lean_object* v_x_1347_){
_start:
{
lean_object* v___x_1348_; 
v___x_1348_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11___redArg(v_a_1345_, v_b_1346_, v_x_1347_);
return v___x_1348_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object* v_00_u03b2_1349_, lean_object* v_i_1350_, lean_object* v_source_1351_, lean_object* v_target_1352_){
_start:
{
lean_object* v___x_1353_; 
v___x_1353_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v_i_1350_, v_source_1351_, v_target_1352_);
return v___x_1353_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object* v_00_u03b2_1354_, lean_object* v_x_1355_, lean_object* v_x_1356_){
_start:
{
lean_object* v___x_1357_; 
v___x_1357_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_x_1355_, v_x_1356_);
return v___x_1357_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg(lean_object* v_declName_1358_, lean_object* v___y_1359_){
_start:
{
lean_object* v___x_1361_; lean_object* v_env_1362_; uint8_t v___x_1363_; uint8_t v_tag_1364_; lean_object* v___x_1365_; 
v___x_1361_ = lean_st_ref_get(v___y_1359_);
v_env_1362_ = lean_ctor_get(v___x_1361_, 0);
lean_inc_ref(v_env_1362_);
lean_dec(v___x_1361_);
v___x_1363_ = l_Lean_isRecCore(v_env_1362_, v_declName_1358_);
lean_dec_ref(v_env_1362_);
v_tag_1364_ = 0;
v___x_1365_ = lean_box(v___x_1363_);
struct lean_results_1 _res = {v___x_1365_, v_tag_1364_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg___boxed(lean_object* v_declName_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
lean_object* v_res_1369_; 
{
struct lean_results_1 _res = l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg(v_declName_1366_, v___y_1367_);
v_res_1369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1369_, 0, _res.v0);
}
lean_dec(v___y_1367_);
lean_dec(v_declName_1366_);
return v_res_1369_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2(lean_object* v_declName_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_){
_start:
{
return l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg(v_declName_1370_, v___y_1374_);
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___boxed(lean_object* v_declName_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_){
_start:
{
lean_object* v_res_1384_; 
{
struct lean_results_1 _res = l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2(v_declName_1378_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_);
v_res_1384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1384_, 0, _res.v0);
}
lean_dec(v___y_1382_);
lean_dec_ref(v___y_1381_);
lean_dec(v___y_1380_);
lean_dec_ref(v___y_1379_);
lean_dec(v_declName_1378_);
return v_res_1384_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg(lean_object* v_declName_1385_, lean_object* v___y_1386_){
_start:
{
lean_object* v___x_1388_; lean_object* v_env_1389_; uint8_t v___x_1390_; uint8_t v_tag_1391_; lean_object* v___x_1392_; 
v___x_1388_ = lean_st_ref_get(v___y_1386_);
v_env_1389_ = lean_ctor_get(v___x_1388_, 0);
lean_inc_ref(v_env_1389_);
lean_dec(v___x_1388_);
v___x_1390_ = l_Lean_getReducibilityStatusCore(v_env_1389_, v_declName_1385_);
lean_dec_ref(v_env_1389_);
v_tag_1391_ = 0;
v___x_1392_ = lean_box(v___x_1390_);
struct lean_results_1 _res = {v___x_1392_, v_tag_1391_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg___boxed(lean_object* v_declName_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_){
_start:
{
lean_object* v_res_1396_; 
{
struct lean_results_1 _res = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg(v_declName_1393_, v___y_1394_);
v_res_1396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1396_, 0, _res.v0);
}
lean_dec(v___y_1394_);
return v_res_1396_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0(lean_object* v_declName_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_){
_start:
{
lean_object* v___y_1403_; uint8_t v___y_1404_; uint8_t v___x_1405_; 
{
struct lean_results_1 _res = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg(v_declName_1397_, v___y_1401_);
v___y_1403_ = _res.v0;
v___y_1404_ = _res.v1;
}
v___x_1405_ = lean_unbox(v___y_1403_);
lean_dec(v___y_1403_);
if (v___x_1405_ == 0)
{
uint8_t v___x_1406_; uint8_t v_tag_1407_; lean_object* v___x_1408_; 
v___x_1406_ = 1;
v_tag_1407_ = 0;
v___x_1408_ = lean_box(v___x_1406_);
struct lean_results_1 _res = {v___x_1408_, v_tag_1407_};
return _res;
}
else
{
uint8_t v___x_1409_; uint8_t v_tag_1410_; lean_object* v___x_1411_; 
v___x_1409_ = 0;
v_tag_1410_ = 0;
v___x_1411_ = lean_box(v___x_1409_);
struct lean_results_1 _res = {v___x_1411_, v_tag_1410_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0___boxed(lean_object* v_declName_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
lean_object* v_res_1418_; 
{
struct lean_results_1 _res = l_Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0(v_declName_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_);
v_res_1418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1418_, 0, _res.v0);
}
lean_dec(v___y_1416_);
lean_dec_ref(v___y_1415_);
lean_dec(v___y_1414_);
lean_dec_ref(v___y_1413_);
return v_res_1418_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg(lean_object* v_a_1419_, lean_object* v_b_1420_){
_start:
{
lean_object* v_array_1422_; lean_object* v_start_1423_; lean_object* v_stop_1424_; lean_object* v___x_1426_; uint8_t v_isShared_1427_; uint8_t v_isSharedCheck_1444_; 
v_array_1422_ = lean_ctor_get(v_a_1419_, 0);
v_start_1423_ = lean_ctor_get(v_a_1419_, 1);
v_stop_1424_ = lean_ctor_get(v_a_1419_, 2);
v_isSharedCheck_1444_ = !lean_is_exclusive(v_a_1419_);
if (v_isSharedCheck_1444_ == 0)
{
v___x_1426_ = v_a_1419_;
v_isShared_1427_ = v_isSharedCheck_1444_;
goto v_resetjp_1425_;
}
else
{
lean_inc(v_stop_1424_);
lean_inc(v_start_1423_);
lean_inc(v_array_1422_);
lean_dec(v_a_1419_);
v___x_1426_ = lean_box(0);
v_isShared_1427_ = v_isSharedCheck_1444_;
goto v_resetjp_1425_;
}
v_resetjp_1425_:
{
uint8_t v___x_1428_; 
v___x_1428_ = lean_nat_dec_lt(v_start_1423_, v_stop_1424_);
if (v___x_1428_ == 0)
{
uint8_t v_tag_1429_; 
lean_del_object(v___x_1426_);
lean_dec(v_stop_1424_);
lean_dec(v_start_1423_);
lean_dec_ref(v_array_1422_);
v_tag_1429_ = 0;
struct lean_results_1 _res = {v_b_1420_, v_tag_1429_};
return _res;
}
else
{
lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1434_; 
v___x_1430_ = lean_box(0);
v___x_1431_ = lean_unsigned_to_nat(1u);
v___x_1432_ = lean_nat_add(v_start_1423_, v___x_1431_);
lean_inc_ref(v_array_1422_);
if (v_isShared_1427_ == 0)
{
lean_ctor_set(v___x_1426_, 1, v___x_1432_);
v___x_1434_ = v___x_1426_;
goto v_reusejp_1433_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1443_, 0, v_array_1422_);
lean_ctor_set(v_reuseFailAlloc_1443_, 1, v___x_1432_);
lean_ctor_set(v_reuseFailAlloc_1443_, 2, v_stop_1424_);
v___x_1434_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1433_;
}
v_reusejp_1433_:
{
lean_object* v___x_1435_; uint8_t v___x_1436_; 
v___x_1435_ = lean_array_fget(v_array_1422_, v_start_1423_);
lean_dec(v_start_1423_);
lean_dec_ref(v_array_1422_);
v___x_1436_ = l_Lean_Expr_hasExprMVar(v___x_1435_);
lean_dec(v___x_1435_);
if (v___x_1436_ == 0)
{
v_a_1419_ = v___x_1434_;
v_b_1420_ = v___x_1430_;
goto _start;
}
else
{
lean_object* v___y_1439_; uint8_t v___y_1440_; 
{
struct lean_results_1 _res = l_Lean_Meta_throwIsDefEqStuck___redArg();
v___y_1439_ = _res.v0;
v___y_1440_ = _res.v1;
}
if (v___y_1440_ == 0)
{
lean_dec(v___y_1439_);
v_a_1419_ = v___x_1434_;
v_b_1420_ = v___x_1430_;
goto _start;
}
else
{
lean_dec_ref(v___x_1434_);
struct lean_results_1 _res = {v___y_1439_, v___y_1440_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg___boxed(lean_object* v_a_1445_, lean_object* v_b_1446_, lean_object* v___y_1447_){
_start:
{
lean_object* v_res_1448_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg(v_a_1445_, v_b_1446_);
v_res_1448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1448_, 0, _res.v0);
}
return v_res_1448_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(lean_object* v_e_1455_, uint8_t v_isMatch_1456_, uint8_t v_root_1457_, lean_object* v_a_1458_, lean_object* v_a_1459_, lean_object* v_a_1460_, lean_object* v_a_1461_){
_start:
{
lean_object* v___y_1464_; lean_object* v___y_1465_; lean_object* v___y_1469_; lean_object* v___y_1470_; lean_object* v___y_1474_; lean_object* v_b_1475_; lean_object* v___y_1487_; lean_object* v___y_1488_; lean_object* v___y_1489_; lean_object* v___y_1493_; uint8_t v___y_1494_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_reduceDT(v_e_1455_, v_root_1457_, v_a_1458_, v_a_1459_, v_a_1460_, v_a_1461_);
v___y_1493_ = _res.v0;
v___y_1494_ = _res.v1;
}
if (v___y_1494_ == 0)
{
lean_object* v___y_1496_; lean_object* v___y_1504_; lean_object* v___y_1505_; lean_object* v___y_1506_; lean_object* v___y_1507_; lean_object* v___y_1508_; lean_object* v___y_1509_; lean_object* v___y_1510_; lean_object* v___y_1520_; lean_object* v___y_1521_; lean_object* v___y_1522_; lean_object* v___y_1523_; 
if (v_root_1457_ == 0)
{
lean_object* v___x_1597_; 
lean_inc(v___y_1493_);
v___x_1597_ = l_Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f(v___y_1493_);
if (lean_obj_tag(v___x_1597_) == 1)
{
lean_object* v_val_1598_; lean_object* v___x_1600_; uint8_t v_isShared_1601_; uint8_t v_isSharedCheck_1608_; 
lean_dec(v___y_1493_);
v_val_1598_ = lean_ctor_get(v___x_1597_, 0);
v_isSharedCheck_1608_ = !lean_is_exclusive(v___x_1597_);
if (v_isSharedCheck_1608_ == 0)
{
v___x_1600_ = v___x_1597_;
v_isShared_1601_ = v_isSharedCheck_1608_;
goto v_resetjp_1599_;
}
else
{
lean_inc(v_val_1598_);
lean_dec(v___x_1597_);
v___x_1600_ = lean_box(0);
v_isShared_1601_ = v_isSharedCheck_1608_;
goto v_resetjp_1599_;
}
v_resetjp_1599_:
{
lean_object* v___x_1603_; 
if (v_isShared_1601_ == 0)
{
lean_ctor_set_tag(v___x_1600_, 2);
v___x_1603_ = v___x_1600_;
goto v_reusejp_1602_;
}
else
{
lean_object* v_reuseFailAlloc_1607_; 
v_reuseFailAlloc_1607_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1607_, 0, v_val_1598_);
v___x_1603_ = v_reuseFailAlloc_1607_;
goto v_reusejp_1602_;
}
v_reusejp_1602_:
{
lean_object* v___x_1604_; lean_object* v___x_1605_; uint8_t v_tag_1606_; 
v___x_1604_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___x_1605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1605_, 0, v___x_1603_);
lean_ctor_set(v___x_1605_, 1, v___x_1604_);
v_tag_1606_ = 0;
struct lean_results_1 _res = {v___x_1605_, v_tag_1606_};
return _res;
}
}
}
else
{
lean_dec(v___x_1597_);
v___y_1520_ = v_a_1458_;
v___y_1521_ = v_a_1459_;
v___y_1522_ = v_a_1460_;
v___y_1523_ = v_a_1461_;
goto v___jp_1519_;
}
}
else
{
v___y_1520_ = v_a_1458_;
v___y_1521_ = v_a_1459_;
v___y_1522_ = v_a_1460_;
v___y_1523_ = v_a_1461_;
goto v___jp_1519_;
}
v___jp_1495_:
{
lean_object* v___x_1497_; lean_object* v___x_1498_; uint8_t v___x_1499_; 
v___x_1497_ = l_Lean_Expr_getAppNumArgs(v___y_1493_);
lean_inc(v___x_1497_);
v___x_1498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1498_, 0, v___y_1496_);
lean_ctor_set(v___x_1498_, 1, v___x_1497_);
v___x_1499_ = l_Lean_Expr_isApp(v___y_1493_);
if (v___x_1499_ == 0)
{
lean_object* v___x_1500_; 
lean_dec(v___x_1497_);
lean_dec(v___y_1493_);
v___x_1500_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___y_1469_ = v___x_1498_;
v___y_1470_ = v___x_1500_;
goto v___jp_1468_;
}
else
{
lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___x_1501_ = lean_mk_empty_array_with_capacity(v___x_1497_);
lean_dec(v___x_1497_);
v___x_1502_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v___y_1493_, v___x_1501_);
lean_dec(v___y_1493_);
v___y_1469_ = v___x_1498_;
v___y_1470_ = v___x_1502_;
goto v___jp_1468_;
}
}
v___jp_1503_:
{
lean_object* v_numDiscrs_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___y_1516_; uint8_t v___y_1517_; 
v_numDiscrs_1511_ = lean_ctor_get(v___y_1506_, 1);
lean_inc(v_numDiscrs_1511_);
v___x_1512_ = l_Lean_Meta_Match_MatcherInfo_getFirstDiscrPos(v___y_1506_);
lean_dec_ref(v___y_1506_);
v___x_1513_ = lean_nat_add(v___x_1512_, v_numDiscrs_1511_);
lean_dec(v_numDiscrs_1511_);
v___x_1514_ = l_Array_toSubarray___redArg(v___y_1510_, v___x_1512_, v___x_1513_);
v___x_1515_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg(v___x_1514_, v___x_1515_);
v___y_1516_ = _res.v0;
v___y_1517_ = _res.v1;
}
if (v___y_1517_ == 0)
{
lean_dec(v___y_1516_);
v___y_1496_ = v___y_1507_;
goto v___jp_1495_;
}
else
{
uint8_t v_tag_1518_; 
lean_dec(v___y_1507_);
lean_dec(v___y_1493_);
v_tag_1518_ = 1;
struct lean_results_1 _res = {v___y_1516_, v_tag_1518_};
return _res;
}
}
v___jp_1519_:
{
lean_object* v___x_1524_; 
v___x_1524_ = l_Lean_Expr_getAppFn(v___y_1493_);
switch(lean_ptr_tag(v___x_1524_))
{
case 1:
{
lean_object* v_fvarId_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; uint8_t v___x_1528_; 
v_fvarId_1525_ = lean_ctor_get(v___x_1524_, 0);
lean_inc(v_fvarId_1525_);
lean_dec_ref_known(v___x_1524_, 1);
v___x_1526_ = l_Lean_Expr_getAppNumArgs(v___y_1493_);
lean_inc(v___x_1526_);
v___x_1527_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1527_, 0, v_fvarId_1525_);
lean_ctor_set(v___x_1527_, 1, v___x_1526_);
v___x_1528_ = l_Lean_Expr_isApp(v___y_1493_);
if (v___x_1528_ == 0)
{
lean_object* v___x_1529_; 
lean_dec(v___x_1526_);
lean_dec(v___y_1493_);
v___x_1529_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___y_1464_ = v___x_1527_;
v___y_1465_ = v___x_1529_;
goto v___jp_1463_;
}
else
{
lean_object* v___x_1530_; lean_object* v___x_1531_; 
v___x_1530_ = lean_mk_empty_array_with_capacity(v___x_1526_);
lean_dec(v___x_1526_);
v___x_1531_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v___y_1493_, v___x_1530_);
lean_dec(v___y_1493_);
v___y_1464_ = v___x_1527_;
v___y_1465_ = v___x_1531_;
goto v___jp_1463_;
}
}
case 2:
{
lean_dec(v___y_1493_);
if (v_isMatch_1456_ == 0)
{
lean_object* v_mvarId_1532_; lean_object* v___x_1533_; uint8_t v_isDefEqStuckEx_1534_; 
v_mvarId_1532_ = lean_ctor_get(v___x_1524_, 0);
lean_inc(v_mvarId_1532_);
lean_dec_ref_known(v___x_1524_, 1);
v___x_1533_ = l_Lean_Meta_Context_config(v___y_1520_);
v_isDefEqStuckEx_1534_ = lean_ctor_get_uint8(v___x_1533_, 4);
lean_dec_ref(v___x_1533_);
if (v_isDefEqStuckEx_1534_ == 0)
{
lean_object* v___y_1535_; uint8_t v___y_1536_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(v_mvarId_1532_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_);
v___y_1535_ = _res.v0;
v___y_1536_ = _res.v1;
}
if (v___y_1536_ == 0)
{
uint8_t v___x_1537_; 
v___x_1537_ = lean_unbox(v___y_1535_);
lean_dec(v___y_1535_);
if (v___x_1537_ == 0)
{
lean_object* v___x_1538_; uint8_t v_tag_1539_; 
v___x_1538_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__1));
v_tag_1539_ = 0;
struct lean_results_1 _res = {v___x_1538_, v_tag_1539_};
return _res;
}
else
{
lean_object* v___x_1540_; uint8_t v_tag_1541_; 
v___x_1540_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0));
v_tag_1541_ = 0;
struct lean_results_1 _res = {v___x_1540_, v_tag_1541_};
return _res;
}
}
else
{
uint8_t v_tag_1542_; 
v_tag_1542_ = 1;
struct lean_results_1 _res = {v___y_1535_, v_tag_1542_};
return _res;
}
}
else
{
lean_object* v___x_1543_; uint8_t v_tag_1544_; 
lean_dec(v_mvarId_1532_);
v___x_1543_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__1));
v_tag_1544_ = 0;
struct lean_results_1 _res = {v___x_1543_, v_tag_1544_};
return _res;
}
}
else
{
lean_object* v___x_1545_; uint8_t v_tag_1546_; 
lean_dec_ref_known(v___x_1524_, 1);
v___x_1545_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0));
v_tag_1546_ = 0;
struct lean_results_1 _res = {v___x_1545_, v_tag_1546_};
return _res;
}
}
case 4:
{
lean_object* v_declName_1547_; lean_object* v___x_1548_; uint8_t v_isDefEqStuckEx_1549_; 
v_declName_1547_ = lean_ctor_get(v___x_1524_, 0);
lean_inc(v_declName_1547_);
lean_dec_ref_known(v___x_1524_, 2);
v___x_1548_ = l_Lean_Meta_Context_config(v___y_1520_);
v_isDefEqStuckEx_1549_ = lean_ctor_get_uint8(v___x_1548_, 4);
lean_dec_ref(v___x_1548_);
if (v_isDefEqStuckEx_1549_ == 0)
{
v___y_1496_ = v_declName_1547_;
goto v___jp_1495_;
}
else
{
uint8_t v___x_1550_; 
v___x_1550_ = l_Lean_Expr_hasExprMVar(v___y_1493_);
if (v___x_1550_ == 0)
{
v___y_1496_ = v_declName_1547_;
goto v___jp_1495_;
}
else
{
lean_object* v___y_1551_; uint8_t v___y_1552_; 
lean_inc(v_declName_1547_);
{
struct lean_results_1 _res = l_Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0(v_declName_1547_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_);
v___y_1551_ = _res.v0;
v___y_1552_ = _res.v1;
}
if (v___y_1552_ == 0)
{
uint8_t v___x_1553_; 
v___x_1553_ = lean_unbox(v___y_1551_);
lean_dec(v___y_1551_);
if (v___x_1553_ == 0)
{
lean_object* v___x_1554_; lean_object* v_env_1555_; lean_object* v___x_1556_; 
v___x_1554_ = lean_st_ref_get(v___y_1523_);
v_env_1555_ = lean_ctor_get(v___x_1554_, 0);
lean_inc_ref(v_env_1555_);
lean_dec(v___x_1554_);
v___x_1556_ = l_Lean_Meta_isMatcherAppCore_x3f(v_env_1555_, v___y_1493_);
lean_dec_ref(v_env_1555_);
if (lean_obj_tag(v___x_1556_) == 1)
{
lean_object* v_val_1557_; uint8_t v___x_1558_; 
v_val_1557_ = lean_ctor_get(v___x_1556_, 0);
lean_inc(v_val_1557_);
lean_dec_ref_known(v___x_1556_, 1);
v___x_1558_ = l_Lean_Expr_isApp(v___y_1493_);
if (v___x_1558_ == 0)
{
lean_object* v___x_1559_; 
v___x_1559_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___y_1504_ = v___y_1521_;
v___y_1505_ = v___y_1522_;
v___y_1506_ = v_val_1557_;
v___y_1507_ = v_declName_1547_;
v___y_1508_ = v___y_1523_;
v___y_1509_ = v___y_1520_;
v___y_1510_ = v___x_1559_;
goto v___jp_1503_;
}
else
{
lean_object* v___x_1560_; lean_object* v___x_1561_; 
v___x_1560_ = l_Lean_Expr_getAppNumArgs(v___y_1493_);
v___x_1561_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1560_, v___y_1493_);
lean_dec(v___x_1560_);
v___y_1504_ = v___y_1521_;
v___y_1505_ = v___y_1522_;
v___y_1506_ = v_val_1557_;
v___y_1507_ = v_declName_1547_;
v___y_1508_ = v___y_1523_;
v___y_1509_ = v___y_1520_;
v___y_1510_ = v___x_1561_;
goto v___jp_1503_;
}
}
else
{
lean_object* v___y_1562_; uint8_t v___y_1563_; uint8_t v___x_1564_; 
lean_dec(v___x_1556_);
{
struct lean_results_1 _res = l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg(v_declName_1547_, v___y_1523_);
v___y_1562_ = _res.v0;
v___y_1563_ = _res.v1;
}
v___x_1564_ = lean_unbox(v___y_1562_);
lean_dec(v___y_1562_);
if (v___x_1564_ == 0)
{
v___y_1496_ = v_declName_1547_;
goto v___jp_1495_;
}
else
{
lean_object* v___y_1565_; uint8_t v___y_1566_; 
{
struct lean_results_1 _res = l_Lean_Meta_throwIsDefEqStuck___redArg();
v___y_1565_ = _res.v0;
v___y_1566_ = _res.v1;
}
if (v___y_1566_ == 0)
{
lean_dec(v___y_1565_);
v___y_1496_ = v_declName_1547_;
goto v___jp_1495_;
}
else
{
uint8_t v_tag_1567_; 
lean_dec(v_declName_1547_);
lean_dec(v___y_1493_);
v_tag_1567_ = 1;
struct lean_results_1 _res = {v___y_1565_, v_tag_1567_};
return _res;
}
}
}
}
else
{
lean_object* v___y_1568_; uint8_t v___y_1569_; 
{
struct lean_results_1 _res = l_Lean_Meta_throwIsDefEqStuck___redArg();
v___y_1568_ = _res.v0;
v___y_1569_ = _res.v1;
}
if (v___y_1569_ == 0)
{
lean_dec(v___y_1568_);
v___y_1496_ = v_declName_1547_;
goto v___jp_1495_;
}
else
{
uint8_t v_tag_1570_; 
lean_dec(v_declName_1547_);
lean_dec(v___y_1493_);
v_tag_1570_ = 1;
struct lean_results_1 _res = {v___y_1568_, v_tag_1570_};
return _res;
}
}
}
else
{
uint8_t v_tag_1571_; 
lean_dec(v_declName_1547_);
lean_dec(v___y_1493_);
v_tag_1571_ = 1;
struct lean_results_1 _res = {v___y_1551_, v_tag_1571_};
return _res;
}
}
}
}
case 7:
{
lean_object* v_binderType_1572_; lean_object* v_body_1573_; uint8_t v___x_1574_; 
lean_dec(v___y_1493_);
v_binderType_1572_ = lean_ctor_get(v___x_1524_, 1);
lean_inc_ref(v_binderType_1572_);
v_body_1573_ = lean_ctor_get(v___x_1524_, 2);
lean_inc_ref(v_body_1573_);
lean_dec_ref_known(v___x_1524_, 3);
v___x_1574_ = l_Lean_Expr_hasLooseBVars(v_body_1573_);
if (v___x_1574_ == 0)
{
v___y_1474_ = v_binderType_1572_;
v_b_1475_ = v_body_1573_;
goto v___jp_1473_;
}
else
{
lean_object* v___y_1575_; uint8_t v___y_1576_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta(v_body_1573_, v___y_1522_, v___y_1523_);
v___y_1575_ = _res.v0;
v___y_1576_ = _res.v1;
}
if (v___y_1576_ == 0)
{
v___y_1474_ = v_binderType_1572_;
v_b_1475_ = v___y_1575_;
goto v___jp_1473_;
}
else
{
uint8_t v_tag_1577_; 
lean_dec_ref(v_binderType_1572_);
v_tag_1577_ = 1;
struct lean_results_1 _res = {v___y_1575_, v_tag_1577_};
return _res;
}
}
}
case 9:
{
lean_object* v_a_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; uint8_t v_tag_1582_; 
lean_dec(v___y_1493_);
v_a_1578_ = lean_ctor_get(v___x_1524_, 0);
lean_inc_ref(v_a_1578_);
lean_dec_ref_known(v___x_1524_, 1);
v___x_1579_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1579_, 0, v_a_1578_);
v___x_1580_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___x_1581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1581_, 0, v___x_1579_);
lean_ctor_set(v___x_1581_, 1, v___x_1580_);
v_tag_1582_ = 0;
struct lean_results_1 _res = {v___x_1581_, v_tag_1582_};
return _res;
}
case 11:
{
lean_object* v_typeName_1583_; lean_object* v_idx_1584_; lean_object* v_struct_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; uint8_t v___x_1591_; 
v_typeName_1583_ = lean_ctor_get(v___x_1524_, 0);
lean_inc(v_typeName_1583_);
v_idx_1584_ = lean_ctor_get(v___x_1524_, 1);
lean_inc(v_idx_1584_);
v_struct_1585_ = lean_ctor_get(v___x_1524_, 2);
lean_inc_ref(v_struct_1585_);
lean_dec_ref_known(v___x_1524_, 3);
v___x_1586_ = l_Lean_Expr_getAppNumArgs(v___y_1493_);
lean_inc(v___x_1586_);
v___x_1587_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_1587_, 0, v_typeName_1583_);
lean_ctor_set(v___x_1587_, 1, v_idx_1584_);
lean_ctor_set(v___x_1587_, 2, v___x_1586_);
v___x_1588_ = lean_unsigned_to_nat(1u);
v___x_1589_ = lean_mk_empty_array_with_capacity(v___x_1588_);
v___x_1590_ = lean_array_push(v___x_1589_, v_struct_1585_);
v___x_1591_ = l_Lean_Expr_isApp(v___y_1493_);
if (v___x_1591_ == 0)
{
lean_object* v___x_1592_; 
lean_dec(v___x_1586_);
lean_dec(v___y_1493_);
v___x_1592_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___y_1487_ = v___x_1590_;
v___y_1488_ = v___x_1587_;
v___y_1489_ = v___x_1592_;
goto v___jp_1486_;
}
else
{
lean_object* v___x_1593_; lean_object* v___x_1594_; 
v___x_1593_ = lean_mk_empty_array_with_capacity(v___x_1586_);
lean_dec(v___x_1586_);
v___x_1594_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v___y_1493_, v___x_1593_);
lean_dec(v___y_1493_);
v___y_1487_ = v___x_1590_;
v___y_1488_ = v___x_1587_;
v___y_1489_ = v___x_1594_;
goto v___jp_1486_;
}
}
default: 
{
lean_object* v___x_1595_; uint8_t v_tag_1596_; 
lean_dec_ref(v___x_1524_);
lean_dec(v___y_1493_);
v___x_1595_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0));
v_tag_1596_ = 0;
struct lean_results_1 _res = {v___x_1595_, v_tag_1596_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1609_; 
v_tag_1609_ = 1;
struct lean_results_1 _res = {v___y_1493_, v_tag_1609_};
return _res;
}
v___jp_1463_:
{
lean_object* v___x_1466_; uint8_t v_tag_1467_; 
v___x_1466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1466_, 0, v___y_1464_);
lean_ctor_set(v___x_1466_, 1, v___y_1465_);
v_tag_1467_ = 0;
struct lean_results_1 _res = {v___x_1466_, v_tag_1467_};
return _res;
}
v___jp_1468_:
{
lean_object* v___x_1471_; uint8_t v_tag_1472_; 
v___x_1471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1471_, 0, v___y_1469_);
lean_ctor_set(v___x_1471_, 1, v___y_1470_);
v_tag_1472_ = 0;
struct lean_results_1 _res = {v___x_1471_, v_tag_1472_};
return _res;
}
v___jp_1473_:
{
uint8_t v___x_1476_; 
v___x_1476_ = l_Lean_Expr_hasLooseBVars(v_b_1475_);
if (v___x_1476_ == 0)
{
lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; uint8_t v_tag_1483_; 
v___x_1477_ = lean_box(5);
v___x_1478_ = lean_unsigned_to_nat(2u);
v___x_1479_ = lean_mk_empty_array_with_capacity(v___x_1478_);
v___x_1480_ = lean_array_push(v___x_1479_, v___y_1474_);
v___x_1481_ = lean_array_push(v___x_1480_, v_b_1475_);
v___x_1482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1482_, 0, v___x_1477_);
lean_ctor_set(v___x_1482_, 1, v___x_1481_);
v_tag_1483_ = 0;
struct lean_results_1 _res = {v___x_1482_, v_tag_1483_};
return _res;
}
else
{
lean_object* v___x_1484_; uint8_t v_tag_1485_; 
lean_dec_ref(v_b_1475_);
lean_dec_ref(v___y_1474_);
v___x_1484_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0));
v_tag_1485_ = 0;
struct lean_results_1 _res = {v___x_1484_, v_tag_1485_};
return _res;
}
}
v___jp_1486_:
{
lean_object* v___x_1490_; lean_object* v___x_1491_; uint8_t v_tag_1492_; 
v___x_1490_ = l_Array_append___redArg(v___y_1487_, v___y_1489_);
lean_dec_ref(v___y_1489_);
v___x_1491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1491_, 0, v___y_1488_);
lean_ctor_set(v___x_1491_, 1, v___x_1490_);
v_tag_1492_ = 0;
struct lean_results_1 _res = {v___x_1491_, v_tag_1492_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___boxed(lean_object* v_e_1610_, lean_object* v_isMatch_1611_, lean_object* v_root_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_){
_start:
{
uint8_t v_isMatch_boxed_1618_; uint8_t v_root_boxed_1619_; lean_object* v_res_1620_; 
v_isMatch_boxed_1618_ = lean_unbox(v_isMatch_1611_);
v_root_boxed_1619_ = lean_unbox(v_root_1612_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(v_e_1610_, v_isMatch_boxed_1618_, v_root_boxed_1619_, v_a_1613_, v_a_1614_, v_a_1615_, v_a_1616_);
v_res_1620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1620_, 0, _res.v0);
}
lean_dec(v_a_1616_);
lean_dec_ref(v_a_1615_);
lean_dec(v_a_1614_);
lean_dec_ref(v_a_1613_);
return v_res_1620_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0(lean_object* v_declName_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_){
_start:
{
return l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg(v_declName_1621_, v___y_1625_);
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___boxed(lean_object* v_declName_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_){
_start:
{
lean_object* v_res_1635_; 
{
struct lean_results_1 _res = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0(v_declName_1629_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_);
v_res_1635_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1635_, 0, _res.v0);
}
lean_dec(v___y_1633_);
lean_dec_ref(v___y_1632_);
lean_dec(v___y_1631_);
lean_dec_ref(v___y_1630_);
return v_res_1635_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1(lean_object* v_inst_1636_, lean_object* v_R_1637_, lean_object* v_a_1638_, lean_object* v_b_1639_, lean_object* v_c_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg(v_a_1638_, v_b_1639_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___boxed(lean_object* v_inst_1648_, lean_object* v_R_1649_, lean_object* v_a_1650_, lean_object* v_b_1651_, lean_object* v_c_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_){
_start:
{
lean_object* v_res_1658_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1(v_inst_1648_, v_R_1649_, v_a_1650_, v_b_1651_, v_c_1652_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_);
v_res_1658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1658_, 0, _res.v0);
}
lean_dec(v___y_1656_);
lean_dec_ref(v___y_1655_);
lean_dec(v___y_1654_);
lean_dec_ref(v___y_1653_);
return v_res_1658_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_MatchClone_getMatchKeyArgs(lean_object* v_e_1659_, uint8_t v_root_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_, lean_object* v_a_1663_, lean_object* v_a_1664_){
_start:
{
uint8_t v___x_1666_; 
v___x_1666_ = 1;
return l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(v_e_1659_, v___x_1666_, v_root_1660_, v_a_1661_, v_a_1662_, v_a_1663_, v_a_1664_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getMatchKeyArgs___boxed(lean_object* v_e_1669_, lean_object* v_root_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_){
_start:
{
uint8_t v_root_boxed_1676_; lean_object* v_res_1677_; 
v_root_boxed_1676_ = lean_unbox(v_root_1670_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_getMatchKeyArgs(v_e_1669_, v_root_boxed_1676_, v_a_1671_, v_a_1672_, v_a_1673_, v_a_1674_);
v_res_1677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1677_, 0, _res.v0);
}
lean_dec(v_a_1674_);
lean_dec_ref(v_a_1673_);
lean_dec(v_a_1672_);
lean_dec_ref(v_a_1671_);
return v_res_1677_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1(void){
_start:
{
lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; 
v___x_1680_ = lean_box(0);
v___x_1681_ = lean_unsigned_to_nat(16u);
v___x_1682_ = lean_mk_array(v___x_1681_, v___x_1680_);
return v___x_1682_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2(void){
_start:
{
lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; 
v___x_1683_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1);
v___x_1684_ = lean_unsigned_to_nat(0u);
v___x_1685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1684_);
lean_ctor_set(v___x_1685_, 1, v___x_1683_);
return v___x_1685_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__4(void){
_start:
{
lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; 
v___x_1688_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__3));
v___x_1689_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_1690_ = lean_unsigned_to_nat(0u);
v___x_1691_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__0));
v___x_1692_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1692_, 0, v___x_1691_);
lean_ctor_set(v___x_1692_, 1, v___x_1690_);
lean_ctor_set(v___x_1692_, 2, v___x_1689_);
lean_ctor_set(v___x_1692_, 3, v___x_1688_);
return v___x_1692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg(){
_start:
{
lean_object* v___x_1694_; 
v___x_1694_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__4, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__4_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__4);
return v___x_1694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___boxed(lean_object* v___dummy_1695_){
_start:
{
lean_object* v_res_1696_; 
v_res_1696_ = l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg();
return v_res_1696_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0(void){
_start:
{
lean_object* v___x_1697_; 
v___x_1697_ = l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg();
return v___x_1697_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default(lean_object* v_00_u03b1_1698_){
_start:
{
lean_object* v___x_1699_; 
v___x_1699_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0);
return v___x_1699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie___redArg(){
_start:
{
lean_object* v___x_1701_; 
v___x_1701_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0);
return v___x_1701_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie___redArg___boxed(lean_object* v___dummy_1702_){
_start:
{
lean_object* v_res_1703_; 
v_res_1703_ = l_Lean_Meta_LazyDiscrTree_instInhabitedTrie___redArg();
return v_res_1703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie(lean_object* v_a_1704_){
_start:
{
lean_object* v___x_1705_; 
v___x_1705_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0);
return v___x_1705_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__1(void){
_start:
{
lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; 
v___x_1708_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_1709_ = lean_unsigned_to_nat(0u);
v___x_1710_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_1711_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1711_, 0, v___x_1710_);
lean_ctor_set(v___x_1711_, 1, v___x_1709_);
lean_ctor_set(v___x_1711_, 2, v___x_1708_);
lean_ctor_set(v___x_1711_, 3, v___x_1710_);
return v___x_1711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg(){
_start:
{
lean_object* v___x_1713_; 
v___x_1713_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__1);
return v___x_1713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___boxed(lean_object* v___dummy_1714_){
_start:
{
lean_object* v_res_1715_; 
v_res_1715_ = l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg();
return v_res_1715_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___closed__0(void){
_start:
{
lean_object* v___x_1716_; 
v___x_1716_ = l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg();
return v___x_1716_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie(lean_object* v_00_u03b1_1717_){
_start:
{
lean_object* v___x_1718_; 
v___x_1718_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___closed__0, &l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___closed__0);
return v___x_1718_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Trie_pushPending___redArg(lean_object* v_x_1719_, lean_object* v_x_1720_){
_start:
{
lean_object* v_values_1721_; lean_object* v_star_1722_; lean_object* v_children_1723_; lean_object* v_pending_1724_; lean_object* v___x_1726_; uint8_t v_isShared_1727_; uint8_t v_isSharedCheck_1732_; 
v_values_1721_ = lean_ctor_get(v_x_1719_, 0);
v_star_1722_ = lean_ctor_get(v_x_1719_, 1);
v_children_1723_ = lean_ctor_get(v_x_1719_, 2);
v_pending_1724_ = lean_ctor_get(v_x_1719_, 3);
v_isSharedCheck_1732_ = !lean_is_exclusive(v_x_1719_);
if (v_isSharedCheck_1732_ == 0)
{
v___x_1726_ = v_x_1719_;
v_isShared_1727_ = v_isSharedCheck_1732_;
goto v_resetjp_1725_;
}
else
{
lean_inc(v_pending_1724_);
lean_inc(v_children_1723_);
lean_inc(v_star_1722_);
lean_inc(v_values_1721_);
lean_dec(v_x_1719_);
v___x_1726_ = lean_box(0);
v_isShared_1727_ = v_isSharedCheck_1732_;
goto v_resetjp_1725_;
}
v_resetjp_1725_:
{
lean_object* v___x_1728_; lean_object* v___x_1730_; 
v___x_1728_ = lean_array_push(v_pending_1724_, v_x_1720_);
if (v_isShared_1727_ == 0)
{
lean_ctor_set(v___x_1726_, 3, v___x_1728_);
v___x_1730_ = v___x_1726_;
goto v_reusejp_1729_;
}
else
{
lean_object* v_reuseFailAlloc_1731_; 
v_reuseFailAlloc_1731_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1731_, 0, v_values_1721_);
lean_ctor_set(v_reuseFailAlloc_1731_, 1, v_star_1722_);
lean_ctor_set(v_reuseFailAlloc_1731_, 2, v_children_1723_);
lean_ctor_set(v_reuseFailAlloc_1731_, 3, v___x_1728_);
v___x_1730_ = v_reuseFailAlloc_1731_;
goto v_reusejp_1729_;
}
v_reusejp_1729_:
{
return v___x_1730_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Trie_pushPending(lean_object* v_00_u03b1_1733_, lean_object* v_x_1734_, lean_object* v_x_1735_){
_start:
{
lean_object* v___x_1736_; 
v___x_1736_ = l_Lean_Meta_LazyDiscrTree_Trie_pushPending___redArg(v_x_1734_, v_x_1735_);
return v___x_1736_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0(void){
_start:
{
lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; 
v___x_1737_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0);
v___x_1738_ = lean_unsigned_to_nat(1u);
v___x_1739_ = lean_mk_empty_array_with_capacity(v___x_1738_);
v___x_1740_ = lean_array_push(v___x_1739_, v___x_1737_);
return v___x_1740_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__1(void){
_start:
{
lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; 
v___x_1741_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_1742_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0);
v___x_1743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1743_, 0, v___x_1742_);
lean_ctor_set(v___x_1743_, 1, v___x_1741_);
return v___x_1743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabited___redArg(){
_start:
{
lean_object* v___x_1745_; 
v___x_1745_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__1);
return v___x_1745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___boxed(lean_object* v___dummy_1746_){
_start:
{
lean_object* v_res_1747_; 
v_res_1747_ = l_Lean_Meta_LazyDiscrTree_instInhabited___redArg();
return v_res_1747_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_1748_; 
v___x_1748_ = l_Lean_Meta_LazyDiscrTree_instInhabited___redArg();
return v___x_1748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabited(lean_object* v_00_u03b1_1749_){
_start:
{
lean_object* v___x_1750_; 
v___x_1750_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabited___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabited___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabited___closed__0);
return v___x_1750_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0(lean_object* v_msgData_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_){
_start:
{
lean_object* v___x_1757_; lean_object* v_env_1758_; uint8_t v___x_1759_; lean_object* v_env_1760_; lean_object* v___x_1761_; lean_object* v_toCold_1762_; lean_object* v_mctx_1763_; lean_object* v_lctx_1764_; lean_object* v_options_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; uint8_t v_tag_1768_; 
v___x_1757_ = lean_st_ref_get(v___y_1755_);
v_env_1758_ = lean_ctor_get(v___x_1757_, 0);
lean_inc_ref(v_env_1758_);
lean_dec(v___x_1757_);
v___x_1759_ = 0;
v_env_1760_ = l_Lean_Environment_setRecordingDeps(v_env_1758_, v___x_1759_);
v___x_1761_ = lean_st_ref_get(v___y_1753_);
v_toCold_1762_ = lean_ctor_get(v___y_1754_, 0);
v_mctx_1763_ = lean_ctor_get(v___x_1761_, 0);
lean_inc_ref(v_mctx_1763_);
lean_dec(v___x_1761_);
v_lctx_1764_ = lean_ctor_get(v___y_1752_, 2);
v_options_1765_ = lean_ctor_get(v_toCold_1762_, 2);
lean_inc_ref(v_options_1765_);
lean_inc_ref(v_lctx_1764_);
v___x_1766_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1766_, 0, v_env_1760_);
lean_ctor_set(v___x_1766_, 1, v_mctx_1763_);
lean_ctor_set(v___x_1766_, 2, v_lctx_1764_);
lean_ctor_set(v___x_1766_, 3, v_options_1765_);
v___x_1767_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1767_, 0, v___x_1766_);
lean_ctor_set(v___x_1767_, 1, v_msgData_1751_);
v_tag_1768_ = 0;
struct lean_results_1 _res = {v___x_1767_, v_tag_1768_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0___boxed(lean_object* v_msgData_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_){
_start:
{
lean_object* v_res_1775_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0(v_msgData_1769_, v___y_1770_, v___y_1771_, v___y_1772_, v___y_1773_);
v_res_1775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1775_, 0, _res.v0);
}
lean_dec(v___y_1773_);
lean_dec_ref(v___y_1772_);
lean_dec(v___y_1771_);
lean_dec_ref(v___y_1770_);
return v_res_1775_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg(lean_object* v_msg_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_){
_start:
{
lean_object* v_ref_1782_; lean_object* v___y_1783_; uint8_t v___y_1784_; lean_object* v___x_1785_; uint8_t v_tag_1786_; 
v_ref_1782_ = lean_ctor_get(v___y_1779_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0(v_msg_1776_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_);
v___y_1783_ = _res.v0;
v___y_1784_ = _res.v1;
}
lean_inc(v_ref_1782_);
v___x_1785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1785_, 0, v_ref_1782_);
lean_ctor_set(v___x_1785_, 1, v___y_1783_);
v_tag_1786_ = 1;
struct lean_results_1 _res = {v___x_1785_, v_tag_1786_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg___boxed(lean_object* v_msg_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_){
_start:
{
lean_object* v_res_1793_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg(v_msg_1787_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v_res_1793_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1793_, 0, _res.v0);
}
lean_dec(v___y_1791_);
lean_dec_ref(v___y_1790_);
lean_dec(v___y_1789_);
lean_dec_ref(v___y_1788_);
return v_res_1793_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_pushArgs___closed__1(void){
_start:
{
lean_object* v___x_1795_; lean_object* v___x_1796_; 
v___x_1795_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_pushArgs___closed__0));
v___x_1796_ = l_Lean_stringToMessageData(v___x_1795_);
return v___x_1796_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_pushArgs(uint8_t v_root_1797_, lean_object* v_todo_1798_, lean_object* v_e_1799_, lean_object* v_a_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_){
_start:
{
lean_object* v_v_1806_; uint8_t v___x_1810_; 
v___x_1810_ = l_Lean_Meta_DiscrTree_hasNoindexAnnotation(v_e_1799_);
if (v___x_1810_ == 0)
{
lean_object* v___y_1811_; uint8_t v___y_1812_; 
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_reduceDT(v_e_1799_, v_root_1797_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_);
v___y_1811_ = _res.v0;
v___y_1812_ = _res.v1;
}
if (v___y_1812_ == 0)
{
lean_object* v___x_1813_; lean_object* v_k_1815_; lean_object* v_nargs_1816_; lean_object* v_todo_1817_; lean_object* v___y_1818_; lean_object* v___y_1819_; lean_object* v___y_1820_; lean_object* v___y_1821_; 
v___x_1813_ = l_Lean_Expr_getAppFn(v___y_1811_);
switch(lean_ptr_tag(v___x_1813_))
{
case 9:
{
lean_object* v_a_1840_; 
lean_dec(v___y_1811_);
v_a_1840_ = lean_ctor_get(v___x_1813_, 0);
lean_inc_ref(v_a_1840_);
lean_dec_ref_known(v___x_1813_, 1);
v_v_1806_ = v_a_1840_;
goto v___jp_1805_;
}
case 4:
{
lean_object* v_declName_1841_; lean_object* v___y_1843_; lean_object* v___y_1844_; lean_object* v___y_1845_; lean_object* v___y_1846_; 
v_declName_1841_ = lean_ctor_get(v___x_1813_, 0);
if (v_root_1797_ == 0)
{
lean_object* v___x_1849_; 
lean_inc(v___y_1811_);
v___x_1849_ = l_Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f(v___y_1811_);
if (lean_obj_tag(v___x_1849_) == 1)
{
lean_object* v_val_1850_; 
lean_dec_ref_known(v___x_1813_, 2);
lean_dec(v___y_1811_);
v_val_1850_ = lean_ctor_get(v___x_1849_, 0);
lean_inc(v_val_1850_);
lean_dec_ref_known(v___x_1849_, 1);
v_v_1806_ = v_val_1850_;
goto v___jp_1805_;
}
else
{
lean_object* v___y_1851_; uint8_t v___y_1852_; 
lean_dec(v___x_1849_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset(v_declName_1841_, v___y_1811_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_);
v___y_1851_ = _res.v0;
v___y_1852_ = _res.v1;
}
if (v___y_1852_ == 0)
{
uint8_t v___x_1853_; 
v___x_1853_ = lean_unbox(v___y_1851_);
lean_dec(v___y_1851_);
if (v___x_1853_ == 0)
{
v___y_1843_ = v_a_1800_;
v___y_1844_ = v_a_1801_;
v___y_1845_ = v_a_1802_;
v___y_1846_ = v_a_1803_;
goto v___jp_1842_;
}
else
{
lean_object* v___x_1854_; lean_object* v___x_1855_; uint8_t v_tag_1856_; 
lean_dec_ref_known(v___x_1813_, 2);
lean_dec(v___y_1811_);
v___x_1854_ = lean_box(3);
v___x_1855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1855_, 0, v___x_1854_);
lean_ctor_set(v___x_1855_, 1, v_todo_1798_);
v_tag_1856_ = 0;
struct lean_results_1 _res = {v___x_1855_, v_tag_1856_};
return _res;
}
}
else
{
uint8_t v_tag_1857_; 
lean_dec_ref_known(v___x_1813_, 2);
lean_dec(v___y_1811_);
lean_dec_ref(v_todo_1798_);
v_tag_1857_ = 1;
struct lean_results_1 _res = {v___y_1851_, v_tag_1857_};
return _res;
}
}
}
else
{
v___y_1843_ = v_a_1800_;
v___y_1844_ = v_a_1801_;
v___y_1845_ = v_a_1802_;
v___y_1846_ = v_a_1803_;
goto v___jp_1842_;
}
v___jp_1842_:
{
lean_object* v___x_1847_; lean_object* v___x_1848_; 
v___x_1847_ = l_Lean_Expr_getAppNumArgs(v___y_1811_);
lean_inc(v___x_1847_);
lean_inc(v_declName_1841_);
v___x_1848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1848_, 0, v_declName_1841_);
lean_ctor_set(v___x_1848_, 1, v___x_1847_);
v_k_1815_ = v___x_1848_;
v_nargs_1816_ = v___x_1847_;
v_todo_1817_ = v_todo_1798_;
v___y_1818_ = v___y_1843_;
v___y_1819_ = v___y_1844_;
v___y_1820_ = v___y_1845_;
v___y_1821_ = v___y_1846_;
goto v___jp_1814_;
}
}
case 11:
{
lean_object* v_typeName_1858_; lean_object* v_idx_1859_; lean_object* v_struct_1860_; lean_object* v___x_1861_; lean_object* v___y_1863_; lean_object* v_env_1867_; uint8_t v___x_1868_; 
v_typeName_1858_ = lean_ctor_get(v___x_1813_, 0);
v_idx_1859_ = lean_ctor_get(v___x_1813_, 1);
v_struct_1860_ = lean_ctor_get(v___x_1813_, 2);
v___x_1861_ = lean_st_ref_get(v_a_1803_);
v_env_1867_ = lean_ctor_get(v___x_1861_, 0);
lean_inc_ref(v_env_1867_);
lean_dec(v___x_1861_);
v___x_1868_ = l_Lean_isClass(v_env_1867_, v_typeName_1858_);
lean_dec_ref(v_env_1867_);
if (v___x_1868_ == 0)
{
lean_inc_ref(v_struct_1860_);
v___y_1863_ = v_struct_1860_;
goto v___jp_1862_;
}
else
{
lean_object* v___x_1869_; 
lean_inc_ref(v_struct_1860_);
v___x_1869_ = l_Lean_Meta_DiscrTree_mkNoindexAnnotation(v_struct_1860_);
v___y_1863_ = v___x_1869_;
goto v___jp_1862_;
}
v___jp_1862_:
{
lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; 
v___x_1864_ = l_Lean_Expr_getAppNumArgs(v___y_1811_);
lean_inc(v___x_1864_);
lean_inc(v_idx_1859_);
lean_inc(v_typeName_1858_);
v___x_1865_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_1865_, 0, v_typeName_1858_);
lean_ctor_set(v___x_1865_, 1, v_idx_1859_);
lean_ctor_set(v___x_1865_, 2, v___x_1864_);
v___x_1866_ = lean_array_push(v_todo_1798_, v___y_1863_);
v_k_1815_ = v___x_1865_;
v_nargs_1816_ = v___x_1864_;
v_todo_1817_ = v___x_1866_;
v___y_1818_ = v_a_1800_;
v___y_1819_ = v_a_1801_;
v___y_1820_ = v_a_1802_;
v___y_1821_ = v_a_1803_;
goto v___jp_1814_;
}
}
case 1:
{
lean_object* v___x_1870_; lean_object* v___x_1871_; uint8_t v_tag_1872_; 
lean_dec_ref_known(v___x_1813_, 1);
lean_dec(v___y_1811_);
v___x_1870_ = lean_box(3);
v___x_1871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1870_);
lean_ctor_set(v___x_1871_, 1, v_todo_1798_);
v_tag_1872_ = 0;
struct lean_results_1 _res = {v___x_1871_, v_tag_1872_};
return _res;
}
case 2:
{
lean_object* v_mvarId_1873_; lean_object* v___x_1874_; uint8_t v___x_1875_; 
lean_dec(v___y_1811_);
v_mvarId_1873_ = lean_ctor_get(v___x_1813_, 0);
lean_inc(v_mvarId_1873_);
lean_dec_ref_known(v___x_1813_, 1);
v___x_1874_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_tmpMVarId));
v___x_1875_ = l_Lean_instBEqMVarId_beq(v_mvarId_1873_, v___x_1874_);
lean_dec(v_mvarId_1873_);
if (v___x_1875_ == 0)
{
lean_object* v___x_1876_; 
lean_dec_ref(v_todo_1798_);
v___x_1876_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_pushArgs___closed__1, &l_Lean_Meta_LazyDiscrTree_pushArgs___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_pushArgs___closed__1);
return l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg(v___x_1876_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_);
}
else
{
lean_object* v___x_1879_; lean_object* v___x_1880_; uint8_t v_tag_1881_; 
v___x_1879_ = lean_box(3);
v___x_1880_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1880_, 0, v___x_1879_);
lean_ctor_set(v___x_1880_, 1, v_todo_1798_);
v_tag_1881_ = 0;
struct lean_results_1 _res = {v___x_1880_, v_tag_1881_};
return _res;
}
}
case 7:
{
lean_object* v_binderType_1882_; lean_object* v_body_1883_; lean_object* v_b_1885_; uint8_t v___x_1895_; 
lean_dec(v___y_1811_);
v_binderType_1882_ = lean_ctor_get(v___x_1813_, 1);
lean_inc_ref(v_binderType_1882_);
v_body_1883_ = lean_ctor_get(v___x_1813_, 2);
lean_inc_ref(v_body_1883_);
lean_dec_ref_known(v___x_1813_, 3);
v___x_1895_ = l_Lean_Expr_hasLooseBVars(v_body_1883_);
if (v___x_1895_ == 0)
{
v_b_1885_ = v_body_1883_;
goto v___jp_1884_;
}
else
{
lean_object* v___y_1896_; uint8_t v___y_1897_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta(v_body_1883_, v_a_1802_, v_a_1803_);
v___y_1896_ = _res.v0;
v___y_1897_ = _res.v1;
}
if (v___y_1897_ == 0)
{
v_b_1885_ = v___y_1896_;
goto v___jp_1884_;
}
else
{
uint8_t v_tag_1898_; 
lean_dec_ref(v_binderType_1882_);
lean_dec_ref(v_todo_1798_);
v_tag_1898_ = 1;
struct lean_results_1 _res = {v___y_1896_, v_tag_1898_};
return _res;
}
}
v___jp_1884_:
{
uint8_t v___x_1886_; 
v___x_1886_ = l_Lean_Expr_hasLooseBVars(v_b_1885_);
if (v___x_1886_ == 0)
{
lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; uint8_t v_tag_1891_; 
v___x_1887_ = lean_box(5);
v___x_1888_ = lean_array_push(v_todo_1798_, v_binderType_1882_);
v___x_1889_ = lean_array_push(v___x_1888_, v_b_1885_);
v___x_1890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1890_, 0, v___x_1887_);
lean_ctor_set(v___x_1890_, 1, v___x_1889_);
v_tag_1891_ = 0;
struct lean_results_1 _res = {v___x_1890_, v_tag_1891_};
return _res;
}
else
{
lean_object* v___x_1892_; lean_object* v___x_1893_; uint8_t v_tag_1894_; 
lean_dec_ref(v_b_1885_);
lean_dec_ref(v_binderType_1882_);
v___x_1892_ = lean_box(4);
v___x_1893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1893_, 0, v___x_1892_);
lean_ctor_set(v___x_1893_, 1, v_todo_1798_);
v_tag_1894_ = 0;
struct lean_results_1 _res = {v___x_1893_, v_tag_1894_};
return _res;
}
}
}
default: 
{
lean_object* v___x_1899_; lean_object* v___x_1900_; uint8_t v_tag_1901_; 
lean_dec_ref(v___x_1813_);
lean_dec(v___y_1811_);
v___x_1899_ = lean_box(4);
v___x_1900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1900_, 0, v___x_1899_);
lean_ctor_set(v___x_1900_, 1, v_todo_1798_);
v_tag_1901_ = 0;
struct lean_results_1 _res = {v___x_1900_, v_tag_1901_};
return _res;
}
}
v___jp_1814_:
{
lean_object* v___y_1822_; uint8_t v___y_1823_; 
lean_inc(v_nargs_1816_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v___x_1813_, v_nargs_1816_, v___y_1818_, v___y_1819_, v___y_1820_, v___y_1821_);
v___y_1822_ = _res.v0;
v___y_1823_ = _res.v1;
}
if (v___y_1823_ == 0)
{
lean_object* v_paramInfo_1824_; lean_object* v___x_1826_; uint8_t v_isShared_1827_; uint8_t v_isSharedCheck_1837_; 
v_paramInfo_1824_ = lean_ctor_get(v___y_1822_, 0);
v_isSharedCheck_1837_ = !lean_is_exclusive(v___y_1822_);
if (v_isSharedCheck_1837_ == 0)
{
lean_object* v_unused_1838_; 
v_unused_1838_ = lean_ctor_get(v___y_1822_, 1);
lean_dec(v_unused_1838_);
v___x_1826_ = v___y_1822_;
v_isShared_1827_ = v_isSharedCheck_1837_;
goto v_resetjp_1825_;
}
else
{
lean_inc(v_paramInfo_1824_);
lean_dec(v___y_1822_);
v___x_1826_ = lean_box(0);
v_isShared_1827_ = v_isSharedCheck_1837_;
goto v_resetjp_1825_;
}
v_resetjp_1825_:
{
lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___y_1830_; uint8_t v___y_1831_; 
v___x_1828_ = lean_unsigned_to_nat(1u);
v___x_1829_ = lean_nat_sub(v_nargs_1816_, v___x_1828_);
lean_dec(v_nargs_1816_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_pushArgsAux(v_paramInfo_1824_, v___x_1829_, v___y_1811_, v_todo_1817_, v___y_1818_, v___y_1819_, v___y_1820_, v___y_1821_);
v___y_1830_ = _res.v0;
v___y_1831_ = _res.v1;
}
lean_dec_ref(v_paramInfo_1824_);
if (v___y_1831_ == 0)
{
lean_object* v___x_1833_; 
if (v_isShared_1827_ == 0)
{
lean_ctor_set(v___x_1826_, 1, v___y_1830_);
lean_ctor_set(v___x_1826_, 0, v_k_1815_);
v___x_1833_ = v___x_1826_;
goto v_reusejp_1832_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v_k_1815_);
lean_ctor_set(v_reuseFailAlloc_1835_, 1, v___y_1830_);
v___x_1833_ = v_reuseFailAlloc_1835_;
goto v_reusejp_1832_;
}
v_reusejp_1832_:
{
uint8_t v_tag_1834_; 
v_tag_1834_ = 0;
struct lean_results_1 _res = {v___x_1833_, v_tag_1834_};
return _res;
}
}
else
{
uint8_t v_tag_1836_; 
lean_del_object(v___x_1826_);
lean_dec(v_k_1815_);
v_tag_1836_ = 1;
struct lean_results_1 _res = {v___y_1830_, v_tag_1836_};
return _res;
}
}
}
else
{
uint8_t v_tag_1839_; 
lean_dec_ref(v_todo_1817_);
lean_dec(v_nargs_1816_);
lean_dec(v_k_1815_);
lean_dec(v___y_1811_);
v_tag_1839_ = 1;
struct lean_results_1 _res = {v___y_1822_, v_tag_1839_};
return _res;
}
}
}
else
{
uint8_t v_tag_1902_; 
lean_dec_ref(v_todo_1798_);
v_tag_1902_ = 1;
struct lean_results_1 _res = {v___y_1811_, v_tag_1902_};
return _res;
}
}
else
{
lean_object* v___x_1903_; lean_object* v___x_1904_; uint8_t v_tag_1905_; 
lean_dec_ref(v_e_1799_);
v___x_1903_ = lean_box(3);
v___x_1904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1904_, 0, v___x_1903_);
lean_ctor_set(v___x_1904_, 1, v_todo_1798_);
v_tag_1905_ = 0;
struct lean_results_1 _res = {v___x_1904_, v_tag_1905_};
return _res;
}
v___jp_1805_:
{
lean_object* v___x_1807_; lean_object* v___x_1808_; uint8_t v_tag_1809_; 
v___x_1807_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1807_, 0, v_v_1806_);
v___x_1808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1808_, 0, v___x_1807_);
lean_ctor_set(v___x_1808_, 1, v_todo_1798_);
v_tag_1809_ = 0;
struct lean_results_1 _res = {v___x_1808_, v_tag_1809_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushArgs___boxed(lean_object* v_root_1906_, lean_object* v_todo_1907_, lean_object* v_e_1908_, lean_object* v_a_1909_, lean_object* v_a_1910_, lean_object* v_a_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_){
_start:
{
uint8_t v_root_boxed_1914_; lean_object* v_res_1915_; 
v_root_boxed_1914_ = lean_unbox(v_root_1906_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_pushArgs(v_root_boxed_1914_, v_todo_1907_, v_e_1908_, v_a_1909_, v_a_1910_, v_a_1911_, v_a_1912_);
v_res_1915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1915_, 0, _res.v0);
}
lean_dec(v_a_1912_);
lean_dec_ref(v_a_1911_);
lean_dec(v_a_1910_);
lean_dec_ref(v_a_1909_);
return v_res_1915_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0(lean_object* v_00_u03b1_1916_, lean_object* v_msg_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg(v_msg_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___boxed(lean_object* v_00_u03b1_1925_, lean_object* v_msg_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_){
_start:
{
lean_object* v_res_1932_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0(v_00_u03b1_1925_, v_msg_1926_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_);
v_res_1932_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1932_, 0, _res.v0);
}
lean_dec(v___y_1930_);
lean_dec_ref(v___y_1929_);
lean_dec(v___y_1928_);
lean_dec_ref(v___y_1927_);
return v_res_1932_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_initCapacity(void){
_start:
{
lean_object* v___x_1933_; 
v___x_1933_ = lean_unsigned_to_nat(8u);
return v___x_1933_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_rootKey(lean_object* v_e_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_){
_start:
{
uint8_t v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; 
v___x_1940_ = 1;
v___x_1941_ = lean_unsigned_to_nat(8u);
v___x_1942_ = lean_mk_empty_array_with_capacity(v___x_1941_);
return l_Lean_Meta_LazyDiscrTree_pushArgs(v___x_1940_, v___x_1942_, v_e_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_rootKey___boxed(lean_object* v_e_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_){
_start:
{
lean_object* v_res_1951_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_rootKey(v_e_1945_, v_a_1946_, v_a_1947_, v_a_1948_, v_a_1949_);
v_res_1951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1951_, 0, _res.v0);
}
lean_dec(v_a_1949_);
lean_dec_ref(v_a_1948_);
lean_dec(v_a_1947_);
lean_dec_ref(v_a_1946_);
return v_res_1951_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_buildPath(lean_object* v_op_1952_, uint8_t v_root_1953_, lean_object* v_todo_1954_, lean_object* v_keys_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_){
_start:
{
lean_object* v___x_1961_; lean_object* v___x_1962_; uint8_t v___x_1963_; 
v___x_1961_ = lean_array_get_size(v_todo_1954_);
v___x_1962_ = lean_unsigned_to_nat(0u);
v___x_1963_ = lean_nat_dec_eq(v___x_1961_, v___x_1962_);
if (v___x_1963_ == 0)
{
lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v_e_1967_; lean_object* v_todo_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; 
v___x_1964_ = l_Lean_instInhabitedExpr;
v___x_1965_ = lean_unsigned_to_nat(1u);
v___x_1966_ = lean_nat_sub(v___x_1961_, v___x_1965_);
v_e_1967_ = lean_array_get(v___x_1964_, v_todo_1954_, v___x_1966_);
lean_dec(v___x_1966_);
v_todo_1968_ = lean_array_pop(v_todo_1954_);
v___x_1969_ = lean_box(v_root_1953_);
lean_inc_ref(v_op_1952_);
lean_inc(v_a_1959_);
lean_inc_ref(v_a_1958_);
lean_inc(v_a_1957_);
lean_inc_ref(v_a_1956_);
v___x_1970_ = lean_apply_8(v_op_1952_, v___x_1969_, v_todo_1968_, v_e_1967_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, lean_box(0));
if (lean_ptr_tag(v___x_1970_) == 0)
{
lean_object* v_a_1971_; lean_object* v_fst_1972_; lean_object* v_snd_1973_; lean_object* v___x_1974_; 
v_a_1971_ = lean_ctor_get(v___x_1970_, 0);
lean_inc(v_a_1971_);
lean_dec_ref_known(v___x_1970_, 1);
v_fst_1972_ = lean_ctor_get(v_a_1971_, 0);
lean_inc(v_fst_1972_);
v_snd_1973_ = lean_ctor_get(v_a_1971_, 1);
lean_inc(v_snd_1973_);
lean_dec(v_a_1971_);
v___x_1974_ = lean_array_push(v_keys_1955_, v_fst_1972_);
v_root_1953_ = v___x_1963_;
v_todo_1954_ = v_snd_1973_;
v_keys_1955_ = v___x_1974_;
goto _start;
}
else
{
lean_object* v_a_1977_; uint8_t v_tag_1978_; 
lean_dec_ref(v_keys_1955_);
lean_dec_ref(v_op_1952_);
v_a_1977_ = lean_ctor_get(v___x_1970_, 0);
lean_inc(v_a_1977_);
lean_dec_ref_known(v___x_1970_, 1);
v_tag_1978_ = 1;
struct lean_results_1 _res = {v_a_1977_, v_tag_1978_};
return _res;
}
}
else
{
uint8_t v_tag_1979_; 
lean_dec_ref(v_todo_1954_);
lean_dec_ref(v_op_1952_);
v_tag_1979_ = 0;
struct lean_results_1 _res = {v_keys_1955_, v_tag_1979_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_buildPath___boxed(lean_object* v_op_1980_, lean_object* v_root_1981_, lean_object* v_todo_1982_, lean_object* v_keys_1983_, lean_object* v_a_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_){
_start:
{
uint8_t v_root_boxed_1989_; lean_object* v_res_1990_; 
v_root_boxed_1989_ = lean_unbox(v_root_1981_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_buildPath(v_op_1980_, v_root_boxed_1989_, v_todo_1982_, v_keys_1983_, v_a_1984_, v_a_1985_, v_a_1986_, v_a_1987_);
v_res_1990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1990_, 0, _res.v0);
}
lean_dec(v_a_1987_);
lean_dec_ref(v_a_1986_);
lean_dec(v_a_1985_);
lean_dec_ref(v_a_1984_);
return v_res_1990_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_patternPath(lean_object* v_e_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_){
_start:
{
lean_object* v_op_1998_; lean_object* v___x_1999_; lean_object* v_todo_2000_; uint8_t v___x_2001_; lean_object* v___x_2002_; 
v_op_1998_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_patternPath___closed__0));
v___x_1999_ = lean_unsigned_to_nat(8u);
v_todo_2000_ = lean_mk_empty_array_with_capacity(v___x_1999_);
v___x_2001_ = 1;
lean_inc_ref(v_todo_2000_);
v___x_2002_ = lean_array_push(v_todo_2000_, v_e_1992_);
return l_Lean_Meta_LazyDiscrTree_buildPath(v_op_1998_, v___x_2001_, v___x_2002_, v_todo_2000_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_patternPath___boxed(lean_object* v_e_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_){
_start:
{
lean_object* v_res_2011_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_patternPath(v_e_2005_, v_a_2006_, v_a_2007_, v_a_2008_, v_a_2009_);
v_res_2011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2011_, 0, _res.v0);
}
lean_dec(v_a_2009_);
lean_dec_ref(v_a_2008_);
lean_dec(v_a_2007_);
lean_dec_ref(v_a_2006_);
return v_res_2011_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_targetPath___lam__0(uint8_t v_root_2012_, lean_object* v_todo_2013_, lean_object* v_e_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_){
_start:
{
uint8_t v___x_2020_; lean_object* v___y_2021_; uint8_t v___y_2022_; 
v___x_2020_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(v_e_2014_, v___x_2020_, v_root_2012_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_);
v___y_2021_ = _res.v0;
v___y_2022_ = _res.v1;
}
if (v___y_2022_ == 0)
{
lean_object* v_fst_2023_; lean_object* v_snd_2024_; lean_object* v___x_2026_; uint8_t v_isShared_2027_; uint8_t v_isSharedCheck_2033_; 
v_fst_2023_ = lean_ctor_get(v___y_2021_, 0);
v_snd_2024_ = lean_ctor_get(v___y_2021_, 1);
v_isSharedCheck_2033_ = !lean_is_exclusive(v___y_2021_);
if (v_isSharedCheck_2033_ == 0)
{
v___x_2026_ = v___y_2021_;
v_isShared_2027_ = v_isSharedCheck_2033_;
goto v_resetjp_2025_;
}
else
{
lean_inc(v_snd_2024_);
lean_inc(v_fst_2023_);
lean_dec(v___y_2021_);
v___x_2026_ = lean_box(0);
v_isShared_2027_ = v_isSharedCheck_2033_;
goto v_resetjp_2025_;
}
v_resetjp_2025_:
{
lean_object* v___x_2028_; lean_object* v___x_2030_; 
v___x_2028_ = l_Array_append___redArg(v_todo_2013_, v_snd_2024_);
lean_dec(v_snd_2024_);
if (v_isShared_2027_ == 0)
{
lean_ctor_set(v___x_2026_, 1, v___x_2028_);
v___x_2030_ = v___x_2026_;
goto v_reusejp_2029_;
}
else
{
lean_object* v_reuseFailAlloc_2032_; 
v_reuseFailAlloc_2032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2032_, 0, v_fst_2023_);
lean_ctor_set(v_reuseFailAlloc_2032_, 1, v___x_2028_);
v___x_2030_ = v_reuseFailAlloc_2032_;
goto v_reusejp_2029_;
}
v_reusejp_2029_:
{
uint8_t v_tag_2031_; 
v_tag_2031_ = 0;
struct lean_results_1 _res = {v___x_2030_, v_tag_2031_};
return _res;
}
}
}
else
{
lean_dec_ref(v_todo_2013_);
struct lean_results_1 _res = {v___y_2021_, v___y_2022_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_targetPath___lam__0___boxed(lean_object* v_root_2034_, lean_object* v_todo_2035_, lean_object* v_e_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_){
_start:
{
uint8_t v_root_boxed_2042_; lean_object* v_res_2043_; 
v_root_boxed_2042_ = lean_unbox(v_root_2034_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_targetPath___lam__0(v_root_boxed_2042_, v_todo_2035_, v_e_2036_, v___y_2037_, v___y_2038_, v___y_2039_, v___y_2040_);
v_res_2043_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2043_, 0, _res.v0);
}
lean_dec(v___y_2040_);
lean_dec_ref(v___y_2039_);
lean_dec(v___y_2038_);
lean_dec_ref(v___y_2037_);
return v_res_2043_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_targetPath(lean_object* v_e_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_){
_start:
{
lean_object* v_op_2051_; lean_object* v___x_2052_; lean_object* v_todo_2053_; uint8_t v___x_2054_; lean_object* v___x_2055_; 
v_op_2051_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_targetPath___closed__0));
v___x_2052_ = lean_unsigned_to_nat(8u);
v_todo_2053_ = lean_mk_empty_array_with_capacity(v___x_2052_);
v___x_2054_ = 1;
lean_inc_ref(v_todo_2053_);
v___x_2055_ = lean_array_push(v_todo_2053_, v_e_2045_);
return l_Lean_Meta_LazyDiscrTree_buildPath(v_op_2051_, v___x_2054_, v___x_2055_, v_todo_2053_, v_a_2046_, v_a_2047_, v_a_2048_, v_a_2049_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_targetPath___boxed(lean_object* v_e_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_){
_start:
{
lean_object* v_res_2064_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_targetPath(v_e_2058_, v_a_2059_, v_a_2060_, v_a_2061_, v_a_2062_);
v_res_2064_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2064_, 0, _res.v0);
}
lean_dec(v_a_2062_);
lean_dec_ref(v_a_2061_);
lean_dec(v_a_2060_);
lean_dec_ref(v_a_2059_);
return v_res_2064_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0(lean_object* v_tries_2065_, lean_object* v_m_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_){
_start:
{
lean_object* v___x_2072_; lean_object* v___x_2073_; 
v___x_2072_ = lean_st_mk_ref(v_tries_2065_);
lean_inc(v___x_2072_);
v___x_2073_ = lean_apply_6(v_m_2066_, v___x_2072_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_, lean_box(0));
if (lean_ptr_tag(v___x_2073_) == 0)
{
lean_object* v_a_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; uint8_t v_tag_2077_; 
v_a_2074_ = lean_ctor_get(v___x_2073_, 0);
lean_inc(v_a_2074_);
lean_dec_ref_known(v___x_2073_, 1);
v___x_2075_ = lean_st_ref_get(v___x_2072_);
lean_dec(v___x_2072_);
v___x_2076_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2076_, 0, v_a_2074_);
lean_ctor_set(v___x_2076_, 1, v___x_2075_);
v_tag_2077_ = 0;
struct lean_results_1 _res = {v___x_2076_, v_tag_2077_};
return _res;
}
else
{
lean_object* v_a_2078_; uint8_t v_tag_2079_; 
lean_dec(v___x_2072_);
v_a_2078_ = lean_ctor_get(v___x_2073_, 0);
lean_inc(v_a_2078_);
lean_dec_ref_known(v___x_2073_, 1);
v_tag_2079_ = 1;
struct lean_results_1 _res = {v_a_2078_, v_tag_2079_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0___boxed(lean_object* v_tries_2080_, lean_object* v_m_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_){
_start:
{
lean_object* v_res_2087_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0(v_tries_2080_, v_m_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_);
v_res_2087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2087_, 0, _res.v0);
}
return v_res_2087_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_runMatch___redArg(lean_object* v_d_2088_, lean_object* v_m_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_, lean_object* v_a_2092_, lean_object* v_a_2093_){
_start:
{
lean_object* v_tries_2095_; lean_object* v_roots_2096_; lean_object* v___x_2098_; uint8_t v_isShared_2099_; uint8_t v_isSharedCheck_2137_; 
v_tries_2095_ = lean_ctor_get(v_d_2088_, 0);
v_roots_2096_ = lean_ctor_get(v_d_2088_, 1);
v_isSharedCheck_2137_ = !lean_is_exclusive(v_d_2088_);
if (v_isSharedCheck_2137_ == 0)
{
v___x_2098_ = v_d_2088_;
v_isShared_2099_ = v_isSharedCheck_2137_;
goto v_resetjp_2097_;
}
else
{
lean_inc(v_roots_2096_);
lean_inc(v_tries_2095_);
lean_dec(v_d_2088_);
v___x_2098_ = lean_box(0);
v_isShared_2099_ = v_isSharedCheck_2137_;
goto v_resetjp_2097_;
}
v_resetjp_2097_:
{
lean_object* v___y_2101_; lean_object* v___x_2118_; uint8_t v_transparency_2119_; uint8_t v___x_2120_; uint8_t v___x_2121_; 
v___x_2118_ = l_Lean_Meta_Context_config(v_a_2090_);
v_transparency_2119_ = lean_ctor_get_uint8(v___x_2118_, 9);
lean_dec_ref(v___x_2118_);
v___x_2120_ = 2;
v___x_2121_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2119_, v___x_2120_);
if (v___x_2121_ == 0)
{
lean_object* v_keyedConfig_2122_; uint8_t v_trackZetaDelta_2123_; lean_object* v_zetaDeltaSet_2124_; lean_object* v_lctx_2125_; lean_object* v_localInstances_2126_; lean_object* v_defEqCtx_x3f_2127_; lean_object* v_synthPendingDepth_2128_; lean_object* v_customCanUnfoldPredicate_x3f_2129_; uint8_t v_univApprox_2130_; uint8_t v_inTypeClassResolution_2131_; uint8_t v_cacheInferType_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; 
v_keyedConfig_2122_ = lean_ctor_get(v_a_2090_, 0);
v_trackZetaDelta_2123_ = lean_ctor_get_uint8(v_a_2090_, sizeof(void*)*7);
v_zetaDeltaSet_2124_ = lean_ctor_get(v_a_2090_, 1);
v_lctx_2125_ = lean_ctor_get(v_a_2090_, 2);
v_localInstances_2126_ = lean_ctor_get(v_a_2090_, 3);
v_defEqCtx_x3f_2127_ = lean_ctor_get(v_a_2090_, 4);
v_synthPendingDepth_2128_ = lean_ctor_get(v_a_2090_, 5);
v_customCanUnfoldPredicate_x3f_2129_ = lean_ctor_get(v_a_2090_, 6);
v_univApprox_2130_ = lean_ctor_get_uint8(v_a_2090_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2131_ = lean_ctor_get_uint8(v_a_2090_, sizeof(void*)*7 + 2);
v_cacheInferType_2132_ = lean_ctor_get_uint8(v_a_2090_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2122_);
v___x_2133_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2120_, v_keyedConfig_2122_);
lean_inc(v_customCanUnfoldPredicate_x3f_2129_);
lean_inc(v_synthPendingDepth_2128_);
lean_inc(v_defEqCtx_x3f_2127_);
lean_inc_ref(v_localInstances_2126_);
lean_inc_ref(v_lctx_2125_);
lean_inc(v_zetaDeltaSet_2124_);
v___x_2134_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2134_, 0, v___x_2133_);
lean_ctor_set(v___x_2134_, 1, v_zetaDeltaSet_2124_);
lean_ctor_set(v___x_2134_, 2, v_lctx_2125_);
lean_ctor_set(v___x_2134_, 3, v_localInstances_2126_);
lean_ctor_set(v___x_2134_, 4, v_defEqCtx_x3f_2127_);
lean_ctor_set(v___x_2134_, 5, v_synthPendingDepth_2128_);
lean_ctor_set(v___x_2134_, 6, v_customCanUnfoldPredicate_x3f_2129_);
lean_ctor_set_uint8(v___x_2134_, sizeof(void*)*7, v_trackZetaDelta_2123_);
lean_ctor_set_uint8(v___x_2134_, sizeof(void*)*7 + 1, v_univApprox_2130_);
lean_ctor_set_uint8(v___x_2134_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2131_);
lean_ctor_set_uint8(v___x_2134_, sizeof(void*)*7 + 3, v_cacheInferType_2132_);
lean_inc(v_a_2093_);
lean_inc_ref(v_a_2092_);
lean_inc(v_a_2091_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0(v_tries_2095_, v_m_2089_, v___x_2134_, v_a_2091_, v_a_2092_, v_a_2093_);
v___x_2135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2135_, 0, _res.v0);
}
v___y_2101_ = v___x_2135_;
goto v___jp_2100_;
}
else
{
lean_object* v___x_2136_; 
lean_inc(v_a_2093_);
lean_inc_ref(v_a_2092_);
lean_inc(v_a_2091_);
lean_inc_ref(v_a_2090_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0(v_tries_2095_, v_m_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_);
v___x_2136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2136_, 0, _res.v0);
}
v___y_2101_ = v___x_2136_;
goto v___jp_2100_;
}
v___jp_2100_:
{
if (lean_ptr_tag(v___y_2101_) == 0)
{
lean_object* v_a_2102_; lean_object* v_fst_2103_; lean_object* v_snd_2104_; lean_object* v___x_2106_; uint8_t v_isShared_2107_; uint8_t v_isSharedCheck_2115_; 
v_a_2102_ = lean_ctor_get(v___y_2101_, 0);
lean_inc(v_a_2102_);
lean_dec_ref_known(v___y_2101_, 1);
v_fst_2103_ = lean_ctor_get(v_a_2102_, 0);
v_snd_2104_ = lean_ctor_get(v_a_2102_, 1);
v_isSharedCheck_2115_ = !lean_is_exclusive(v_a_2102_);
if (v_isSharedCheck_2115_ == 0)
{
v___x_2106_ = v_a_2102_;
v_isShared_2107_ = v_isSharedCheck_2115_;
goto v_resetjp_2105_;
}
else
{
lean_inc(v_snd_2104_);
lean_inc(v_fst_2103_);
lean_dec(v_a_2102_);
v___x_2106_ = lean_box(0);
v_isShared_2107_ = v_isSharedCheck_2115_;
goto v_resetjp_2105_;
}
v_resetjp_2105_:
{
lean_object* v___x_2109_; 
if (v_isShared_2099_ == 0)
{
lean_ctor_set(v___x_2098_, 0, v_snd_2104_);
v___x_2109_ = v___x_2098_;
goto v_reusejp_2108_;
}
else
{
lean_object* v_reuseFailAlloc_2114_; 
v_reuseFailAlloc_2114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2114_, 0, v_snd_2104_);
lean_ctor_set(v_reuseFailAlloc_2114_, 1, v_roots_2096_);
v___x_2109_ = v_reuseFailAlloc_2114_;
goto v_reusejp_2108_;
}
v_reusejp_2108_:
{
lean_object* v___x_2111_; 
if (v_isShared_2107_ == 0)
{
lean_ctor_set(v___x_2106_, 1, v___x_2109_);
v___x_2111_ = v___x_2106_;
goto v_reusejp_2110_;
}
else
{
lean_object* v_reuseFailAlloc_2113_; 
v_reuseFailAlloc_2113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2113_, 0, v_fst_2103_);
lean_ctor_set(v_reuseFailAlloc_2113_, 1, v___x_2109_);
v___x_2111_ = v_reuseFailAlloc_2113_;
goto v_reusejp_2110_;
}
v_reusejp_2110_:
{
uint8_t v_tag_2112_; 
v_tag_2112_ = 0;
struct lean_results_1 _res = {v___x_2111_, v_tag_2112_};
return _res;
}
}
}
}
else
{
lean_object* v_a_2116_; uint8_t v_tag_2117_; 
lean_del_object(v___x_2098_);
lean_dec_ref(v_roots_2096_);
v_a_2116_ = lean_ctor_get(v___y_2101_, 0);
lean_inc(v_a_2116_);
lean_dec_ref_known(v___y_2101_, 1);
v_tag_2117_ = 1;
struct lean_results_1 _res = {v_a_2116_, v_tag_2117_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___redArg___boxed(lean_object* v_d_2138_, lean_object* v_m_2139_, lean_object* v_a_2140_, lean_object* v_a_2141_, lean_object* v_a_2142_, lean_object* v_a_2143_, lean_object* v_a_2144_){
_start:
{
lean_object* v_res_2145_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_d_2138_, v_m_2139_, v_a_2140_, v_a_2141_, v_a_2142_, v_a_2143_);
v_res_2145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2145_, 0, _res.v0);
}
lean_dec(v_a_2143_);
lean_dec_ref(v_a_2142_);
lean_dec(v_a_2141_);
lean_dec_ref(v_a_2140_);
return v_res_2145_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_runMatch(lean_object* v_00_u03b1_2146_, lean_object* v_00_u03b2_2147_, lean_object* v_d_2148_, lean_object* v_m_2149_, lean_object* v_a_2150_, lean_object* v_a_2151_, lean_object* v_a_2152_, lean_object* v_a_2153_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_d_2148_, v_m_2149_, v_a_2150_, v_a_2151_, v_a_2152_, v_a_2153_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___boxed(lean_object* v_00_u03b1_2157_, lean_object* v_00_u03b2_2158_, lean_object* v_d_2159_, lean_object* v_m_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_, lean_object* v_a_2163_, lean_object* v_a_2164_, lean_object* v_a_2165_){
_start:
{
lean_object* v_res_2166_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_runMatch(v_00_u03b1_2157_, v_00_u03b2_2158_, v_d_2159_, v_m_2160_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_);
v_res_2166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2166_, 0, _res.v0);
}
lean_dec(v_a_2164_);
lean_dec_ref(v_a_2163_);
lean_dec(v_a_2162_);
lean_dec_ref(v_a_2161_);
return v_res_2166_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_setTrie___redArg(lean_object* v_i_2167_, lean_object* v_v_2168_, lean_object* v_a_2169_){
_start:
{
lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; uint8_t v_tag_2175_; 
v___x_2171_ = lean_st_ref_take(v_a_2169_);
v___x_2172_ = lean_box(0);
v___x_2173_ = lean_array_set(v___x_2171_, v_i_2167_, v_v_2168_);
v___x_2174_ = lean_st_ref_put(v_a_2169_, v___x_2173_);
v_tag_2175_ = 0;
struct lean_results_1 _res = {v___x_2172_, v_tag_2175_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_setTrie___redArg___boxed(lean_object* v_i_2176_, lean_object* v_v_2177_, lean_object* v_a_2178_, lean_object* v_a_2179_){
_start:
{
lean_object* v_res_2180_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_setTrie___redArg(v_i_2176_, v_v_2177_, v_a_2178_);
v_res_2180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2180_, 0, _res.v0);
}
lean_dec(v_a_2178_);
lean_dec(v_i_2176_);
return v_res_2180_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_setTrie(lean_object* v_00_u03b1_2181_, lean_object* v_i_2182_, lean_object* v_v_2183_, lean_object* v_a_2184_, lean_object* v_a_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_setTrie___redArg(v_i_2182_, v_v_2183_, v_a_2184_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_setTrie___boxed(lean_object* v_00_u03b1_2192_, lean_object* v_i_2193_, lean_object* v_v_2194_, lean_object* v_a_2195_, lean_object* v_a_2196_, lean_object* v_a_2197_, lean_object* v_a_2198_, lean_object* v_a_2199_, lean_object* v_a_2200_){
_start:
{
lean_object* v_res_2201_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_setTrie(v_00_u03b1_2192_, v_i_2193_, v_v_2194_, v_a_2195_, v_a_2196_, v_a_2197_, v_a_2198_, v_a_2199_);
v_res_2201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2201_, 0, _res.v0);
}
lean_dec(v_a_2199_);
lean_dec_ref(v_a_2198_);
lean_dec(v_a_2197_);
lean_dec_ref(v_a_2196_);
lean_dec(v_a_2195_);
lean_dec(v_i_2193_);
return v_res_2201_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___redArg___lam__0(lean_object* v_e_2202_, lean_object* v_a_2203_){
_start:
{
lean_object* v_sz_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; 
v_sz_2204_ = lean_array_get_size(v_a_2203_);
v___x_2205_ = lean_unsigned_to_nat(0u);
v___x_2206_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_2207_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_2208_ = lean_unsigned_to_nat(1u);
v___x_2209_ = lean_mk_empty_array_with_capacity(v___x_2208_);
v___x_2210_ = lean_array_push(v___x_2209_, v_e_2202_);
v___x_2211_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2211_, 0, v___x_2206_);
lean_ctor_set(v___x_2211_, 1, v___x_2205_);
lean_ctor_set(v___x_2211_, 2, v___x_2207_);
lean_ctor_set(v___x_2211_, 3, v___x_2210_);
v___x_2212_ = lean_array_push(v_a_2203_, v___x_2211_);
v___x_2213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2213_, 0, v_sz_2204_);
lean_ctor_set(v___x_2213_, 1, v___x_2212_);
return v___x_2213_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___redArg(lean_object* v_inst_2214_, lean_object* v_e_2215_){
_start:
{
lean_object* v_modifyGet_2216_; lean_object* v___f_2217_; lean_object* v___x_2218_; 
v_modifyGet_2216_ = lean_ctor_get(v_inst_2214_, 2);
lean_inc(v_modifyGet_2216_);
lean_dec_ref(v_inst_2214_);
v___f_2217_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_newTrie___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2217_, 0, v_e_2215_);
v___x_2218_ = lean_apply_2(v_modifyGet_2216_, lean_box(0), v___f_2217_);
return v___x_2218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie(lean_object* v_m_2219_, lean_object* v_00_u03b1_2220_, lean_object* v_inst_2221_, lean_object* v_inst_2222_, lean_object* v_e_2223_){
_start:
{
lean_object* v___x_2224_; 
v___x_2224_ = l_Lean_Meta_LazyDiscrTree_newTrie___redArg(v_inst_2222_, v_e_2223_);
return v___x_2224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___boxed(lean_object* v_m_2225_, lean_object* v_00_u03b1_2226_, lean_object* v_inst_2227_, lean_object* v_inst_2228_, lean_object* v_e_2229_){
_start:
{
lean_object* v_res_2230_; 
v_res_2230_ = l_Lean_Meta_LazyDiscrTree_newTrie(v_m_2225_, v_00_u03b1_2226_, v_inst_2227_, v_inst_2228_, v_e_2229_);
lean_dec_ref(v_inst_2227_);
return v_res_2230_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(lean_object* v_i_2231_, lean_object* v_e_2232_, lean_object* v_a_2233_){
_start:
{
lean_object* v___x_2235_; lean_object* v_fst_2237_; lean_object* v_snd_2238_; lean_object* v___x_2241_; lean_object* v___x_2242_; uint8_t v___x_2243_; 
v___x_2235_ = lean_st_ref_take(v_a_2233_);
v___x_2241_ = lean_box(0);
v___x_2242_ = lean_array_get_size(v___x_2235_);
v___x_2243_ = lean_nat_dec_lt(v_i_2231_, v___x_2242_);
if (v___x_2243_ == 0)
{
lean_dec_ref(v_e_2232_);
v_fst_2237_ = v___x_2241_;
v_snd_2238_ = v___x_2235_;
goto v___jp_2236_;
}
else
{
lean_object* v_xs_2244_; lean_object* v_v_2245_; lean_object* v_xs_x27_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; 
v_xs_2244_ = lean_ensure_exclusive_array(v___x_2235_);
v_v_2245_ = lean_array_fget_borrowed(v_xs_2244_, v_i_2231_);
v_xs_x27_2246_ = lean_array_fset_exclusive_no_dec(v_xs_2244_, v_i_2231_, v___x_2241_);
v___x_2247_ = l_Lean_Meta_LazyDiscrTree_Trie_pushPending___redArg(v_v_2245_, v_e_2232_);
v___x_2248_ = lean_array_fset(v_xs_x27_2246_, v_i_2231_, v___x_2247_);
v_fst_2237_ = v___x_2241_;
v_snd_2238_ = v___x_2248_;
goto v___jp_2236_;
}
v___jp_2236_:
{
lean_object* v___x_2239_; uint8_t v_tag_2240_; 
v___x_2239_ = lean_st_ref_put(v_a_2233_, v_snd_2238_);
v_tag_2240_ = 0;
struct lean_results_1 _res = {v_fst_2237_, v_tag_2240_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg___boxed(lean_object* v_i_2249_, lean_object* v_e_2250_, lean_object* v_a_2251_, lean_object* v_a_2252_){
_start:
{
lean_object* v_res_2253_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(v_i_2249_, v_e_2250_, v_a_2251_);
v_res_2253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2253_, 0, _res.v0);
}
lean_dec(v_a_2251_);
lean_dec(v_i_2249_);
return v_res_2253_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie(lean_object* v_00_u03b1_2254_, lean_object* v_i_2255_, lean_object* v_e_2256_, lean_object* v_a_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(v_i_2255_, v_e_2256_, v_a_2257_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___boxed(lean_object* v_00_u03b1_2265_, lean_object* v_i_2266_, lean_object* v_e_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_){
_start:
{
lean_object* v_res_2274_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie(v_00_u03b1_2265_, v_i_2266_, v_e_2267_, v_a_2268_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_);
v_res_2274_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2274_, 0, _res.v0);
}
lean_dec(v_a_2272_);
lean_dec_ref(v_a_2271_);
lean_dec(v_a_2270_);
lean_dec_ref(v_a_2269_);
lean_dec(v_a_2268_);
lean_dec(v_i_2266_);
return v_res_2274_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___lam__0(lean_object* v_x_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_){
_start:
{
lean_object* v___x_2282_; 
lean_inc(v___y_2276_);
v___x_2282_ = lean_apply_6(v_x_2275_, v___y_2276_, v___y_2277_, v___y_2278_, v___y_2279_, v___y_2280_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2282_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2282_);
lean_dec_ref(v___x_2282_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___lam__0___boxed(lean_object* v_x_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_){
_start:
{
lean_object* v_res_2290_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___lam__0(v_x_2283_, v___y_2284_, v___y_2285_, v___y_2286_, v___y_2287_, v___y_2288_);
v_res_2290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2290_, 0, _res.v0);
}
lean_dec(v___y_2284_);
return v_res_2290_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg(lean_object* v_lctx_2291_, lean_object* v_localInsts_2292_, lean_object* v_x_2293_, lean_object* v___y_2294_, lean_object* v___y_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_){
_start:
{
lean_object* v___f_2300_; lean_object* v___y_2301_; uint8_t v___y_2302_; 
lean_inc(v___y_2294_);
v___f_2300_ = lean_alloc_closure((void*)(l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2300_, 0, v_x_2293_);
lean_closure_set(v___f_2300_, 1, v___y_2294_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_2291_, v_localInsts_2292_, v___f_2300_, v___y_2295_, v___y_2296_, v___y_2297_, v___y_2298_);
v___y_2301_ = _res.v0;
v___y_2302_ = _res.v1;
}
if (v___y_2302_ == 0)
{
struct lean_results_1 _res = {v___y_2301_, v___y_2302_};
return _res;
}
else
{
uint8_t v_tag_2303_; 
v_tag_2303_ = 1;
struct lean_results_1 _res = {v___y_2301_, v_tag_2303_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___boxed(lean_object* v_lctx_2304_, lean_object* v_localInsts_2305_, lean_object* v_x_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_){
_start:
{
lean_object* v_res_2313_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg(v_lctx_2304_, v_localInsts_2305_, v_x_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_);
v_res_2313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2313_, 0, _res.v0);
}
lean_dec(v___y_2311_);
lean_dec_ref(v___y_2310_);
lean_dec(v___y_2309_);
lean_dec_ref(v___y_2308_);
lean_dec(v___y_2307_);
return v_res_2313_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0(lean_object* v_00_u03b1_2314_, lean_object* v_00_u03b1_2315_, lean_object* v_lctx_2316_, lean_object* v_localInsts_2317_, lean_object* v_x_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_){
_start:
{
return l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg(v_lctx_2316_, v_localInsts_2317_, v_x_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_, v___y_2323_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___boxed(lean_object* v_00_u03b1_2327_, lean_object* v_00_u03b1_2328_, lean_object* v_lctx_2329_, lean_object* v_localInsts_2330_, lean_object* v_x_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_){
_start:
{
lean_object* v_res_2338_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0(v_00_u03b1_2327_, v_00_u03b1_2328_, v_lctx_2329_, v_localInsts_2330_, v_x_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_);
v_res_2338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2338_, 0, _res.v0);
}
lean_dec(v___y_2336_);
lean_dec_ref(v___y_2335_);
lean_dec(v___y_2334_);
lean_dec_ref(v___y_2333_);
lean_dec(v___y_2332_);
return v_res_2338_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(lean_object* v_e_2339_, lean_object* v___y_2340_){
_start:
{
lean_object* v___x_2342_; lean_object* v_sz_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; uint8_t v_tag_2353_; 
v___x_2342_ = lean_st_ref_take(v___y_2340_);
v_sz_2343_ = lean_array_get_size(v___x_2342_);
v___x_2344_ = lean_unsigned_to_nat(0u);
v___x_2345_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_2346_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_2347_ = lean_unsigned_to_nat(1u);
v___x_2348_ = lean_mk_empty_array_with_capacity(v___x_2347_);
v___x_2349_ = lean_array_push(v___x_2348_, v_e_2339_);
v___x_2350_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2350_, 0, v___x_2345_);
lean_ctor_set(v___x_2350_, 1, v___x_2344_);
lean_ctor_set(v___x_2350_, 2, v___x_2346_);
lean_ctor_set(v___x_2350_, 3, v___x_2349_);
v___x_2351_ = lean_array_push(v___x_2342_, v___x_2350_);
v___x_2352_ = lean_st_ref_put(v___y_2340_, v___x_2351_);
v_tag_2353_ = 0;
struct lean_results_1 _res = {v_sz_2343_, v_tag_2353_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg___boxed(lean_object* v_e_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_){
_start:
{
lean_object* v_res_2357_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(v_e_2354_, v___y_2355_);
v_res_2357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2357_, 0, _res.v0);
}
lean_dec(v___y_2355_);
return v_res_2357_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2(lean_object* v_00_u03b1_2358_, lean_object* v_e_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(v_e_2359_, v___y_2360_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___boxed(lean_object* v_00_u03b1_2368_, lean_object* v_e_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_){
_start:
{
lean_object* v_res_2376_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2(v_00_u03b1_2368_, v_e_2369_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_, v___y_2374_);
v_res_2376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2376_, 0, _res.v0);
}
lean_dec(v___y_2374_);
lean_dec_ref(v___y_2373_);
lean_dec(v___y_2372_);
lean_dec_ref(v___y_2371_);
lean_dec(v___y_2370_);
return v_res_2376_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___lam__0(uint8_t v___x_2377_, lean_object* v_todo_2378_, lean_object* v_e_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_pushArgs(v___x_2377_, v_todo_2378_, v_e_2379_, v___y_2381_, v___y_2382_, v___y_2383_, v___y_2384_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___lam__0___boxed(lean_object* v___x_2388_, lean_object* v_todo_2389_, lean_object* v_e_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_){
_start:
{
uint8_t v___x_2844__boxed_2397_; lean_object* v_res_2398_; 
v___x_2844__boxed_2397_ = lean_unbox(v___x_2388_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___lam__0(v___x_2844__boxed_2397_, v_todo_2389_, v_e_2390_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_);
v_res_2398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2398_, 0, _res.v0);
}
lean_dec(v___y_2395_);
lean_dec_ref(v___y_2394_);
lean_dec(v___y_2393_);
lean_dec_ref(v___y_2392_);
lean_dec(v___y_2391_);
return v_res_2398_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6___redArg(lean_object* v_a_2399_, lean_object* v_b_2400_, lean_object* v_x_2401_){
_start:
{
if (!lean_is_scalar(v_x_2401_))
{
lean_object* v_key_2402_; lean_object* v_value_2403_; lean_object* v_tail_2404_; lean_object* v___x_2406_; uint8_t v_isShared_2407_; uint8_t v_isSharedCheck_2416_; 
v_key_2402_ = lean_ctor_get(v_x_2401_, 0);
v_value_2403_ = lean_ctor_get(v_x_2401_, 1);
v_tail_2404_ = lean_ctor_get(v_x_2401_, 2);
v_isSharedCheck_2416_ = !lean_is_exclusive(v_x_2401_);
if (v_isSharedCheck_2416_ == 0)
{
v___x_2406_ = v_x_2401_;
v_isShared_2407_ = v_isSharedCheck_2416_;
goto v_resetjp_2405_;
}
else
{
lean_inc(v_tail_2404_);
lean_inc(v_value_2403_);
lean_inc(v_key_2402_);
lean_dec(v_x_2401_);
v___x_2406_ = lean_box(0);
v_isShared_2407_ = v_isSharedCheck_2416_;
goto v_resetjp_2405_;
}
v_resetjp_2405_:
{
uint8_t v___x_2408_; 
v___x_2408_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_key_2402_, v_a_2399_);
if (v___x_2408_ == 0)
{
lean_object* v___x_2409_; lean_object* v___x_2411_; 
v___x_2409_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6___redArg(v_a_2399_, v_b_2400_, v_tail_2404_);
if (v_isShared_2407_ == 0)
{
lean_ctor_set(v___x_2406_, 2, v___x_2409_);
v___x_2411_ = v___x_2406_;
goto v_reusejp_2410_;
}
else
{
lean_object* v_reuseFailAlloc_2412_; 
v_reuseFailAlloc_2412_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2412_, 0, v_key_2402_);
lean_ctor_set(v_reuseFailAlloc_2412_, 1, v_value_2403_);
lean_ctor_set(v_reuseFailAlloc_2412_, 2, v___x_2409_);
v___x_2411_ = v_reuseFailAlloc_2412_;
goto v_reusejp_2410_;
}
v_reusejp_2410_:
{
return v___x_2411_;
}
}
else
{
lean_object* v___x_2414_; 
lean_dec(v_value_2403_);
lean_dec(v_key_2402_);
if (v_isShared_2407_ == 0)
{
lean_ctor_set(v___x_2406_, 1, v_b_2400_);
lean_ctor_set(v___x_2406_, 0, v_a_2399_);
v___x_2414_ = v___x_2406_;
goto v_reusejp_2413_;
}
else
{
lean_object* v_reuseFailAlloc_2415_; 
v_reuseFailAlloc_2415_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2415_, 0, v_a_2399_);
lean_ctor_set(v_reuseFailAlloc_2415_, 1, v_b_2400_);
lean_ctor_set(v_reuseFailAlloc_2415_, 2, v_tail_2404_);
v___x_2414_ = v_reuseFailAlloc_2415_;
goto v_reusejp_2413_;
}
v_reusejp_2413_:
{
return v___x_2414_;
}
}
}
}
else
{
lean_dec(v_b_2400_);
lean_dec(v_a_2399_);
return v_x_2401_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg(lean_object* v_a_2417_, lean_object* v_x_2418_){
_start:
{
if (!lean_is_scalar(v_x_2418_))
{
lean_object* v_key_2420_; lean_object* v_tail_2421_; uint8_t v___x_2422_; 
v_key_2420_ = lean_ctor_get(v_x_2418_, 0);
v_tail_2421_ = lean_ctor_get(v_x_2418_, 2);
v___x_2422_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_key_2420_, v_a_2417_);
if (v___x_2422_ == 0)
{
v_x_2418_ = v_tail_2421_;
goto _start;
}
else
{
return v___x_2422_;
}
}
else
{
uint8_t v___x_2419_; 
v___x_2419_ = 0;
return v___x_2419_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg___boxed(lean_object* v_a_2424_, lean_object* v_x_2425_){
_start:
{
uint8_t v_res_2426_; lean_object* v_r_2427_; 
v_res_2426_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg(v_a_2424_, v_x_2425_);
lean_dec(v_x_2425_);
lean_dec(v_a_2424_);
v_r_2427_ = lean_box(v_res_2426_);
return v_r_2427_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6_spec__7___redArg(lean_object* v_x_2428_, lean_object* v_x_2429_){
_start:
{
if (!lean_is_scalar(v_x_2429_))
{
lean_object* v_key_2430_; lean_object* v_value_2431_; lean_object* v_tail_2432_; lean_object* v___x_2434_; uint8_t v_isShared_2435_; uint8_t v_isSharedCheck_2455_; 
v_key_2430_ = lean_ctor_get(v_x_2429_, 0);
v_value_2431_ = lean_ctor_get(v_x_2429_, 1);
v_tail_2432_ = lean_ctor_get(v_x_2429_, 2);
v_isSharedCheck_2455_ = !lean_is_exclusive(v_x_2429_);
if (v_isSharedCheck_2455_ == 0)
{
v___x_2434_ = v_x_2429_;
v_isShared_2435_ = v_isSharedCheck_2455_;
goto v_resetjp_2433_;
}
else
{
lean_inc(v_tail_2432_);
lean_inc(v_value_2431_);
lean_inc(v_key_2430_);
lean_dec(v_x_2429_);
v___x_2434_ = lean_box(0);
v_isShared_2435_ = v_isSharedCheck_2455_;
goto v_resetjp_2433_;
}
v_resetjp_2433_:
{
lean_object* v___x_2436_; uint64_t v___x_2437_; uint64_t v___x_2438_; uint64_t v___x_2439_; uint64_t v_fold_2440_; uint64_t v___x_2441_; uint64_t v___x_2442_; uint64_t v___x_2443_; size_t v___x_2444_; size_t v___x_2445_; size_t v___x_2446_; size_t v___x_2447_; size_t v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2451_; 
v___x_2436_ = lean_array_get_size(v_x_2428_);
v___x_2437_ = l_Lean_Meta_LazyDiscrTree_Key_hash(v_key_2430_);
v___x_2438_ = 32ULL;
v___x_2439_ = lean_uint64_shift_right(v___x_2437_, v___x_2438_);
v_fold_2440_ = lean_uint64_xor(v___x_2437_, v___x_2439_);
v___x_2441_ = 16ULL;
v___x_2442_ = lean_uint64_shift_right(v_fold_2440_, v___x_2441_);
v___x_2443_ = lean_uint64_xor(v_fold_2440_, v___x_2442_);
v___x_2444_ = lean_uint64_to_usize(v___x_2443_);
v___x_2445_ = lean_usize_of_nat(v___x_2436_);
v___x_2446_ = ((size_t)1ULL);
v___x_2447_ = lean_usize_sub(v___x_2445_, v___x_2446_);
v___x_2448_ = lean_usize_land(v___x_2444_, v___x_2447_);
v___x_2449_ = lean_array_uget_borrowed(v_x_2428_, v___x_2448_);
lean_inc(v___x_2449_);
if (v_isShared_2435_ == 0)
{
lean_ctor_set(v___x_2434_, 2, v___x_2449_);
v___x_2451_ = v___x_2434_;
goto v_reusejp_2450_;
}
else
{
lean_object* v_reuseFailAlloc_2454_; 
v_reuseFailAlloc_2454_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2454_, 0, v_key_2430_);
lean_ctor_set(v_reuseFailAlloc_2454_, 1, v_value_2431_);
lean_ctor_set(v_reuseFailAlloc_2454_, 2, v___x_2449_);
v___x_2451_ = v_reuseFailAlloc_2454_;
goto v_reusejp_2450_;
}
v_reusejp_2450_:
{
lean_object* v___x_2452_; 
v___x_2452_ = lean_array_uset(v_x_2428_, v___x_2448_, v___x_2451_);
v_x_2428_ = v___x_2452_;
v_x_2429_ = v_tail_2432_;
goto _start;
}
}
}
else
{
return v_x_2428_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6___redArg(lean_object* v_i_2456_, lean_object* v_source_2457_, lean_object* v_target_2458_){
_start:
{
lean_object* v___x_2459_; uint8_t v___x_2460_; 
v___x_2459_ = lean_array_get_size(v_source_2457_);
v___x_2460_ = lean_nat_dec_lt(v_i_2456_, v___x_2459_);
if (v___x_2460_ == 0)
{
lean_dec_ref(v_source_2457_);
lean_dec(v_i_2456_);
return v_target_2458_;
}
else
{
lean_object* v_xs_2461_; lean_object* v_es_2462_; lean_object* v___x_2463_; lean_object* v_source_2464_; lean_object* v_target_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; 
v_xs_2461_ = lean_ensure_exclusive_array(v_source_2457_);
v_es_2462_ = lean_array_fget_borrowed(v_xs_2461_, v_i_2456_);
v___x_2463_ = lean_box(0);
v_source_2464_ = lean_array_fset_exclusive_no_dec(v_xs_2461_, v_i_2456_, v___x_2463_);
v_target_2465_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6_spec__7___redArg(v_target_2458_, v_es_2462_);
v___x_2466_ = lean_unsigned_to_nat(1u);
v___x_2467_ = lean_nat_add(v_i_2456_, v___x_2466_);
lean_dec(v_i_2456_);
v_i_2456_ = v___x_2467_;
v_source_2457_ = v_source_2464_;
v_target_2458_ = v_target_2465_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5___redArg(lean_object* v_data_2469_){
_start:
{
lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v_nbuckets_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; 
v___x_2470_ = lean_array_get_size(v_data_2469_);
v___x_2471_ = lean_unsigned_to_nat(2u);
v_nbuckets_2472_ = lean_nat_mul(v___x_2470_, v___x_2471_);
v___x_2473_ = lean_unsigned_to_nat(0u);
v___x_2474_ = lean_box(0);
v___x_2475_ = lean_mk_array(v_nbuckets_2472_, v___x_2474_);
v___x_2476_ = lean_array_propagate_mark(v_data_2469_, v___x_2475_);
v___x_2477_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6___redArg(v___x_2473_, v_data_2469_, v___x_2476_);
return v___x_2477_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3___redArg(lean_object* v_m_2478_, lean_object* v_a_2479_, lean_object* v_b_2480_){
_start:
{
lean_object* v_size_2481_; lean_object* v_buckets_2482_; lean_object* v___x_2484_; uint8_t v_isShared_2485_; uint8_t v_isSharedCheck_2525_; 
v_size_2481_ = lean_ctor_get(v_m_2478_, 0);
v_buckets_2482_ = lean_ctor_get(v_m_2478_, 1);
v_isSharedCheck_2525_ = !lean_is_exclusive(v_m_2478_);
if (v_isSharedCheck_2525_ == 0)
{
v___x_2484_ = v_m_2478_;
v_isShared_2485_ = v_isSharedCheck_2525_;
goto v_resetjp_2483_;
}
else
{
lean_inc(v_buckets_2482_);
lean_inc(v_size_2481_);
lean_dec(v_m_2478_);
v___x_2484_ = lean_box(0);
v_isShared_2485_ = v_isSharedCheck_2525_;
goto v_resetjp_2483_;
}
v_resetjp_2483_:
{
lean_object* v___x_2486_; uint64_t v___x_2487_; uint64_t v___x_2488_; uint64_t v___x_2489_; uint64_t v_fold_2490_; uint64_t v___x_2491_; uint64_t v___x_2492_; uint64_t v___x_2493_; size_t v___x_2494_; size_t v___x_2495_; size_t v___x_2496_; size_t v___x_2497_; size_t v___x_2498_; lean_object* v_bkt_2499_; uint8_t v___x_2500_; 
v___x_2486_ = lean_array_get_size(v_buckets_2482_);
v___x_2487_ = l_Lean_Meta_LazyDiscrTree_Key_hash(v_a_2479_);
v___x_2488_ = 32ULL;
v___x_2489_ = lean_uint64_shift_right(v___x_2487_, v___x_2488_);
v_fold_2490_ = lean_uint64_xor(v___x_2487_, v___x_2489_);
v___x_2491_ = 16ULL;
v___x_2492_ = lean_uint64_shift_right(v_fold_2490_, v___x_2491_);
v___x_2493_ = lean_uint64_xor(v_fold_2490_, v___x_2492_);
v___x_2494_ = lean_uint64_to_usize(v___x_2493_);
v___x_2495_ = lean_usize_of_nat(v___x_2486_);
v___x_2496_ = ((size_t)1ULL);
v___x_2497_ = lean_usize_sub(v___x_2495_, v___x_2496_);
v___x_2498_ = lean_usize_land(v___x_2494_, v___x_2497_);
v_bkt_2499_ = lean_array_uget_borrowed(v_buckets_2482_, v___x_2498_);
v___x_2500_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg(v_a_2479_, v_bkt_2499_);
if (v___x_2500_ == 0)
{
lean_object* v___x_2501_; lean_object* v_size_x27_2502_; lean_object* v___x_2503_; lean_object* v_buckets_x27_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; uint8_t v___x_2510_; 
v___x_2501_ = lean_unsigned_to_nat(1u);
v_size_x27_2502_ = lean_nat_add(v_size_2481_, v___x_2501_);
lean_dec(v_size_2481_);
lean_inc(v_bkt_2499_);
v___x_2503_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2503_, 0, v_a_2479_);
lean_ctor_set(v___x_2503_, 1, v_b_2480_);
lean_ctor_set(v___x_2503_, 2, v_bkt_2499_);
v_buckets_x27_2504_ = lean_array_uset(v_buckets_2482_, v___x_2498_, v___x_2503_);
v___x_2505_ = lean_unsigned_to_nat(4u);
v___x_2506_ = lean_nat_mul(v_size_x27_2502_, v___x_2505_);
v___x_2507_ = lean_unsigned_to_nat(3u);
v___x_2508_ = lean_nat_div(v___x_2506_, v___x_2507_);
lean_dec(v___x_2506_);
v___x_2509_ = lean_array_get_size(v_buckets_x27_2504_);
v___x_2510_ = lean_nat_dec_le(v___x_2508_, v___x_2509_);
lean_dec(v___x_2508_);
if (v___x_2510_ == 0)
{
lean_object* v_val_2511_; lean_object* v___x_2513_; 
v_val_2511_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5___redArg(v_buckets_x27_2504_);
if (v_isShared_2485_ == 0)
{
lean_ctor_set(v___x_2484_, 1, v_val_2511_);
lean_ctor_set(v___x_2484_, 0, v_size_x27_2502_);
v___x_2513_ = v___x_2484_;
goto v_reusejp_2512_;
}
else
{
lean_object* v_reuseFailAlloc_2514_; 
v_reuseFailAlloc_2514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2514_, 0, v_size_x27_2502_);
lean_ctor_set(v_reuseFailAlloc_2514_, 1, v_val_2511_);
v___x_2513_ = v_reuseFailAlloc_2514_;
goto v_reusejp_2512_;
}
v_reusejp_2512_:
{
return v___x_2513_;
}
}
else
{
lean_object* v___x_2516_; 
if (v_isShared_2485_ == 0)
{
lean_ctor_set(v___x_2484_, 1, v_buckets_x27_2504_);
lean_ctor_set(v___x_2484_, 0, v_size_x27_2502_);
v___x_2516_ = v___x_2484_;
goto v_reusejp_2515_;
}
else
{
lean_object* v_reuseFailAlloc_2517_; 
v_reuseFailAlloc_2517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2517_, 0, v_size_x27_2502_);
lean_ctor_set(v_reuseFailAlloc_2517_, 1, v_buckets_x27_2504_);
v___x_2516_ = v_reuseFailAlloc_2517_;
goto v_reusejp_2515_;
}
v_reusejp_2515_:
{
return v___x_2516_;
}
}
}
else
{
lean_object* v___x_2518_; lean_object* v_buckets_x27_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2523_; 
lean_inc(v_bkt_2499_);
v___x_2518_ = lean_box(0);
v_buckets_x27_2519_ = lean_array_uset(v_buckets_2482_, v___x_2498_, v___x_2518_);
v___x_2520_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6___redArg(v_a_2479_, v_b_2480_, v_bkt_2499_);
v___x_2521_ = lean_array_uset(v_buckets_x27_2519_, v___x_2498_, v___x_2520_);
if (v_isShared_2485_ == 0)
{
lean_ctor_set(v___x_2484_, 1, v___x_2521_);
v___x_2523_ = v___x_2484_;
goto v_reusejp_2522_;
}
else
{
lean_object* v_reuseFailAlloc_2524_; 
v_reuseFailAlloc_2524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2524_, 0, v_size_2481_);
lean_ctor_set(v_reuseFailAlloc_2524_, 1, v___x_2521_);
v___x_2523_ = v_reuseFailAlloc_2524_;
goto v_reusejp_2522_;
}
v_reusejp_2522_:
{
return v___x_2523_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg(lean_object* v_a_2526_, lean_object* v_x_2527_){
_start:
{
if (!lean_is_scalar(v_x_2527_))
{
lean_object* v_key_2529_; lean_object* v_value_2530_; lean_object* v_tail_2531_; uint8_t v___x_2532_; 
v_key_2529_ = lean_ctor_get(v_x_2527_, 0);
v_value_2530_ = lean_ctor_get(v_x_2527_, 1);
v_tail_2531_ = lean_ctor_get(v_x_2527_, 2);
v___x_2532_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_key_2529_, v_a_2526_);
if (v___x_2532_ == 0)
{
v_x_2527_ = v_tail_2531_;
goto _start;
}
else
{
lean_object* v___x_2534_; 
lean_inc(v_value_2530_);
v___x_2534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2534_, 0, v_value_2530_);
return v___x_2534_;
}
}
else
{
lean_object* v___x_2528_; 
v___x_2528_ = lean_box(0);
return v___x_2528_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg___boxed(lean_object* v_a_2535_, lean_object* v_x_2536_){
_start:
{
lean_object* v_res_2537_; 
v_res_2537_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg(v_a_2535_, v_x_2536_);
lean_dec(v_x_2536_);
lean_dec(v_a_2535_);
return v_res_2537_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(lean_object* v_m_2538_, lean_object* v_a_2539_){
_start:
{
lean_object* v_buckets_2540_; lean_object* v___x_2541_; uint64_t v___x_2542_; uint64_t v___x_2543_; uint64_t v___x_2544_; uint64_t v_fold_2545_; uint64_t v___x_2546_; uint64_t v___x_2547_; uint64_t v___x_2548_; size_t v___x_2549_; size_t v___x_2550_; size_t v___x_2551_; size_t v___x_2552_; size_t v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; 
v_buckets_2540_ = lean_ctor_get(v_m_2538_, 1);
v___x_2541_ = lean_array_get_size(v_buckets_2540_);
v___x_2542_ = l_Lean_Meta_LazyDiscrTree_Key_hash(v_a_2539_);
v___x_2543_ = 32ULL;
v___x_2544_ = lean_uint64_shift_right(v___x_2542_, v___x_2543_);
v_fold_2545_ = lean_uint64_xor(v___x_2542_, v___x_2544_);
v___x_2546_ = 16ULL;
v___x_2547_ = lean_uint64_shift_right(v_fold_2545_, v___x_2546_);
v___x_2548_ = lean_uint64_xor(v_fold_2545_, v___x_2547_);
v___x_2549_ = lean_uint64_to_usize(v___x_2548_);
v___x_2550_ = lean_usize_of_nat(v___x_2541_);
v___x_2551_ = ((size_t)1ULL);
v___x_2552_ = lean_usize_sub(v___x_2550_, v___x_2551_);
v___x_2553_ = lean_usize_land(v___x_2549_, v___x_2552_);
v___x_2554_ = lean_array_uget_borrowed(v_buckets_2540_, v___x_2553_);
v___x_2555_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg(v_a_2539_, v___x_2554_);
return v___x_2555_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg___boxed(lean_object* v_m_2556_, lean_object* v_a_2557_){
_start:
{
lean_object* v_res_2558_; 
v_res_2558_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_m_2556_, v_a_2557_);
lean_dec(v_a_2557_);
lean_dec_ref(v_m_2556_);
return v_res_2558_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg(lean_object* v_p_2559_, lean_object* v_entry_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_, lean_object* v_a_2564_, lean_object* v_a_2565_){
_start:
{
lean_object* v_snd_2567_; lean_object* v_snd_2568_; lean_object* v_fst_2569_; lean_object* v_fst_2570_; lean_object* v_snd_2571_; lean_object* v_fst_2572_; lean_object* v___x_2574_; uint8_t v_isShared_2575_; uint8_t v_isSharedCheck_2656_; 
v_snd_2567_ = lean_ctor_get(v_p_2559_, 1);
v_snd_2568_ = lean_ctor_get(v_entry_2560_, 1);
lean_inc(v_snd_2568_);
v_fst_2569_ = lean_ctor_get(v_p_2559_, 0);
v_fst_2570_ = lean_ctor_get(v_snd_2567_, 0);
v_snd_2571_ = lean_ctor_get(v_snd_2567_, 1);
v_fst_2572_ = lean_ctor_get(v_entry_2560_, 0);
v_isSharedCheck_2656_ = !lean_is_exclusive(v_entry_2560_);
if (v_isSharedCheck_2656_ == 0)
{
lean_object* v_unused_2657_; 
v_unused_2657_ = lean_ctor_get(v_entry_2560_, 1);
lean_dec(v_unused_2657_);
v___x_2574_ = v_entry_2560_;
v_isShared_2575_ = v_isSharedCheck_2656_;
goto v_resetjp_2573_;
}
else
{
lean_inc(v_fst_2572_);
lean_dec(v_entry_2560_);
v___x_2574_ = lean_box(0);
v_isShared_2575_ = v_isSharedCheck_2656_;
goto v_resetjp_2573_;
}
v_resetjp_2573_:
{
lean_object* v_fst_2576_; lean_object* v_snd_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; uint8_t v___x_2580_; 
v_fst_2576_ = lean_ctor_get(v_snd_2568_, 0);
lean_inc(v_fst_2576_);
v_snd_2577_ = lean_ctor_get(v_snd_2568_, 1);
v___x_2578_ = lean_array_get_size(v_fst_2572_);
v___x_2579_ = lean_unsigned_to_nat(0u);
v___x_2580_ = lean_nat_dec_eq(v___x_2578_, v___x_2579_);
if (v___x_2580_ == 0)
{
lean_object* v_fst_2581_; lean_object* v_snd_2582_; lean_object* v___x_2584_; uint8_t v_isShared_2585_; uint8_t v_isSharedCheck_2644_; 
v_fst_2581_ = lean_ctor_get(v_fst_2576_, 0);
v_snd_2582_ = lean_ctor_get(v_fst_2576_, 1);
v_isSharedCheck_2644_ = !lean_is_exclusive(v_fst_2576_);
if (v_isSharedCheck_2644_ == 0)
{
v___x_2584_ = v_fst_2576_;
v_isShared_2585_ = v_isSharedCheck_2644_;
goto v_resetjp_2583_;
}
else
{
lean_inc(v_snd_2582_);
lean_inc(v_fst_2581_);
lean_dec(v_fst_2576_);
v___x_2584_ = lean_box(0);
v_isShared_2585_ = v_isSharedCheck_2644_;
goto v_resetjp_2583_;
}
v_resetjp_2583_:
{
lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v_e_2589_; lean_object* v_todo_2590_; lean_object* v___x_2591_; lean_object* v___f_2592_; lean_object* v___y_2593_; uint8_t v___y_2594_; 
v___x_2586_ = l_Lean_instInhabitedExpr;
v___x_2587_ = lean_unsigned_to_nat(1u);
v___x_2588_ = lean_nat_sub(v___x_2578_, v___x_2587_);
v_e_2589_ = lean_array_get(v___x_2586_, v_fst_2572_, v___x_2588_);
lean_dec(v___x_2588_);
v_todo_2590_ = lean_array_pop(v_fst_2572_);
v___x_2591_ = lean_box(v___x_2580_);
v___f_2592_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_2592_, 0, v___x_2591_);
lean_closure_set(v___f_2592_, 1, v_todo_2590_);
lean_closure_set(v___f_2592_, 2, v_e_2589_);
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg(v_fst_2581_, v_snd_2582_, v___f_2592_, v_a_2561_, v_a_2562_, v_a_2563_, v_a_2564_, v_a_2565_);
v___y_2593_ = _res.v0;
v___y_2594_ = _res.v1;
}
if (v___y_2594_ == 0)
{
lean_object* v_fst_2595_; lean_object* v_snd_2596_; lean_object* v___x_2598_; uint8_t v_isShared_2599_; uint8_t v_isSharedCheck_2642_; 
v_fst_2595_ = lean_ctor_get(v___y_2593_, 0);
v_snd_2596_ = lean_ctor_get(v___y_2593_, 1);
v_isSharedCheck_2642_ = !lean_is_exclusive(v___y_2593_);
if (v_isSharedCheck_2642_ == 0)
{
v___x_2598_ = v___y_2593_;
v_isShared_2599_ = v_isSharedCheck_2642_;
goto v_resetjp_2597_;
}
else
{
lean_inc(v_snd_2596_);
lean_inc(v_fst_2595_);
lean_dec(v___y_2593_);
v___x_2598_ = lean_box(0);
v_isShared_2599_ = v_isSharedCheck_2642_;
goto v_resetjp_2597_;
}
v_resetjp_2597_:
{
lean_object* v___x_2600_; uint8_t v___x_2601_; 
v___x_2600_ = lean_box(3);
v___x_2601_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_fst_2595_, v___x_2600_);
if (v___x_2601_ == 0)
{
lean_object* v___x_2602_; 
v___x_2602_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_snd_2571_, v_fst_2595_);
if (!lean_is_scalar(v___x_2602_))
{
lean_object* v_val_2616_; lean_object* v___x_2618_; 
lean_dec(v_fst_2595_);
lean_del_object(v___x_2584_);
lean_del_object(v___x_2574_);
v_val_2616_ = lean_ctor_get(v___x_2602_, 0);
lean_inc(v_val_2616_);
lean_dec_ref_known(v___x_2602_, 1);
if (v_isShared_2599_ == 0)
{
lean_ctor_set(v___x_2598_, 1, v_snd_2568_);
lean_ctor_set(v___x_2598_, 0, v_snd_2596_);
v___x_2618_ = v___x_2598_;
goto v_reusejp_2617_;
}
else
{
lean_object* v_reuseFailAlloc_2622_; 
v_reuseFailAlloc_2622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2622_, 0, v_snd_2596_);
lean_ctor_set(v_reuseFailAlloc_2622_, 1, v_snd_2568_);
v___x_2618_ = v_reuseFailAlloc_2622_;
goto v_reusejp_2617_;
}
v_reusejp_2617_:
{
lean_object* v___y_2619_; uint8_t v___y_2620_; uint8_t v_tag_2621_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(v_val_2616_, v___x_2618_, v_a_2561_);
v___y_2619_ = _res.v0;
v___y_2620_ = _res.v1;
}
lean_dec(v_val_2616_);
lean_dec(v___y_2619_);
v_tag_2621_ = 0;
struct lean_results_1 _res = {v_p_2559_, v_tag_2621_};
return _res;
}
}
else
{
lean_object* v___x_2604_; 
lean_inc(v_snd_2571_);
lean_inc(v_fst_2570_);
lean_inc(v_fst_2569_);
lean_dec_ref(v_p_2559_);
if (v_isShared_2599_ == 0)
{
lean_ctor_set(v___x_2598_, 1, v_snd_2568_);
lean_ctor_set(v___x_2598_, 0, v_snd_2596_);
v___x_2604_ = v___x_2598_;
goto v_reusejp_2603_;
}
else
{
lean_object* v_reuseFailAlloc_2615_; 
v_reuseFailAlloc_2615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2615_, 0, v_snd_2596_);
lean_ctor_set(v_reuseFailAlloc_2615_, 1, v_snd_2568_);
v___x_2604_ = v_reuseFailAlloc_2615_;
goto v_reusejp_2603_;
}
v_reusejp_2603_:
{
lean_object* v___y_2605_; uint8_t v___y_2606_; lean_object* v___x_2607_; lean_object* v___x_2609_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(v___x_2604_, v_a_2561_);
v___y_2605_ = _res.v0;
v___y_2606_ = _res.v1;
}
v___x_2607_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3___redArg(v_snd_2571_, v_fst_2595_, v___y_2605_);
if (v_isShared_2585_ == 0)
{
lean_ctor_set(v___x_2584_, 1, v___x_2607_);
lean_ctor_set(v___x_2584_, 0, v_fst_2570_);
v___x_2609_ = v___x_2584_;
goto v_reusejp_2608_;
}
else
{
lean_object* v_reuseFailAlloc_2614_; 
v_reuseFailAlloc_2614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2614_, 0, v_fst_2570_);
lean_ctor_set(v_reuseFailAlloc_2614_, 1, v___x_2607_);
v___x_2609_ = v_reuseFailAlloc_2614_;
goto v_reusejp_2608_;
}
v_reusejp_2608_:
{
lean_object* v___x_2611_; 
if (v_isShared_2575_ == 0)
{
lean_ctor_set(v___x_2574_, 1, v___x_2609_);
lean_ctor_set(v___x_2574_, 0, v_fst_2569_);
v___x_2611_ = v___x_2574_;
goto v_reusejp_2610_;
}
else
{
lean_object* v_reuseFailAlloc_2613_; 
v_reuseFailAlloc_2613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2613_, 0, v_fst_2569_);
lean_ctor_set(v_reuseFailAlloc_2613_, 1, v___x_2609_);
v___x_2611_ = v_reuseFailAlloc_2613_;
goto v_reusejp_2610_;
}
v_reusejp_2610_:
{
uint8_t v_tag_2612_; 
v_tag_2612_ = 0;
struct lean_results_1 _res = {v___x_2611_, v_tag_2612_};
return _res;
}
}
}
}
}
else
{
uint8_t v___x_2623_; 
lean_dec(v_fst_2595_);
v___x_2623_ = lean_nat_dec_eq(v_fst_2570_, v___x_2579_);
if (v___x_2623_ == 0)
{
lean_object* v___x_2625_; 
lean_del_object(v___x_2584_);
lean_del_object(v___x_2574_);
if (v_isShared_2599_ == 0)
{
lean_ctor_set(v___x_2598_, 1, v_snd_2568_);
lean_ctor_set(v___x_2598_, 0, v_snd_2596_);
v___x_2625_ = v___x_2598_;
goto v_reusejp_2624_;
}
else
{
lean_object* v_reuseFailAlloc_2629_; 
v_reuseFailAlloc_2629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2629_, 0, v_snd_2596_);
lean_ctor_set(v_reuseFailAlloc_2629_, 1, v_snd_2568_);
v___x_2625_ = v_reuseFailAlloc_2629_;
goto v_reusejp_2624_;
}
v_reusejp_2624_:
{
lean_object* v___y_2626_; uint8_t v___y_2627_; uint8_t v_tag_2628_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(v_fst_2570_, v___x_2625_, v_a_2561_);
v___y_2626_ = _res.v0;
v___y_2627_ = _res.v1;
}
lean_dec(v___y_2626_);
v_tag_2628_ = 0;
struct lean_results_1 _res = {v_p_2559_, v_tag_2628_};
return _res;
}
}
else
{
lean_object* v___x_2631_; 
lean_inc(v_snd_2571_);
lean_inc(v_fst_2569_);
lean_dec_ref(v_p_2559_);
if (v_isShared_2599_ == 0)
{
lean_ctor_set(v___x_2598_, 1, v_snd_2568_);
lean_ctor_set(v___x_2598_, 0, v_snd_2596_);
v___x_2631_ = v___x_2598_;
goto v_reusejp_2630_;
}
else
{
lean_object* v_reuseFailAlloc_2641_; 
v_reuseFailAlloc_2641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2641_, 0, v_snd_2596_);
lean_ctor_set(v_reuseFailAlloc_2641_, 1, v_snd_2568_);
v___x_2631_ = v_reuseFailAlloc_2641_;
goto v_reusejp_2630_;
}
v_reusejp_2630_:
{
lean_object* v___y_2632_; uint8_t v___y_2633_; lean_object* v___x_2635_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(v___x_2631_, v_a_2561_);
v___y_2632_ = _res.v0;
v___y_2633_ = _res.v1;
}
if (v_isShared_2585_ == 0)
{
lean_ctor_set(v___x_2584_, 1, v_snd_2571_);
lean_ctor_set(v___x_2584_, 0, v___y_2632_);
v___x_2635_ = v___x_2584_;
goto v_reusejp_2634_;
}
else
{
lean_object* v_reuseFailAlloc_2640_; 
v_reuseFailAlloc_2640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2640_, 0, v___y_2632_);
lean_ctor_set(v_reuseFailAlloc_2640_, 1, v_snd_2571_);
v___x_2635_ = v_reuseFailAlloc_2640_;
goto v_reusejp_2634_;
}
v_reusejp_2634_:
{
lean_object* v___x_2637_; 
if (v_isShared_2575_ == 0)
{
lean_ctor_set(v___x_2574_, 1, v___x_2635_);
lean_ctor_set(v___x_2574_, 0, v_fst_2569_);
v___x_2637_ = v___x_2574_;
goto v_reusejp_2636_;
}
else
{
lean_object* v_reuseFailAlloc_2639_; 
v_reuseFailAlloc_2639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2639_, 0, v_fst_2569_);
lean_ctor_set(v_reuseFailAlloc_2639_, 1, v___x_2635_);
v___x_2637_ = v_reuseFailAlloc_2639_;
goto v_reusejp_2636_;
}
v_reusejp_2636_:
{
uint8_t v_tag_2638_; 
v_tag_2638_ = 0;
struct lean_results_1 _res = {v___x_2637_, v_tag_2638_};
return _res;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_2643_; 
lean_del_object(v___x_2584_);
lean_del_object(v___x_2574_);
lean_dec(v_snd_2568_);
lean_dec_ref(v_p_2559_);
v_tag_2643_ = 1;
struct lean_results_1 _res = {v___y_2593_, v_tag_2643_};
return _res;
}
}
}
else
{
lean_object* v___x_2646_; uint8_t v_isShared_2647_; uint8_t v_isSharedCheck_2653_; 
lean_inc(v_snd_2577_);
lean_inc(v_fst_2569_);
lean_inc(v_snd_2567_);
lean_dec(v_fst_2576_);
lean_del_object(v___x_2574_);
lean_dec(v_fst_2572_);
lean_dec_ref(v_p_2559_);
v_isSharedCheck_2653_ = !lean_is_exclusive(v_snd_2568_);
if (v_isSharedCheck_2653_ == 0)
{
lean_object* v_unused_2654_; lean_object* v_unused_2655_; 
v_unused_2654_ = lean_ctor_get(v_snd_2568_, 1);
lean_dec(v_unused_2654_);
v_unused_2655_ = lean_ctor_get(v_snd_2568_, 0);
lean_dec(v_unused_2655_);
v___x_2646_ = v_snd_2568_;
v_isShared_2647_ = v_isSharedCheck_2653_;
goto v_resetjp_2645_;
}
else
{
lean_dec(v_snd_2568_);
v___x_2646_ = lean_box(0);
v_isShared_2647_ = v_isSharedCheck_2653_;
goto v_resetjp_2645_;
}
v_resetjp_2645_:
{
lean_object* v_values_2648_; lean_object* v___x_2650_; 
v_values_2648_ = lean_array_push(v_fst_2569_, v_snd_2577_);
if (v_isShared_2647_ == 0)
{
lean_ctor_set(v___x_2646_, 1, v_snd_2567_);
lean_ctor_set(v___x_2646_, 0, v_values_2648_);
v___x_2650_ = v___x_2646_;
goto v_reusejp_2649_;
}
else
{
lean_object* v_reuseFailAlloc_2652_; 
v_reuseFailAlloc_2652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2652_, 0, v_values_2648_);
lean_ctor_set(v_reuseFailAlloc_2652_, 1, v_snd_2567_);
v___x_2650_ = v_reuseFailAlloc_2652_;
goto v_reusejp_2649_;
}
v_reusejp_2649_:
{
uint8_t v_tag_2651_; 
v_tag_2651_ = 0;
struct lean_results_1 _res = {v___x_2650_, v_tag_2651_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___boxed(lean_object* v_p_2658_, lean_object* v_entry_2659_, lean_object* v_a_2660_, lean_object* v_a_2661_, lean_object* v_a_2662_, lean_object* v_a_2663_, lean_object* v_a_2664_, lean_object* v_a_2665_){
_start:
{
lean_object* v_res_2666_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg(v_p_2658_, v_entry_2659_, v_a_2660_, v_a_2661_, v_a_2662_, v_a_2663_, v_a_2664_);
v_res_2666_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2666_, 0, _res.v0);
}
lean_dec(v_a_2664_);
lean_dec_ref(v_a_2663_);
lean_dec(v_a_2662_);
lean_dec_ref(v_a_2661_);
lean_dec(v_a_2660_);
return v_res_2666_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_evalLazyEntry(lean_object* v_00_u03b1_2667_, lean_object* v_p_2668_, lean_object* v_entry_2669_, lean_object* v_a_2670_, lean_object* v_a_2671_, lean_object* v_a_2672_, lean_object* v_a_2673_, lean_object* v_a_2674_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg(v_p_2668_, v_entry_2669_, v_a_2670_, v_a_2671_, v_a_2672_, v_a_2673_, v_a_2674_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___boxed(lean_object* v_00_u03b1_2678_, lean_object* v_p_2679_, lean_object* v_entry_2680_, lean_object* v_a_2681_, lean_object* v_a_2682_, lean_object* v_a_2683_, lean_object* v_a_2684_, lean_object* v_a_2685_, lean_object* v_a_2686_){
_start:
{
lean_object* v_res_2687_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_evalLazyEntry(v_00_u03b1_2678_, v_p_2679_, v_entry_2680_, v_a_2681_, v_a_2682_, v_a_2683_, v_a_2684_, v_a_2685_);
v_res_2687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2687_, 0, _res.v0);
}
lean_dec(v_a_2685_);
lean_dec_ref(v_a_2684_);
lean_dec(v_a_2683_);
lean_dec_ref(v_a_2682_);
lean_dec(v_a_2681_);
return v_res_2687_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1(lean_object* v_00_u03b2_2688_, lean_object* v_m_2689_, lean_object* v_a_2690_){
_start:
{
lean_object* v___x_2691_; 
v___x_2691_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_m_2689_, v_a_2690_);
return v___x_2691_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___boxed(lean_object* v_00_u03b2_2692_, lean_object* v_m_2693_, lean_object* v_a_2694_){
_start:
{
lean_object* v_res_2695_; 
v_res_2695_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1(v_00_u03b2_2692_, v_m_2693_, v_a_2694_);
lean_dec(v_a_2694_);
lean_dec_ref(v_m_2693_);
return v_res_2695_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3(lean_object* v_00_u03b2_2696_, lean_object* v_m_2697_, lean_object* v_a_2698_, lean_object* v_b_2699_){
_start:
{
lean_object* v___x_2700_; 
v___x_2700_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3___redArg(v_m_2697_, v_a_2698_, v_b_2699_);
return v___x_2700_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1(lean_object* v_00_u03b2_2701_, lean_object* v_a_2702_, lean_object* v_x_2703_){
_start:
{
lean_object* v___x_2704_; 
v___x_2704_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg(v_a_2702_, v_x_2703_);
return v___x_2704_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___boxed(lean_object* v_00_u03b2_2705_, lean_object* v_a_2706_, lean_object* v_x_2707_){
_start:
{
lean_object* v_res_2708_; 
v_res_2708_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1(v_00_u03b2_2705_, v_a_2706_, v_x_2707_);
lean_dec(v_x_2707_);
lean_dec(v_a_2706_);
return v_res_2708_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4(lean_object* v_00_u03b2_2709_, lean_object* v_a_2710_, lean_object* v_x_2711_){
_start:
{
uint8_t v___x_2712_; 
v___x_2712_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg(v_a_2710_, v_x_2711_);
return v___x_2712_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___boxed(lean_object* v_00_u03b2_2713_, lean_object* v_a_2714_, lean_object* v_x_2715_){
_start:
{
uint8_t v_res_2716_; lean_object* v_r_2717_; 
v_res_2716_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4(v_00_u03b2_2713_, v_a_2714_, v_x_2715_);
lean_dec(v_x_2715_);
lean_dec(v_a_2714_);
v_r_2717_ = lean_box(v_res_2716_);
return v_r_2717_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5(lean_object* v_00_u03b2_2718_, lean_object* v_data_2719_){
_start:
{
lean_object* v___x_2720_; 
v___x_2720_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5___redArg(v_data_2719_);
return v___x_2720_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6(lean_object* v_00_u03b2_2721_, lean_object* v_a_2722_, lean_object* v_b_2723_, lean_object* v_x_2724_){
_start:
{
lean_object* v___x_2725_; 
v___x_2725_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6___redArg(v_a_2722_, v_b_2723_, v_x_2724_);
return v___x_2725_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6(lean_object* v_00_u03b2_2726_, lean_object* v_i_2727_, lean_object* v_source_2728_, lean_object* v_target_2729_){
_start:
{
lean_object* v___x_2730_; 
v___x_2730_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6___redArg(v_i_2727_, v_source_2728_, v_target_2729_);
return v___x_2730_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6_spec__7(lean_object* v_00_u03b2_2731_, lean_object* v_x_2732_, lean_object* v_x_2733_){
_start:
{
lean_object* v___x_2734_; 
v___x_2734_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6_spec__7___redArg(v_x_2732_, v_x_2733_);
return v___x_2734_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg(lean_object* v_as_2735_, size_t v_i_2736_, size_t v_stop_2737_, lean_object* v_b_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_){
_start:
{
uint8_t v___x_2745_; 
v___x_2745_ = lean_usize_dec_eq(v_i_2736_, v_stop_2737_);
if (v___x_2745_ == 0)
{
lean_object* v___x_2746_; lean_object* v___y_2747_; uint8_t v___y_2748_; 
v___x_2746_ = lean_array_uget_borrowed(v_as_2735_, v_i_2736_);
lean_inc(v___x_2746_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg(v_b_2738_, v___x_2746_, v___y_2739_, v___y_2740_, v___y_2741_, v___y_2742_, v___y_2743_);
v___y_2747_ = _res.v0;
v___y_2748_ = _res.v1;
}
if (v___y_2748_ == 0)
{
size_t v___x_2749_; size_t v___x_2750_; 
v___x_2749_ = ((size_t)1ULL);
v___x_2750_ = lean_usize_add(v_i_2736_, v___x_2749_);
v_i_2736_ = v___x_2750_;
v_b_2738_ = v___y_2747_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2747_, v___y_2748_};
return _res;
}
}
else
{
uint8_t v_tag_2753_; 
v_tag_2753_ = 0;
struct lean_results_1 _res = {v_b_2738_, v_tag_2753_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg___boxed(lean_object* v_as_2754_, lean_object* v_i_2755_, lean_object* v_stop_2756_, lean_object* v_b_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_, lean_object* v___y_2762_, lean_object* v___y_2763_){
_start:
{
size_t v_i_boxed_2764_; size_t v_stop_boxed_2765_; lean_object* v_res_2766_; 
v_i_boxed_2764_ = lean_unbox_usize(v_i_2755_);
lean_dec(v_i_2755_);
v_stop_boxed_2765_ = lean_unbox_usize(v_stop_2756_);
lean_dec(v_stop_2756_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg(v_as_2754_, v_i_boxed_2764_, v_stop_boxed_2765_, v_b_2757_, v___y_2758_, v___y_2759_, v___y_2760_, v___y_2761_, v___y_2762_);
v_res_2766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2766_, 0, _res.v0);
}
lean_dec(v___y_2762_);
lean_dec_ref(v___y_2761_);
lean_dec(v___y_2760_);
lean_dec_ref(v___y_2759_);
lean_dec(v___y_2758_);
lean_dec_ref(v_as_2754_);
return v_res_2766_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg(lean_object* v_values_2767_, lean_object* v_starIdx_2768_, lean_object* v_children_2769_, lean_object* v_entries_2770_, lean_object* v_a_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_, lean_object* v_a_2774_, lean_object* v_a_2775_){
_start:
{
lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; uint8_t v___x_2781_; 
v___x_2777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2777_, 0, v_starIdx_2768_);
lean_ctor_set(v___x_2777_, 1, v_children_2769_);
v___x_2778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2778_, 0, v_values_2767_);
lean_ctor_set(v___x_2778_, 1, v___x_2777_);
v___x_2779_ = lean_unsigned_to_nat(0u);
v___x_2780_ = lean_array_get_size(v_entries_2770_);
v___x_2781_ = lean_nat_dec_lt(v___x_2779_, v___x_2780_);
if (v___x_2781_ == 0)
{
uint8_t v_tag_2782_; 
v_tag_2782_ = 0;
struct lean_results_1 _res = {v___x_2778_, v_tag_2782_};
return _res;
}
else
{
size_t v___x_2783_; size_t v___x_2784_; 
v___x_2783_ = ((size_t)0ULL);
v___x_2784_ = lean_usize_of_nat(v___x_2780_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg(v_entries_2770_, v___x_2783_, v___x_2784_, v___x_2778_, v_a_2771_, v_a_2772_, v_a_2773_, v_a_2774_, v_a_2775_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg___boxed(lean_object* v_values_2787_, lean_object* v_starIdx_2788_, lean_object* v_children_2789_, lean_object* v_entries_2790_, lean_object* v_a_2791_, lean_object* v_a_2792_, lean_object* v_a_2793_, lean_object* v_a_2794_, lean_object* v_a_2795_, lean_object* v_a_2796_){
_start:
{
lean_object* v_res_2797_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg(v_values_2787_, v_starIdx_2788_, v_children_2789_, v_entries_2790_, v_a_2791_, v_a_2792_, v_a_2793_, v_a_2794_, v_a_2795_);
v_res_2797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2797_, 0, _res.v0);
}
lean_dec(v_a_2795_);
lean_dec_ref(v_a_2794_);
lean_dec(v_a_2793_);
lean_dec_ref(v_a_2792_);
lean_dec(v_a_2791_);
lean_dec_ref(v_entries_2790_);
return v_res_2797_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_evalLazyEntries(lean_object* v_00_u03b1_2798_, lean_object* v_values_2799_, lean_object* v_starIdx_2800_, lean_object* v_children_2801_, lean_object* v_entries_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_, lean_object* v_a_2806_, lean_object* v_a_2807_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg(v_values_2799_, v_starIdx_2800_, v_children_2801_, v_entries_2802_, v_a_2803_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntries___boxed(lean_object* v_00_u03b1_2811_, lean_object* v_values_2812_, lean_object* v_starIdx_2813_, lean_object* v_children_2814_, lean_object* v_entries_2815_, lean_object* v_a_2816_, lean_object* v_a_2817_, lean_object* v_a_2818_, lean_object* v_a_2819_, lean_object* v_a_2820_, lean_object* v_a_2821_){
_start:
{
lean_object* v_res_2822_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_evalLazyEntries(v_00_u03b1_2811_, v_values_2812_, v_starIdx_2813_, v_children_2814_, v_entries_2815_, v_a_2816_, v_a_2817_, v_a_2818_, v_a_2819_, v_a_2820_);
v_res_2822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2822_, 0, _res.v0);
}
lean_dec(v_a_2820_);
lean_dec_ref(v_a_2819_);
lean_dec(v_a_2818_);
lean_dec_ref(v_a_2817_);
lean_dec(v_a_2816_);
lean_dec_ref(v_entries_2815_);
return v_res_2822_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0(lean_object* v_00_u03b1_2823_, lean_object* v_as_2824_, size_t v_i_2825_, size_t v_stop_2826_, lean_object* v_b_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg(v_as_2824_, v_i_2825_, v_stop_2826_, v_b_2827_, v___y_2828_, v___y_2829_, v___y_2830_, v___y_2831_, v___y_2832_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___boxed(lean_object* v_00_u03b1_2836_, lean_object* v_as_2837_, lean_object* v_i_2838_, lean_object* v_stop_2839_, lean_object* v_b_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_){
_start:
{
size_t v_i_boxed_2847_; size_t v_stop_boxed_2848_; lean_object* v_res_2849_; 
v_i_boxed_2847_ = lean_unbox_usize(v_i_2838_);
lean_dec(v_i_2838_);
v_stop_boxed_2848_ = lean_unbox_usize(v_stop_2839_);
lean_dec(v_stop_2839_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0(v_00_u03b1_2836_, v_as_2837_, v_i_boxed_2847_, v_stop_boxed_2848_, v_b_2840_, v___y_2841_, v___y_2842_, v___y_2843_, v___y_2844_, v___y_2845_);
v_res_2849_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2849_, 0, _res.v0);
}
lean_dec(v___y_2845_);
lean_dec_ref(v___y_2844_);
lean_dec(v___y_2843_);
lean_dec_ref(v___y_2842_);
lean_dec(v___y_2841_);
lean_dec_ref(v_as_2837_);
return v_res_2849_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_evalNode___redArg(lean_object* v_c_2850_, lean_object* v_a_2851_, lean_object* v_a_2852_, lean_object* v_a_2853_, lean_object* v_a_2854_, lean_object* v_a_2855_){
_start:
{
lean_object* v___x_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v_values_2860_; lean_object* v_star_2861_; lean_object* v_children_2862_; lean_object* v_pending_2863_; lean_object* v___x_2865_; uint8_t v_isShared_2866_; uint8_t v_isSharedCheck_2888_; 
v___x_2857_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0);
v___x_2858_ = lean_st_ref_get(v_a_2851_);
v___x_2859_ = lean_array_get(v___x_2857_, v___x_2858_, v_c_2850_);
lean_dec(v___x_2858_);
v_values_2860_ = lean_ctor_get(v___x_2859_, 0);
v_star_2861_ = lean_ctor_get(v___x_2859_, 1);
v_children_2862_ = lean_ctor_get(v___x_2859_, 2);
v_pending_2863_ = lean_ctor_get(v___x_2859_, 3);
v_isSharedCheck_2888_ = !lean_is_exclusive(v___x_2859_);
if (v_isSharedCheck_2888_ == 0)
{
v___x_2865_ = v___x_2859_;
v_isShared_2866_ = v_isSharedCheck_2888_;
goto v_resetjp_2864_;
}
else
{
lean_inc(v_pending_2863_);
lean_inc(v_children_2862_);
lean_inc(v_star_2861_);
lean_inc(v_values_2860_);
lean_dec(v___x_2859_);
v___x_2865_ = lean_box(0);
v_isShared_2866_ = v_isSharedCheck_2888_;
goto v_resetjp_2864_;
}
v_resetjp_2864_:
{
lean_object* v___x_2867_; lean_object* v___x_2868_; uint8_t v___x_2869_; 
v___x_2867_ = lean_array_get_size(v_pending_2863_);
v___x_2868_ = lean_unsigned_to_nat(0u);
v___x_2869_ = lean_nat_dec_eq(v___x_2867_, v___x_2868_);
if (v___x_2869_ == 0)
{
lean_object* v___y_2870_; uint8_t v___y_2871_; lean_object* v___y_2872_; uint8_t v___y_2873_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_setTrie___redArg(v_c_2850_, v___x_2857_, v_a_2851_);
v___y_2870_ = _res.v0;
v___y_2871_ = _res.v1;
}
lean_dec(v___y_2870_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg(v_values_2860_, v_star_2861_, v_children_2862_, v_pending_2863_, v_a_2851_, v_a_2852_, v_a_2853_, v_a_2854_, v_a_2855_);
v___y_2872_ = _res.v0;
v___y_2873_ = _res.v1;
}
lean_dec_ref(v_pending_2863_);
if (v___y_2873_ == 0)
{
lean_object* v_snd_2874_; lean_object* v_fst_2875_; lean_object* v_fst_2876_; lean_object* v_snd_2877_; lean_object* v___x_2878_; lean_object* v___x_2880_; 
v_snd_2874_ = lean_ctor_get(v___y_2872_, 1);
v_fst_2875_ = lean_ctor_get(v___y_2872_, 0);
v_fst_2876_ = lean_ctor_get(v_snd_2874_, 0);
v_snd_2877_ = lean_ctor_get(v_snd_2874_, 1);
v___x_2878_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__3));
lean_inc(v_snd_2877_);
lean_inc(v_fst_2876_);
lean_inc(v_fst_2875_);
if (v_isShared_2866_ == 0)
{
lean_ctor_set(v___x_2865_, 3, v___x_2878_);
lean_ctor_set(v___x_2865_, 2, v_snd_2877_);
lean_ctor_set(v___x_2865_, 1, v_fst_2876_);
lean_ctor_set(v___x_2865_, 0, v_fst_2875_);
v___x_2880_ = v___x_2865_;
goto v_reusejp_2879_;
}
else
{
lean_object* v_reuseFailAlloc_2884_; 
v_reuseFailAlloc_2884_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2884_, 0, v_fst_2875_);
lean_ctor_set(v_reuseFailAlloc_2884_, 1, v_fst_2876_);
lean_ctor_set(v_reuseFailAlloc_2884_, 2, v_snd_2877_);
lean_ctor_set(v_reuseFailAlloc_2884_, 3, v___x_2878_);
v___x_2880_ = v_reuseFailAlloc_2884_;
goto v_reusejp_2879_;
}
v_reusejp_2879_:
{
lean_object* v___y_2881_; uint8_t v___y_2882_; uint8_t v_tag_2883_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_setTrie___redArg(v_c_2850_, v___x_2880_, v_a_2851_);
v___y_2881_ = _res.v0;
v___y_2882_ = _res.v1;
}
lean_dec(v___y_2881_);
v_tag_2883_ = 0;
struct lean_results_1 _res = {v___y_2872_, v_tag_2883_};
return _res;
}
}
else
{
lean_del_object(v___x_2865_);
struct lean_results_1 _res = {v___y_2872_, v___y_2873_};
return _res;
}
}
else
{
lean_object* v___x_2885_; lean_object* v___x_2886_; uint8_t v_tag_2887_; 
lean_del_object(v___x_2865_);
lean_dec_ref(v_pending_2863_);
v___x_2885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2885_, 0, v_star_2861_);
lean_ctor_set(v___x_2885_, 1, v_children_2862_);
v___x_2886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2886_, 0, v_values_2860_);
lean_ctor_set(v___x_2886_, 1, v___x_2885_);
v_tag_2887_ = 0;
struct lean_results_1 _res = {v___x_2886_, v_tag_2887_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalNode___redArg___boxed(lean_object* v_c_2889_, lean_object* v_a_2890_, lean_object* v_a_2891_, lean_object* v_a_2892_, lean_object* v_a_2893_, lean_object* v_a_2894_, lean_object* v_a_2895_){
_start:
{
lean_object* v_res_2896_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_c_2889_, v_a_2890_, v_a_2891_, v_a_2892_, v_a_2893_, v_a_2894_);
v_res_2896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2896_, 0, _res.v0);
}
lean_dec(v_a_2894_);
lean_dec_ref(v_a_2893_);
lean_dec(v_a_2892_);
lean_dec_ref(v_a_2891_);
lean_dec(v_a_2890_);
lean_dec(v_c_2889_);
return v_res_2896_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_evalNode(lean_object* v_00_u03b1_2897_, lean_object* v_c_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_, lean_object* v_a_2901_, lean_object* v_a_2902_, lean_object* v_a_2903_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_c_2898_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_, v_a_2903_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalNode___boxed(lean_object* v_00_u03b1_2907_, lean_object* v_c_2908_, lean_object* v_a_2909_, lean_object* v_a_2910_, lean_object* v_a_2911_, lean_object* v_a_2912_, lean_object* v_a_2913_, lean_object* v_a_2914_){
_start:
{
lean_object* v_res_2915_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_evalNode(v_00_u03b1_2907_, v_c_2908_, v_a_2909_, v_a_2910_, v_a_2911_, v_a_2912_, v_a_2913_);
v_res_2915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2915_, 0, _res.v0);
}
lean_dec(v_a_2913_);
lean_dec_ref(v_a_2912_);
lean_dec(v_a_2911_);
lean_dec_ref(v_a_2910_);
lean_dec(v_a_2909_);
lean_dec(v_c_2908_);
return v_res_2915_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg(lean_object* v_a_2916_, lean_object* v_fallback_2917_, lean_object* v_x_2918_){
_start:
{
if (!lean_is_scalar(v_x_2918_))
{
lean_object* v_key_2919_; lean_object* v_value_2920_; lean_object* v_tail_2921_; uint8_t v___x_2922_; 
v_key_2919_ = lean_ctor_get(v_x_2918_, 0);
v_value_2920_ = lean_ctor_get(v_x_2918_, 1);
v_tail_2921_ = lean_ctor_get(v_x_2918_, 2);
v___x_2922_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_key_2919_, v_a_2916_);
if (v___x_2922_ == 0)
{
v_x_2918_ = v_tail_2921_;
goto _start;
}
else
{
lean_inc(v_value_2920_);
return v_value_2920_;
}
}
else
{
lean_inc(v_fallback_2917_);
return v_fallback_2917_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg___boxed(lean_object* v_a_2924_, lean_object* v_fallback_2925_, lean_object* v_x_2926_){
_start:
{
lean_object* v_res_2927_; 
v_res_2927_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg(v_a_2924_, v_fallback_2925_, v_x_2926_);
lean_dec(v_x_2926_);
lean_dec(v_fallback_2925_);
lean_dec(v_a_2924_);
return v_res_2927_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(lean_object* v_m_2928_, lean_object* v_a_2929_, lean_object* v_fallback_2930_){
_start:
{
lean_object* v_buckets_2931_; lean_object* v___x_2932_; uint64_t v___x_2933_; uint64_t v___x_2934_; uint64_t v___x_2935_; uint64_t v_fold_2936_; uint64_t v___x_2937_; uint64_t v___x_2938_; uint64_t v___x_2939_; size_t v___x_2940_; size_t v___x_2941_; size_t v___x_2942_; size_t v___x_2943_; size_t v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; 
v_buckets_2931_ = lean_ctor_get(v_m_2928_, 1);
v___x_2932_ = lean_array_get_size(v_buckets_2931_);
v___x_2933_ = l_Lean_Meta_LazyDiscrTree_Key_hash(v_a_2929_);
v___x_2934_ = 32ULL;
v___x_2935_ = lean_uint64_shift_right(v___x_2933_, v___x_2934_);
v_fold_2936_ = lean_uint64_xor(v___x_2933_, v___x_2935_);
v___x_2937_ = 16ULL;
v___x_2938_ = lean_uint64_shift_right(v_fold_2936_, v___x_2937_);
v___x_2939_ = lean_uint64_xor(v_fold_2936_, v___x_2938_);
v___x_2940_ = lean_uint64_to_usize(v___x_2939_);
v___x_2941_ = lean_usize_of_nat(v___x_2932_);
v___x_2942_ = ((size_t)1ULL);
v___x_2943_ = lean_usize_sub(v___x_2941_, v___x_2942_);
v___x_2944_ = lean_usize_land(v___x_2940_, v___x_2943_);
v___x_2945_ = lean_array_uget_borrowed(v_buckets_2931_, v___x_2944_);
v___x_2946_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg(v_a_2929_, v_fallback_2930_, v___x_2945_);
return v___x_2946_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg___boxed(lean_object* v_m_2947_, lean_object* v_a_2948_, lean_object* v_fallback_2949_){
_start:
{
lean_object* v_res_2950_; 
v_res_2950_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_m_2947_, v_a_2948_, v_fallback_2949_);
lean_dec(v_fallback_2949_);
lean_dec(v_a_2948_);
lean_dec_ref(v_m_2947_);
return v_res_2950_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_dropKeyAux___redArg(lean_object* v_next_2951_, lean_object* v_rest_2952_, lean_object* v_a_2953_, lean_object* v_a_2954_, lean_object* v_a_2955_, lean_object* v_a_2956_, lean_object* v_a_2957_){
_start:
{
lean_object* v___x_2959_; uint8_t v___x_2960_; 
v___x_2959_ = lean_unsigned_to_nat(0u);
v___x_2960_ = lean_nat_dec_eq(v_next_2951_, v___x_2959_);
if (v___x_2960_ == 0)
{
lean_object* v___y_2961_; uint8_t v___y_2962_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_next_2951_, v_a_2953_, v_a_2954_, v_a_2955_, v_a_2956_, v_a_2957_);
v___y_2961_ = _res.v0;
v___y_2962_ = _res.v1;
}
if (v___y_2962_ == 0)
{
lean_object* v_snd_2963_; 
v_snd_2963_ = lean_ctor_get(v___y_2961_, 1);
lean_inc(v_snd_2963_);
lean_dec(v___y_2961_);
if (!lean_is_scalar(v_rest_2952_))
{
lean_object* v_fst_2973_; lean_object* v_snd_2974_; lean_object* v_head_2975_; lean_object* v_tail_2976_; lean_object* v___x_2977_; uint8_t v___x_2978_; 
lean_dec(v_next_2951_);
v_fst_2973_ = lean_ctor_get(v_snd_2963_, 0);
lean_inc(v_fst_2973_);
v_snd_2974_ = lean_ctor_get(v_snd_2963_, 1);
lean_inc(v_snd_2974_);
lean_dec(v_snd_2963_);
v_head_2975_ = lean_ctor_get(v_rest_2952_, 0);
v_tail_2976_ = lean_ctor_get(v_rest_2952_, 1);
v___x_2977_ = lean_box(3);
v___x_2978_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_head_2975_, v___x_2977_);
if (v___x_2978_ == 0)
{
lean_object* v___x_2979_; 
lean_dec(v_fst_2973_);
v___x_2979_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_snd_2974_, v_head_2975_, v___x_2959_);
lean_dec(v_snd_2974_);
v_next_2951_ = v___x_2979_;
v_rest_2952_ = v_tail_2976_;
goto _start;
}
else
{
lean_dec(v_snd_2974_);
v_next_2951_ = v_fst_2973_;
v_rest_2952_ = v_tail_2976_;
goto _start;
}
}
else
{
lean_object* v_fst_2964_; lean_object* v_snd_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; uint8_t v_tag_2972_; 
v_fst_2964_ = lean_ctor_get(v_snd_2963_, 0);
lean_inc(v_fst_2964_);
v_snd_2965_ = lean_ctor_get(v_snd_2963_, 1);
lean_inc(v_snd_2965_);
lean_dec(v_snd_2963_);
v___x_2966_ = lean_st_ref_take(v_a_2953_);
v___x_2967_ = lean_box(0);
v___x_2968_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_2969_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2969_, 0, v___x_2968_);
lean_ctor_set(v___x_2969_, 1, v_fst_2964_);
lean_ctor_set(v___x_2969_, 2, v_snd_2965_);
lean_ctor_set(v___x_2969_, 3, v___x_2968_);
v___x_2970_ = lean_array_set(v___x_2966_, v_next_2951_, v___x_2969_);
lean_dec(v_next_2951_);
v___x_2971_ = lean_st_ref_put(v_a_2953_, v___x_2970_);
v_tag_2972_ = 0;
struct lean_results_1 _res = {v___x_2967_, v_tag_2972_};
return _res;
}
}
else
{
uint8_t v_tag_2984_; 
lean_dec(v_next_2951_);
v_tag_2984_ = 1;
struct lean_results_1 _res = {v___y_2961_, v_tag_2984_};
return _res;
}
}
else
{
lean_object* v___x_2985_; uint8_t v_tag_2986_; 
lean_dec(v_next_2951_);
v___x_2985_ = lean_box(0);
v_tag_2986_ = 0;
struct lean_results_1 _res = {v___x_2985_, v_tag_2986_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeyAux___redArg___boxed(lean_object* v_next_2987_, lean_object* v_rest_2988_, lean_object* v_a_2989_, lean_object* v_a_2990_, lean_object* v_a_2991_, lean_object* v_a_2992_, lean_object* v_a_2993_, lean_object* v_a_2994_){
_start:
{
lean_object* v_res_2995_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_dropKeyAux___redArg(v_next_2987_, v_rest_2988_, v_a_2989_, v_a_2990_, v_a_2991_, v_a_2992_, v_a_2993_);
v_res_2995_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2995_, 0, _res.v0);
}
lean_dec(v_a_2993_);
lean_dec_ref(v_a_2992_);
lean_dec(v_a_2991_);
lean_dec_ref(v_a_2990_);
lean_dec(v_a_2989_);
lean_dec(v_rest_2988_);
return v_res_2995_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_dropKeyAux(lean_object* v_00_u03b1_2996_, lean_object* v_next_2997_, lean_object* v_rest_2998_, lean_object* v_a_2999_, lean_object* v_a_3000_, lean_object* v_a_3001_, lean_object* v_a_3002_, lean_object* v_a_3003_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_dropKeyAux___redArg(v_next_2997_, v_rest_2998_, v_a_2999_, v_a_3000_, v_a_3001_, v_a_3002_, v_a_3003_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeyAux___boxed(lean_object* v_00_u03b1_3007_, lean_object* v_next_3008_, lean_object* v_rest_3009_, lean_object* v_a_3010_, lean_object* v_a_3011_, lean_object* v_a_3012_, lean_object* v_a_3013_, lean_object* v_a_3014_, lean_object* v_a_3015_){
_start:
{
lean_object* v_res_3016_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_dropKeyAux(v_00_u03b1_3007_, v_next_3008_, v_rest_3009_, v_a_3010_, v_a_3011_, v_a_3012_, v_a_3013_, v_a_3014_);
v_res_3016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3016_, 0, _res.v0);
}
lean_dec(v_a_3014_);
lean_dec_ref(v_a_3013_);
lean_dec(v_a_3012_);
lean_dec_ref(v_a_3011_);
lean_dec(v_a_3010_);
lean_dec(v_rest_3009_);
return v_res_3016_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0(lean_object* v_00_u03b2_3017_, lean_object* v_m_3018_, lean_object* v_a_3019_, lean_object* v_fallback_3020_){
_start:
{
lean_object* v___x_3021_; 
v___x_3021_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_m_3018_, v_a_3019_, v_fallback_3020_);
return v___x_3021_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___boxed(lean_object* v_00_u03b2_3022_, lean_object* v_m_3023_, lean_object* v_a_3024_, lean_object* v_fallback_3025_){
_start:
{
lean_object* v_res_3026_; 
v_res_3026_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0(v_00_u03b2_3022_, v_m_3023_, v_a_3024_, v_fallback_3025_);
lean_dec(v_fallback_3025_);
lean_dec(v_a_3024_);
lean_dec_ref(v_m_3023_);
return v_res_3026_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0(lean_object* v_00_u03b2_3027_, lean_object* v_a_3028_, lean_object* v_fallback_3029_, lean_object* v_x_3030_){
_start:
{
lean_object* v___x_3031_; 
v___x_3031_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg(v_a_3028_, v_fallback_3029_, v_x_3030_);
return v___x_3031_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3032_, lean_object* v_a_3033_, lean_object* v_fallback_3034_, lean_object* v_x_3035_){
_start:
{
lean_object* v_res_3036_; 
v_res_3036_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0(v_00_u03b2_3032_, v_a_3033_, v_fallback_3034_, v_x_3035_);
lean_dec(v_x_3035_);
lean_dec(v_fallback_3034_);
lean_dec(v_a_3033_);
return v_res_3036_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_dropKey___redArg(lean_object* v_t_3037_, lean_object* v_path_3038_, lean_object* v_a_3039_, lean_object* v_a_3040_, lean_object* v_a_3041_, lean_object* v_a_3042_){
_start:
{
if (!lean_is_scalar(v_path_3038_))
{
lean_object* v_head_3045_; lean_object* v_tail_3046_; lean_object* v_roots_3047_; lean_object* v___x_3048_; lean_object* v_idx_3049_; lean_object* v___x_3050_; lean_object* v___y_3051_; uint8_t v___y_3052_; 
v_head_3045_ = lean_ctor_get(v_path_3038_, 0);
lean_inc(v_head_3045_);
v_tail_3046_ = lean_ctor_get(v_path_3038_, 1);
lean_inc(v_tail_3046_);
lean_dec_ref_known(v_path_3038_, 2);
v_roots_3047_ = lean_ctor_get(v_t_3037_, 1);
v___x_3048_ = lean_unsigned_to_nat(0u);
v_idx_3049_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_roots_3047_, v_head_3045_, v___x_3048_);
lean_dec(v_head_3045_);
v___x_3050_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_dropKeyAux___boxed), 9, 3);
lean_closure_set(v___x_3050_, 0, lean_box(0));
lean_closure_set(v___x_3050_, 1, v_idx_3049_);
lean_closure_set(v___x_3050_, 2, v_tail_3046_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_t_3037_, v___x_3050_, v_a_3039_, v_a_3040_, v_a_3041_, v_a_3042_);
v___y_3051_ = _res.v0;
v___y_3052_ = _res.v1;
}
if (v___y_3052_ == 0)
{
lean_object* v_snd_3053_; uint8_t v_tag_3054_; 
v_snd_3053_ = lean_ctor_get(v___y_3051_, 1);
lean_inc(v_snd_3053_);
lean_dec(v___y_3051_);
v_tag_3054_ = 0;
struct lean_results_1 _res = {v_snd_3053_, v_tag_3054_};
return _res;
}
else
{
uint8_t v_tag_3055_; 
v_tag_3055_ = 1;
struct lean_results_1 _res = {v___y_3051_, v_tag_3055_};
return _res;
}
}
else
{
uint8_t v_tag_3044_; 
v_tag_3044_ = 0;
struct lean_results_1 _res = {v_t_3037_, v_tag_3044_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKey___redArg___boxed(lean_object* v_t_3056_, lean_object* v_path_3057_, lean_object* v_a_3058_, lean_object* v_a_3059_, lean_object* v_a_3060_, lean_object* v_a_3061_, lean_object* v_a_3062_){
_start:
{
lean_object* v_res_3063_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_dropKey___redArg(v_t_3056_, v_path_3057_, v_a_3058_, v_a_3059_, v_a_3060_, v_a_3061_);
v_res_3063_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3063_, 0, _res.v0);
}
lean_dec(v_a_3061_);
lean_dec_ref(v_a_3060_);
lean_dec(v_a_3059_);
lean_dec_ref(v_a_3058_);
return v_res_3063_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_dropKey(lean_object* v_00_u03b1_3064_, lean_object* v_t_3065_, lean_object* v_path_3066_, lean_object* v_a_3067_, lean_object* v_a_3068_, lean_object* v_a_3069_, lean_object* v_a_3070_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_dropKey___redArg(v_t_3065_, v_path_3066_, v_a_3067_, v_a_3068_, v_a_3069_, v_a_3070_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKey___boxed(lean_object* v_00_u03b1_3074_, lean_object* v_t_3075_, lean_object* v_path_3076_, lean_object* v_a_3077_, lean_object* v_a_3078_, lean_object* v_a_3079_, lean_object* v_a_3080_, lean_object* v_a_3081_){
_start:
{
lean_object* v_res_3082_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_dropKey(v_00_u03b1_3074_, v_t_3075_, v_path_3076_, v_a_3077_, v_a_3078_, v_a_3079_, v_a_3080_);
v_res_3082_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3082_, 0, _res.v0);
}
lean_dec(v_a_3080_);
lean_dec_ref(v_a_3079_);
lean_dec(v_a_3078_);
lean_dec_ref(v_a_3077_);
return v_res_3082_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg(lean_object* v_score_3085_, lean_object* v_e_3086_, lean_object* v_a_3087_){
_start:
{
lean_object* v___x_3088_; uint8_t v___x_3089_; 
v___x_3088_ = lean_array_get_size(v_a_3087_);
v___x_3089_ = lean_nat_dec_lt(v___x_3088_, v_score_3085_);
if (v___x_3089_ == 0)
{
lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; 
v___x_3090_ = lean_unsigned_to_nat(1u);
v___x_3091_ = lean_mk_empty_array_with_capacity(v___x_3090_);
v___x_3092_ = lean_array_push(v___x_3091_, v_e_3086_);
v___x_3093_ = lean_array_push(v_a_3087_, v___x_3092_);
return v___x_3093_;
}
else
{
lean_object* v___x_3094_; lean_object* v___x_3095_; 
v___x_3094_ = ((lean_object*)(l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg___closed__0));
v___x_3095_ = lean_array_push(v_a_3087_, v___x_3094_);
v_a_3087_ = v___x_3095_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg___boxed(lean_object* v_score_3097_, lean_object* v_e_3098_, lean_object* v_a_3099_){
_start:
{
lean_object* v_res_3100_; 
v_res_3100_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg(v_score_3097_, v_e_3098_, v_a_3099_);
lean_dec(v_score_3097_);
return v_res_3100_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop(lean_object* v_00_u03b1_3101_, lean_object* v_score_3102_, lean_object* v_e_3103_, lean_object* v_a_3104_){
_start:
{
lean_object* v___x_3105_; 
v___x_3105_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg(v_score_3102_, v_e_3103_, v_a_3104_);
return v___x_3105_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___boxed(lean_object* v_00_u03b1_3106_, lean_object* v_score_3107_, lean_object* v_e_3108_, lean_object* v_a_3109_){
_start:
{
lean_object* v_res_3110_; 
v_res_3110_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop(v_00_u03b1_3106_, v_score_3107_, v_e_3108_, v_a_3109_);
lean_dec(v_score_3107_);
return v_res_3110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg(lean_object* v_r_3111_, lean_object* v_score_3112_, lean_object* v_e_3113_){
_start:
{
lean_object* v___x_3114_; lean_object* v___x_3115_; uint8_t v___x_3116_; 
v___x_3114_ = lean_array_get_size(v_e_3113_);
v___x_3115_ = lean_unsigned_to_nat(0u);
v___x_3116_ = lean_nat_dec_eq(v___x_3114_, v___x_3115_);
if (v___x_3116_ == 0)
{
lean_object* v___x_3117_; uint8_t v___x_3118_; 
v___x_3117_ = lean_array_get_size(v_r_3111_);
v___x_3118_ = lean_nat_dec_lt(v_score_3112_, v___x_3117_);
if (v___x_3118_ == 0)
{
lean_object* v___x_3119_; 
v___x_3119_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg(v_score_3112_, v_e_3113_, v_r_3111_);
return v___x_3119_;
}
else
{
lean_object* v_xs_3120_; lean_object* v_v_3121_; lean_object* v___x_3122_; lean_object* v_xs_x27_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; 
v_xs_3120_ = lean_ensure_exclusive_array(v_r_3111_);
v_v_3121_ = lean_array_fget_borrowed(v_xs_3120_, v_score_3112_);
v___x_3122_ = lean_box(0);
v_xs_x27_3123_ = lean_array_fset_exclusive_no_dec(v_xs_3120_, v_score_3112_, v___x_3122_);
v___x_3124_ = lean_array_push(v_v_3121_, v_e_3113_);
v___x_3125_ = lean_array_fset(v_xs_x27_3123_, v_score_3112_, v___x_3124_);
return v___x_3125_;
}
}
else
{
lean_dec_ref(v_e_3113_);
return v_r_3111_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg___boxed(lean_object* v_r_3126_, lean_object* v_score_3127_, lean_object* v_e_3128_){
_start:
{
lean_object* v_res_3129_; 
v_res_3129_ = l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg(v_r_3126_, v_score_3127_, v_e_3128_);
lean_dec(v_score_3127_);
return v_res_3129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_push(lean_object* v_00_u03b1_3130_, lean_object* v_r_3131_, lean_object* v_score_3132_, lean_object* v_e_3133_){
_start:
{
lean_object* v___x_3134_; 
v___x_3134_ = l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg(v_r_3131_, v_score_3132_, v_e_3133_);
return v___x_3134_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_push___boxed(lean_object* v_00_u03b1_3135_, lean_object* v_r_3136_, lean_object* v_score_3137_, lean_object* v_e_3138_){
_start:
{
lean_object* v_res_3139_; 
v_res_3139_ = l_Lean_Meta_LazyDiscrTree_MatchResult_push(v_00_u03b1_3135_, v_r_3136_, v_score_3137_, v_e_3138_);
lean_dec(v_score_3137_);
return v_res_3139_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg(lean_object* v_as_3140_, size_t v_i_3141_, size_t v_stop_3142_, lean_object* v_b_3143_){
_start:
{
uint8_t v___x_3144_; 
v___x_3144_ = lean_usize_dec_eq(v_i_3141_, v_stop_3142_);
if (v___x_3144_ == 0)
{
lean_object* v___x_3145_; lean_object* v___x_3146_; lean_object* v___x_3147_; size_t v___x_3148_; size_t v___x_3149_; 
v___x_3145_ = lean_array_uget_borrowed(v_as_3140_, v_i_3141_);
v___x_3146_ = lean_array_get_size(v___x_3145_);
v___x_3147_ = lean_nat_add(v_b_3143_, v___x_3146_);
lean_dec(v_b_3143_);
v___x_3148_ = ((size_t)1ULL);
v___x_3149_ = lean_usize_add(v_i_3141_, v___x_3148_);
v_i_3141_ = v___x_3149_;
v_b_3143_ = v___x_3147_;
goto _start;
}
else
{
return v_b_3143_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg___boxed(lean_object* v_as_3151_, lean_object* v_i_3152_, lean_object* v_stop_3153_, lean_object* v_b_3154_){
_start:
{
size_t v_i_boxed_3155_; size_t v_stop_boxed_3156_; lean_object* v_res_3157_; 
v_i_boxed_3155_ = lean_unbox_usize(v_i_3152_);
lean_dec(v_i_3152_);
v_stop_boxed_3156_ = lean_unbox_usize(v_stop_3153_);
lean_dec(v_stop_3153_);
v_res_3157_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg(v_as_3151_, v_i_boxed_3155_, v_stop_boxed_3156_, v_b_3154_);
lean_dec_ref(v_as_3151_);
return v_res_3157_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg(lean_object* v_as_3158_, size_t v_i_3159_, size_t v_stop_3160_, lean_object* v_b_3161_){
_start:
{
lean_object* v___y_3163_; uint8_t v___x_3167_; 
v___x_3167_ = lean_usize_dec_eq(v_i_3159_, v_stop_3160_);
if (v___x_3167_ == 0)
{
lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; uint8_t v___x_3171_; 
v___x_3168_ = lean_array_uget_borrowed(v_as_3158_, v_i_3159_);
v___x_3169_ = lean_unsigned_to_nat(0u);
v___x_3170_ = lean_array_get_size(v___x_3168_);
v___x_3171_ = lean_nat_dec_lt(v___x_3169_, v___x_3170_);
if (v___x_3171_ == 0)
{
v___y_3163_ = v_b_3161_;
goto v___jp_3162_;
}
else
{
size_t v___x_3172_; size_t v___x_3173_; lean_object* v___x_3174_; 
v___x_3172_ = ((size_t)0ULL);
v___x_3173_ = lean_usize_of_nat(v___x_3170_);
v___x_3174_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg(v___x_3168_, v___x_3172_, v___x_3173_, v_b_3161_);
v___y_3163_ = v___x_3174_;
goto v___jp_3162_;
}
}
else
{
return v_b_3161_;
}
v___jp_3162_:
{
size_t v___x_3164_; size_t v___x_3165_; 
v___x_3164_ = ((size_t)1ULL);
v___x_3165_ = lean_usize_add(v_i_3159_, v___x_3164_);
v_i_3159_ = v___x_3165_;
v_b_3161_ = v___y_3163_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg___boxed(lean_object* v_as_3175_, lean_object* v_i_3176_, lean_object* v_stop_3177_, lean_object* v_b_3178_){
_start:
{
size_t v_i_boxed_3179_; size_t v_stop_boxed_3180_; lean_object* v_res_3181_; 
v_i_boxed_3179_ = lean_unbox_usize(v_i_3176_);
lean_dec(v_i_3176_);
v_stop_boxed_3180_ = lean_unbox_usize(v_stop_3177_);
lean_dec(v_stop_3177_);
v_res_3181_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg(v_as_3175_, v_i_boxed_3179_, v_stop_boxed_3180_, v_b_3178_);
lean_dec_ref(v_as_3175_);
return v_res_3181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg(lean_object* v_mr_3182_){
_start:
{
lean_object* v___x_3183_; lean_object* v___x_3184_; uint8_t v___x_3185_; 
v___x_3183_ = lean_unsigned_to_nat(0u);
v___x_3184_ = lean_array_get_size(v_mr_3182_);
v___x_3185_ = lean_nat_dec_lt(v___x_3183_, v___x_3184_);
if (v___x_3185_ == 0)
{
return v___x_3183_;
}
else
{
size_t v___x_3186_; size_t v___x_3187_; lean_object* v___x_3188_; 
v___x_3186_ = ((size_t)0ULL);
v___x_3187_ = lean_usize_of_nat(v___x_3184_);
v___x_3188_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg(v_mr_3182_, v___x_3186_, v___x_3187_, v___x_3183_);
return v___x_3188_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg___boxed(lean_object* v_mr_3189_){
_start:
{
lean_object* v_res_3190_; 
v_res_3190_ = l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg(v_mr_3189_);
lean_dec_ref(v_mr_3189_);
return v_res_3190_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_size(lean_object* v_00_u03b1_3191_, lean_object* v_mr_3192_){
_start:
{
lean_object* v___x_3193_; 
v___x_3193_ = l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg(v_mr_3192_);
return v___x_3193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_size___boxed(lean_object* v_00_u03b1_3194_, lean_object* v_mr_3195_){
_start:
{
lean_object* v_res_3196_; 
v_res_3196_ = l_Lean_Meta_LazyDiscrTree_MatchResult_size(v_00_u03b1_3194_, v_mr_3195_);
lean_dec_ref(v_mr_3195_);
return v_res_3196_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0(lean_object* v_00_u03b1_3197_, lean_object* v_as_3198_, size_t v_i_3199_, size_t v_stop_3200_, lean_object* v_b_3201_){
_start:
{
lean_object* v___x_3202_; 
v___x_3202_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg(v_as_3198_, v_i_3199_, v_stop_3200_, v_b_3201_);
return v___x_3202_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___boxed(lean_object* v_00_u03b1_3203_, lean_object* v_as_3204_, lean_object* v_i_3205_, lean_object* v_stop_3206_, lean_object* v_b_3207_){
_start:
{
size_t v_i_boxed_3208_; size_t v_stop_boxed_3209_; lean_object* v_res_3210_; 
v_i_boxed_3208_ = lean_unbox_usize(v_i_3205_);
lean_dec(v_i_3205_);
v_stop_boxed_3209_ = lean_unbox_usize(v_stop_3206_);
lean_dec(v_stop_3206_);
v_res_3210_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0(v_00_u03b1_3203_, v_as_3204_, v_i_boxed_3208_, v_stop_boxed_3209_, v_b_3207_);
lean_dec_ref(v_as_3204_);
return v_res_3210_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1(lean_object* v_00_u03b1_3211_, lean_object* v_as_3212_, size_t v_i_3213_, size_t v_stop_3214_, lean_object* v_b_3215_){
_start:
{
lean_object* v___x_3216_; 
v___x_3216_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg(v_as_3212_, v_i_3213_, v_stop_3214_, v_b_3215_);
return v___x_3216_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___boxed(lean_object* v_00_u03b1_3217_, lean_object* v_as_3218_, lean_object* v_i_3219_, lean_object* v_stop_3220_, lean_object* v_b_3221_){
_start:
{
size_t v_i_boxed_3222_; size_t v_stop_boxed_3223_; lean_object* v_res_3224_; 
v_i_boxed_3222_ = lean_unbox_usize(v_i_3219_);
lean_dec(v_i_3219_);
v_stop_boxed_3223_ = lean_unbox_usize(v_stop_3220_);
lean_dec(v_stop_3220_);
v_res_3224_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1(v_00_u03b1_3217_, v_as_3218_, v_i_boxed_3222_, v_stop_boxed_3223_, v_b_3221_);
lean_dec_ref(v_as_3218_);
return v_res_3224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__0(lean_object* v_f_3225_, lean_object* v_j_3226_, lean_object* v_x_3227_){
_start:
{
lean_object* v___x_3228_; 
v___x_3228_ = lean_apply_2(v_f_3225_, v_j_3226_, v_x_3227_);
return v___x_3228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1(lean_object* v___f_3248_, lean_object* v_x1_3249_, lean_object* v_x2_3250_){
_start:
{
lean_object* v___x_3251_; size_t v_sz_3252_; size_t v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; 
v___x_3251_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__9));
v_sz_3252_ = lean_array_size(v_x2_3250_);
v___x_3253_ = ((size_t)0ULL);
v___x_3254_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3251_, v___f_3248_, v_sz_3252_, v___x_3253_, v_x2_3250_);
v___x_3255_ = l_Array_append___redArg(v_x1_3249_, v___x_3254_);
lean_dec(v___x_3254_);
return v___x_3255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__2(lean_object* v_n_3256_, lean_object* v_mr_3257_, lean_object* v_f_3258_, lean_object* v_i_3259_, lean_object* v_x_3260_, lean_object* v_r_3261_){
_start:
{
lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v_j_3264_; lean_object* v_b_3265_; lean_object* v___x_3266_; lean_object* v___x_3267_; lean_object* v___x_3268_; uint8_t v___x_3269_; 
v___x_3262_ = lean_unsigned_to_nat(1u);
v___x_3263_ = lean_nat_sub(v_n_3256_, v___x_3262_);
v_j_3264_ = lean_nat_sub(v___x_3263_, v_i_3259_);
lean_dec(v___x_3263_);
v_b_3265_ = lean_array_fget_borrowed(v_mr_3257_, v_j_3264_);
v___x_3266_ = lean_unsigned_to_nat(0u);
v___x_3267_ = lean_array_get_size(v_b_3265_);
v___x_3268_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__9));
v___x_3269_ = lean_nat_dec_lt(v___x_3266_, v___x_3267_);
if (v___x_3269_ == 0)
{
lean_dec(v_j_3264_);
lean_dec(v_f_3258_);
return v_r_3261_;
}
else
{
lean_object* v___f_3270_; lean_object* v___f_3271_; size_t v___x_3272_; size_t v___x_3273_; lean_object* v___x_3274_; 
v___f_3270_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3270_, 0, v_f_3258_);
lean_closure_set(v___f_3270_, 1, v_j_3264_);
v___f_3271_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1), 3, 1);
lean_closure_set(v___f_3271_, 0, v___f_3270_);
v___x_3272_ = ((size_t)0ULL);
v___x_3273_ = lean_usize_of_nat(v___x_3267_);
lean_inc(v_b_3265_);
v___x_3274_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3268_, v___f_3271_, v_b_3265_, v___x_3272_, v___x_3273_, v_r_3261_);
return v___x_3274_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__2___boxed(lean_object* v_n_3275_, lean_object* v_mr_3276_, lean_object* v_f_3277_, lean_object* v_i_3278_, lean_object* v_x_3279_, lean_object* v_r_3280_){
_start:
{
lean_object* v_res_3281_; 
v_res_3281_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__2(v_n_3275_, v_mr_3276_, v_f_3277_, v_i_3278_, v_x_3279_, v_r_3280_);
lean_dec(v_i_3278_);
lean_dec_ref(v_mr_3276_);
lean_dec(v_n_3275_);
return v_res_3281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg(lean_object* v_mr_3282_, lean_object* v_a_3283_, lean_object* v_f_3284_){
_start:
{
lean_object* v_n_3285_; lean_object* v___f_3286_; lean_object* v___x_3287_; 
v_n_3285_ = lean_array_get_size(v_mr_3282_);
v___f_3286_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__2___boxed), 6, 3);
lean_closure_set(v___f_3286_, 0, v_n_3285_);
lean_closure_set(v___f_3286_, 1, v_mr_3282_);
lean_closure_set(v___f_3286_, 2, v_f_3284_);
v___x_3287_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop(lean_box(0), v_n_3285_, v___f_3286_, v_n_3285_, lean_box(0), v_a_3283_);
return v___x_3287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux(lean_object* v_00_u03b1_3288_, lean_object* v_00_u03b2_3289_, lean_object* v_mr_3290_, lean_object* v_a_3291_, lean_object* v_f_3292_){
_start:
{
lean_object* v___x_3293_; 
v___x_3293_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg(v_mr_3290_, v_a_3291_, v_f_3292_);
return v___x_3293_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg(size_t v_sz_3294_, size_t v_i_3295_, lean_object* v_bs_3296_){
_start:
{
uint8_t v___x_3297_; 
v___x_3297_ = lean_usize_dec_lt(v_i_3295_, v_sz_3294_);
if (v___x_3297_ == 0)
{
return v_bs_3296_;
}
else
{
lean_object* v_v_3298_; lean_object* v___x_3299_; lean_object* v_bs_x27_3300_; size_t v___x_3301_; size_t v___x_3302_; lean_object* v___x_3303_; 
v_v_3298_ = lean_array_uget(v_bs_3296_, v_i_3295_);
v___x_3299_ = lean_unsigned_to_nat(0u);
v_bs_x27_3300_ = lean_array_uset(v_bs_3296_, v_i_3295_, v___x_3299_);
v___x_3301_ = ((size_t)1ULL);
v___x_3302_ = lean_usize_add(v_i_3295_, v___x_3301_);
v___x_3303_ = lean_array_uset(v_bs_x27_3300_, v_i_3295_, v_v_3298_);
v_i_3295_ = v___x_3302_;
v_bs_3296_ = v___x_3303_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg___boxed(lean_object* v_sz_3305_, lean_object* v_i_3306_, lean_object* v_bs_3307_){
_start:
{
size_t v_sz_boxed_3308_; size_t v_i_boxed_3309_; lean_object* v_res_3310_; 
v_sz_boxed_3308_ = lean_unbox_usize(v_sz_3305_);
lean_dec(v_sz_3305_);
v_i_boxed_3309_ = lean_unbox_usize(v_i_3306_);
lean_dec(v_i_3306_);
v_res_3310_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg(v_sz_boxed_3308_, v_i_boxed_3309_, v_bs_3307_);
return v_res_3310_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg(lean_object* v_as_3311_, size_t v_i_3312_, size_t v_stop_3313_, lean_object* v_b_3314_){
_start:
{
uint8_t v___x_3315_; 
v___x_3315_ = lean_usize_dec_eq(v_i_3312_, v_stop_3313_);
if (v___x_3315_ == 0)
{
lean_object* v___x_3316_; size_t v_sz_3317_; size_t v___x_3318_; lean_object* v___x_3319_; lean_object* v___x_3320_; size_t v___x_3321_; size_t v___x_3322_; 
v___x_3316_ = lean_array_uget_borrowed(v_as_3311_, v_i_3312_);
v_sz_3317_ = lean_array_size(v___x_3316_);
v___x_3318_ = ((size_t)0ULL);
lean_inc(v___x_3316_);
v___x_3319_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg(v_sz_3317_, v___x_3318_, v___x_3316_);
v___x_3320_ = l_Array_append___redArg(v_b_3314_, v___x_3319_);
lean_dec_ref(v___x_3319_);
v___x_3321_ = ((size_t)1ULL);
v___x_3322_ = lean_usize_add(v_i_3312_, v___x_3321_);
v_i_3312_ = v___x_3322_;
v_b_3314_ = v___x_3320_;
goto _start;
}
else
{
return v_b_3314_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg___boxed(lean_object* v_as_3324_, lean_object* v_i_3325_, lean_object* v_stop_3326_, lean_object* v_b_3327_){
_start:
{
size_t v_i_boxed_3328_; size_t v_stop_boxed_3329_; lean_object* v_res_3330_; 
v_i_boxed_3328_ = lean_unbox_usize(v_i_3325_);
lean_dec(v_i_3325_);
v_stop_boxed_3329_ = lean_unbox_usize(v_stop_3326_);
lean_dec(v_stop_3326_);
v_res_3330_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg(v_as_3324_, v_i_boxed_3328_, v_stop_boxed_3329_, v_b_3327_);
lean_dec_ref(v_as_3324_);
return v_res_3330_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg(lean_object* v_n_3331_, lean_object* v_aa_3332_, lean_object* v_n_3333_, lean_object* v_j_3334_, lean_object* v_a_3335_){
_start:
{
lean_object* v_zero_3336_; uint8_t v_isZero_3337_; 
v_zero_3336_ = lean_unsigned_to_nat(0u);
v_isZero_3337_ = lean_nat_dec_eq(v_j_3334_, v_zero_3336_);
if (v_isZero_3337_ == 1)
{
lean_dec(v_j_3334_);
return v_a_3335_;
}
else
{
lean_object* v_one_3338_; lean_object* v_n_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v_j_3342_; lean_object* v_b_3343_; lean_object* v___x_3344_; uint8_t v___x_3345_; 
v_one_3338_ = lean_unsigned_to_nat(1u);
v_n_3339_ = lean_nat_sub(v_j_3334_, v_one_3338_);
v___x_3340_ = lean_nat_sub(v_n_3333_, v_j_3334_);
lean_dec(v_j_3334_);
v___x_3341_ = lean_nat_sub(v_n_3331_, v_one_3338_);
v_j_3342_ = lean_nat_sub(v___x_3341_, v___x_3340_);
lean_dec(v___x_3340_);
lean_dec(v___x_3341_);
v_b_3343_ = lean_array_fget_borrowed(v_aa_3332_, v_j_3342_);
lean_dec(v_j_3342_);
v___x_3344_ = lean_array_get_size(v_b_3343_);
v___x_3345_ = lean_nat_dec_lt(v_zero_3336_, v___x_3344_);
if (v___x_3345_ == 0)
{
v_j_3334_ = v_n_3339_;
goto _start;
}
else
{
size_t v___x_3347_; size_t v___x_3348_; lean_object* v___x_3349_; 
v___x_3347_ = ((size_t)0ULL);
v___x_3348_ = lean_usize_of_nat(v___x_3344_);
v___x_3349_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg(v_b_3343_, v___x_3347_, v___x_3348_, v_a_3335_);
v_j_3334_ = v_n_3339_;
v_a_3335_ = v___x_3349_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg___boxed(lean_object* v_n_3351_, lean_object* v_aa_3352_, lean_object* v_n_3353_, lean_object* v_j_3354_, lean_object* v_a_3355_){
_start:
{
lean_object* v_res_3356_; 
v_res_3356_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg(v_n_3351_, v_aa_3352_, v_n_3353_, v_j_3354_, v_a_3355_);
lean_dec(v_n_3353_);
lean_dec_ref(v_aa_3352_);
lean_dec(v_n_3351_);
return v_res_3356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg(lean_object* v_mr_3357_, lean_object* v_a_3358_){
_start:
{
lean_object* v_n_3359_; lean_object* v___x_3360_; 
v_n_3359_ = lean_array_get_size(v_mr_3357_);
v___x_3360_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg(v_n_3359_, v_mr_3357_, v_n_3359_, v_n_3359_, v_a_3358_);
return v___x_3360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg___boxed(lean_object* v_mr_3361_, lean_object* v_a_3362_){
_start:
{
lean_object* v_res_3363_; 
v_res_3363_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg(v_mr_3361_, v_a_3362_);
lean_dec_ref(v_mr_3361_);
return v_res_3363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults___redArg(lean_object* v_mr_3364_, lean_object* v_a_3365_){
_start:
{
lean_object* v___x_3366_; 
v___x_3366_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg(v_mr_3364_, v_a_3365_);
return v___x_3366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults___redArg___boxed(lean_object* v_mr_3367_, lean_object* v_a_3368_){
_start:
{
lean_object* v_res_3369_; 
v_res_3369_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults___redArg(v_mr_3367_, v_a_3368_);
lean_dec_ref(v_mr_3367_);
return v_res_3369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults(lean_object* v_00_u03b1_3370_, lean_object* v_mr_3371_, lean_object* v_a_3372_){
_start:
{
lean_object* v___x_3373_; 
v___x_3373_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg(v_mr_3371_, v_a_3372_);
return v___x_3373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults___boxed(lean_object* v_00_u03b1_3374_, lean_object* v_mr_3375_, lean_object* v_a_3376_){
_start:
{
lean_object* v_res_3377_; 
v_res_3377_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults(v_00_u03b1_3374_, v_mr_3375_, v_a_3376_);
lean_dec_ref(v_mr_3375_);
return v_res_3377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0(lean_object* v_00_u03b1_3378_, lean_object* v_mr_3379_, lean_object* v_a_3380_){
_start:
{
lean_object* v___x_3381_; 
v___x_3381_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg(v_mr_3379_, v_a_3380_);
return v___x_3381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___boxed(lean_object* v_00_u03b1_3382_, lean_object* v_mr_3383_, lean_object* v_a_3384_){
_start:
{
lean_object* v_res_3385_; 
v_res_3385_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0(v_00_u03b1_3382_, v_mr_3383_, v_a_3384_);
lean_dec_ref(v_mr_3383_);
return v_res_3385_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0(lean_object* v_00_u03b1_3386_, size_t v_sz_3387_, size_t v_i_3388_, lean_object* v_bs_3389_){
_start:
{
lean_object* v___x_3390_; 
v___x_3390_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg(v_sz_3387_, v_i_3388_, v_bs_3389_);
return v___x_3390_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3391_, lean_object* v_sz_3392_, lean_object* v_i_3393_, lean_object* v_bs_3394_){
_start:
{
size_t v_sz_boxed_3395_; size_t v_i_boxed_3396_; lean_object* v_res_3397_; 
v_sz_boxed_3395_ = lean_unbox_usize(v_sz_3392_);
lean_dec(v_sz_3392_);
v_i_boxed_3396_ = lean_unbox_usize(v_i_3393_);
lean_dec(v_i_3393_);
v_res_3397_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0(v_00_u03b1_3391_, v_sz_boxed_3395_, v_i_boxed_3396_, v_bs_3394_);
return v_res_3397_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1(lean_object* v_00_u03b1_3398_, lean_object* v_as_3399_, size_t v_i_3400_, size_t v_stop_3401_, lean_object* v_b_3402_){
_start:
{
lean_object* v___x_3403_; 
v___x_3403_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg(v_as_3399_, v_i_3400_, v_stop_3401_, v_b_3402_);
return v___x_3403_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3404_, lean_object* v_as_3405_, lean_object* v_i_3406_, lean_object* v_stop_3407_, lean_object* v_b_3408_){
_start:
{
size_t v_i_boxed_3409_; size_t v_stop_boxed_3410_; lean_object* v_res_3411_; 
v_i_boxed_3409_ = lean_unbox_usize(v_i_3406_);
lean_dec(v_i_3406_);
v_stop_boxed_3410_ = lean_unbox_usize(v_stop_3407_);
lean_dec(v_stop_3407_);
v_res_3411_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1(v_00_u03b1_3404_, v_as_3405_, v_i_boxed_3409_, v_stop_boxed_3410_, v_b_3408_);
lean_dec_ref(v_as_3405_);
return v_res_3411_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2(lean_object* v_00_u03b1_3412_, lean_object* v_n_3413_, lean_object* v_aa_3414_, lean_object* v_n_3415_, lean_object* v_j_3416_, lean_object* v_a_3417_, lean_object* v_a_3418_){
_start:
{
lean_object* v___x_3419_; 
v___x_3419_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg(v_n_3413_, v_aa_3414_, v_n_3415_, v_j_3416_, v_a_3418_);
return v___x_3419_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3420_, lean_object* v_n_3421_, lean_object* v_aa_3422_, lean_object* v_n_3423_, lean_object* v_j_3424_, lean_object* v_a_3425_, lean_object* v_a_3426_){
_start:
{
lean_object* v_res_3427_; 
v_res_3427_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2(v_00_u03b1_3420_, v_n_3421_, v_aa_3422_, v_n_3423_, v_j_3424_, v_a_3425_, v_a_3426_);
lean_dec(v_n_3423_);
lean_dec_ref(v_aa_3422_);
lean_dec(v_n_3421_);
return v_res_3427_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___lam__0(lean_object* v_snd_3435_, lean_object* v___x_3436_, lean_object* v_score_3437_, lean_object* v___x_3438_, lean_object* v_k_3439_, lean_object* v_args_3440_, lean_object* v_cases_3441_){
_start:
{
lean_object* v___x_3442_; 
v___x_3442_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_snd_3435_, v_k_3439_);
if (!lean_is_scalar(v___x_3442_))
{
lean_object* v_val_3443_; lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; 
v_val_3443_ = lean_ctor_get(v___x_3442_, 0);
lean_inc(v_val_3443_);
lean_dec_ref_known(v___x_3442_, 1);
v___x_3444_ = l_Array_append___redArg(v___x_3436_, v_args_3440_);
v___x_3445_ = lean_nat_add(v_score_3437_, v___x_3438_);
v___x_3446_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3446_, 0, v___x_3444_);
lean_ctor_set(v___x_3446_, 1, v___x_3445_);
lean_ctor_set(v___x_3446_, 2, v_val_3443_);
v___x_3447_ = lean_array_push(v_cases_3441_, v___x_3446_);
return v___x_3447_;
}
else
{
lean_dec_ref(v___x_3436_);
return v_cases_3441_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___lam__0___boxed(lean_object* v_snd_3448_, lean_object* v___x_3449_, lean_object* v_score_3450_, lean_object* v___x_3451_, lean_object* v_k_3452_, lean_object* v_args_3453_, lean_object* v_cases_3454_){
_start:
{
lean_object* v_res_3455_; 
v_res_3455_ = l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___lam__0(v_snd_3448_, v___x_3449_, v_score_3450_, v___x_3451_, v_k_3452_, v_args_3453_, v_cases_3454_);
lean_dec_ref(v_args_3453_);
lean_dec(v_k_3452_);
lean_dec(v___x_3451_);
lean_dec(v_score_3450_);
lean_dec_ref(v_snd_3448_);
return v_res_3455_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(lean_object* v_cases_3456_, lean_object* v_result_3457_, lean_object* v_a_3458_, lean_object* v_a_3459_, lean_object* v_a_3460_, lean_object* v_a_3461_, lean_object* v_a_3462_){
_start:
{
lean_object* v___x_3464_; lean_object* v___x_3465_; uint8_t v___x_3466_; 
v___x_3464_ = lean_array_get_size(v_cases_3456_);
v___x_3465_ = lean_unsigned_to_nat(0u);
v___x_3466_ = lean_nat_dec_eq(v___x_3464_, v___x_3465_);
if (v___x_3466_ == 0)
{
lean_object* v___x_3467_; lean_object* v___x_3468_; lean_object* v___x_3469_; lean_object* v_ca_3470_; lean_object* v_todo_3471_; lean_object* v_score_3472_; lean_object* v_c_3473_; lean_object* v___x_3475_; uint8_t v_isShared_3476_; uint8_t v_isSharedCheck_3530_; 
v___x_3467_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedPartialMatch_default));
v___x_3468_ = lean_unsigned_to_nat(1u);
v___x_3469_ = lean_nat_sub(v___x_3464_, v___x_3468_);
v_ca_3470_ = lean_array_get(v___x_3467_, v_cases_3456_, v___x_3469_);
lean_dec(v___x_3469_);
v_todo_3471_ = lean_ctor_get(v_ca_3470_, 0);
v_score_3472_ = lean_ctor_get(v_ca_3470_, 1);
v_c_3473_ = lean_ctor_get(v_ca_3470_, 2);
v_isSharedCheck_3530_ = !lean_is_exclusive(v_ca_3470_);
if (v_isSharedCheck_3530_ == 0)
{
v___x_3475_ = v_ca_3470_;
v_isShared_3476_ = v_isSharedCheck_3530_;
goto v_resetjp_3474_;
}
else
{
lean_inc(v_c_3473_);
lean_inc(v_score_3472_);
lean_inc(v_todo_3471_);
lean_dec(v_ca_3470_);
v___x_3475_ = lean_box(0);
v_isShared_3476_ = v_isSharedCheck_3530_;
goto v_resetjp_3474_;
}
v_resetjp_3474_:
{
lean_object* v___x_3477_; lean_object* v_cases_3478_; lean_object* v___y_3479_; uint8_t v___y_3480_; 
v___x_3477_ = l_Lean_instInhabitedExpr;
v_cases_3478_ = lean_array_pop(v_cases_3456_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_c_3473_, v_a_3458_, v_a_3459_, v_a_3460_, v_a_3461_, v_a_3462_);
v___y_3479_ = _res.v0;
v___y_3480_ = _res.v1;
}
lean_dec(v_c_3473_);
if (v___y_3480_ == 0)
{
lean_object* v___y_3482_; uint8_t v___y_3483_; lean_object* v___y_3484_; lean_object* v___y_3485_; lean_object* v_snd_3504_; lean_object* v_fst_3505_; lean_object* v_fst_3506_; lean_object* v_snd_3507_; lean_object* v___x_3508_; uint8_t v___y_3510_; uint8_t v___x_3520_; 
v_snd_3504_ = lean_ctor_get(v___y_3479_, 1);
lean_inc(v_snd_3504_);
v_fst_3505_ = lean_ctor_get(v___y_3479_, 0);
lean_inc(v_fst_3505_);
lean_dec(v___y_3479_);
v_fst_3506_ = lean_ctor_get(v_snd_3504_, 0);
lean_inc(v_fst_3506_);
v_snd_3507_ = lean_ctor_get(v_snd_3504_, 1);
lean_inc(v_snd_3507_);
lean_dec(v_snd_3504_);
v___x_3508_ = lean_array_get_size(v_todo_3471_);
v___x_3520_ = lean_nat_dec_eq(v___x_3508_, v___x_3465_);
if (v___x_3520_ == 0)
{
uint8_t v___x_3521_; 
lean_dec(v_fst_3505_);
v___x_3521_ = lean_nat_dec_eq(v_fst_3506_, v___x_3465_);
if (v___x_3521_ == 0)
{
v___y_3510_ = v___x_3520_;
goto v___jp_3509_;
}
else
{
lean_object* v_size_3522_; uint8_t v___x_3523_; 
v_size_3522_ = lean_ctor_get(v_snd_3507_, 0);
v___x_3523_ = lean_nat_dec_eq(v_size_3522_, v___x_3465_);
if (v___x_3523_ == 0)
{
v___y_3510_ = v___x_3523_;
goto v___jp_3509_;
}
else
{
lean_dec(v_snd_3507_);
lean_dec(v_fst_3506_);
lean_del_object(v___x_3475_);
lean_dec(v_score_3472_);
lean_dec_ref(v_todo_3471_);
v_cases_3456_ = v_cases_3478_;
goto _start;
}
}
}
else
{
lean_object* v___x_3526_; 
lean_dec(v_snd_3507_);
lean_dec(v_fst_3506_);
lean_del_object(v___x_3475_);
lean_dec_ref(v_todo_3471_);
v___x_3526_ = l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg(v_result_3457_, v_score_3472_, v_fst_3505_);
lean_dec(v_score_3472_);
v_cases_3456_ = v_cases_3478_;
v_result_3457_ = v___x_3526_;
goto _start;
}
v___jp_3481_:
{
uint8_t v___x_3486_; lean_object* v___y_3487_; uint8_t v___y_3488_; 
v___x_3486_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(v___y_3484_, v___x_3486_, v___y_3483_, v_a_3459_, v_a_3460_, v_a_3461_, v_a_3462_);
v___y_3487_ = _res.v0;
v___y_3488_ = _res.v1;
}
if (v___y_3488_ == 0)
{
lean_object* v_fst_3489_; 
v_fst_3489_ = lean_ctor_get(v___y_3487_, 0);
lean_inc(v_fst_3489_);
switch(lean_obj_tag(v_fst_3489_))
{
case 3:
{
lean_dec(v___y_3487_);
lean_dec_ref(v___y_3482_);
v_cases_3456_ = v___y_3485_;
goto _start;
}
case 5:
{
lean_object* v_snd_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; 
v_snd_3492_ = lean_ctor_get(v___y_3487_, 1);
lean_inc(v_snd_3492_);
lean_dec(v___y_3487_);
v___x_3493_ = lean_box(4);
v___x_3494_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
lean_inc_ref(v___y_3482_);
v___x_3495_ = lean_apply_3(v___y_3482_, v___x_3493_, v___x_3494_, v___y_3485_);
v___x_3496_ = lean_apply_3(v___y_3482_, v_fst_3489_, v_snd_3492_, v___x_3495_);
v_cases_3456_ = v___x_3496_;
goto _start;
}
default: 
{
lean_object* v_snd_3499_; lean_object* v___x_3500_; 
v_snd_3499_ = lean_ctor_get(v___y_3487_, 1);
lean_inc(v_snd_3499_);
lean_dec(v___y_3487_);
v___x_3500_ = lean_apply_3(v___y_3482_, v_fst_3489_, v_snd_3499_, v___y_3485_);
v_cases_3456_ = v___x_3500_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3503_; 
lean_dec_ref(v___y_3485_);
lean_dec_ref(v___y_3482_);
lean_dec_ref(v_result_3457_);
v_tag_3503_ = 1;
struct lean_results_1 _res = {v___y_3487_, v_tag_3503_};
return _res;
}
}
v___jp_3509_:
{
lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; lean_object* v___f_3514_; uint8_t v___x_3515_; 
v___x_3511_ = lean_nat_sub(v___x_3508_, v___x_3468_);
v___x_3512_ = lean_array_get(v___x_3477_, v_todo_3471_, v___x_3511_);
lean_dec(v___x_3511_);
v___x_3513_ = lean_array_pop(v_todo_3471_);
lean_inc(v_score_3472_);
lean_inc_ref(v___x_3513_);
v___f_3514_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___lam__0___boxed), 7, 4);
lean_closure_set(v___f_3514_, 0, v_snd_3507_);
lean_closure_set(v___f_3514_, 1, v___x_3513_);
lean_closure_set(v___f_3514_, 2, v_score_3472_);
lean_closure_set(v___f_3514_, 3, v___x_3468_);
v___x_3515_ = lean_nat_dec_eq(v_fst_3506_, v___x_3465_);
if (v___x_3515_ == 0)
{
lean_object* v___x_3517_; 
if (v_isShared_3476_ == 0)
{
lean_ctor_set(v___x_3475_, 2, v_fst_3506_);
lean_ctor_set(v___x_3475_, 0, v___x_3513_);
v___x_3517_ = v___x_3475_;
goto v_reusejp_3516_;
}
else
{
lean_object* v_reuseFailAlloc_3519_; 
v_reuseFailAlloc_3519_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3519_, 0, v___x_3513_);
lean_ctor_set(v_reuseFailAlloc_3519_, 1, v_score_3472_);
lean_ctor_set(v_reuseFailAlloc_3519_, 2, v_fst_3506_);
v___x_3517_ = v_reuseFailAlloc_3519_;
goto v_reusejp_3516_;
}
v_reusejp_3516_:
{
lean_object* v___x_3518_; 
v___x_3518_ = lean_array_push(v_cases_3478_, v___x_3517_);
v___y_3482_ = v___f_3514_;
v___y_3483_ = v___y_3510_;
v___y_3484_ = v___x_3512_;
v___y_3485_ = v___x_3518_;
goto v___jp_3481_;
}
}
else
{
lean_dec_ref(v___x_3513_);
lean_dec(v_fst_3506_);
lean_del_object(v___x_3475_);
lean_dec(v_score_3472_);
v___y_3482_ = v___f_3514_;
v___y_3483_ = v___y_3510_;
v___y_3484_ = v___x_3512_;
v___y_3485_ = v_cases_3478_;
goto v___jp_3481_;
}
}
}
else
{
uint8_t v_tag_3529_; 
lean_dec_ref(v_cases_3478_);
lean_del_object(v___x_3475_);
lean_dec(v_score_3472_);
lean_dec_ref(v_todo_3471_);
lean_dec_ref(v_result_3457_);
v_tag_3529_ = 1;
struct lean_results_1 _res = {v___y_3479_, v_tag_3529_};
return _res;
}
}
}
else
{
uint8_t v_tag_3531_; 
lean_dec_ref(v_cases_3456_);
v_tag_3531_ = 0;
struct lean_results_1 _res = {v_result_3457_, v_tag_3531_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___boxed(lean_object* v_cases_3532_, lean_object* v_result_3533_, lean_object* v_a_3534_, lean_object* v_a_3535_, lean_object* v_a_3536_, lean_object* v_a_3537_, lean_object* v_a_3538_, lean_object* v_a_3539_){
_start:
{
lean_object* v_res_3540_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(v_cases_3532_, v_result_3533_, v_a_3534_, v_a_3535_, v_a_3536_, v_a_3537_, v_a_3538_);
v_res_3540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3540_, 0, _res.v0);
}
lean_dec(v_a_3538_);
lean_dec_ref(v_a_3537_);
lean_dec(v_a_3536_);
lean_dec_ref(v_a_3535_);
lean_dec(v_a_3534_);
return v_res_3540_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getMatchLoop(lean_object* v_00_u03b1_3541_, lean_object* v_cases_3542_, lean_object* v_result_3543_, lean_object* v_a_3544_, lean_object* v_a_3545_, lean_object* v_a_3546_, lean_object* v_a_3547_, lean_object* v_a_3548_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(v_cases_3542_, v_result_3543_, v_a_3544_, v_a_3545_, v_a_3546_, v_a_3547_, v_a_3548_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___boxed(lean_object* v_00_u03b1_3552_, lean_object* v_cases_3553_, lean_object* v_result_3554_, lean_object* v_a_3555_, lean_object* v_a_3556_, lean_object* v_a_3557_, lean_object* v_a_3558_, lean_object* v_a_3559_, lean_object* v_a_3560_){
_start:
{
lean_object* v_res_3561_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_getMatchLoop(v_00_u03b1_3552_, v_cases_3553_, v_result_3554_, v_a_3555_, v_a_3556_, v_a_3557_, v_a_3558_, v_a_3559_);
v_res_3561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3561_, 0, _res.v0);
}
lean_dec(v_a_3559_);
lean_dec_ref(v_a_3558_);
lean_dec(v_a_3557_);
lean_dec_ref(v_a_3556_);
lean_dec(v_a_3555_);
return v_res_3561_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getStarResult___redArg(lean_object* v_root_3564_, lean_object* v_a_3565_, lean_object* v_a_3566_, lean_object* v_a_3567_, lean_object* v_a_3568_, lean_object* v_a_3569_){
_start:
{
lean_object* v___x_3571_; lean_object* v___x_3572_; 
v___x_3571_ = lean_box(3);
v___x_3572_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_root_3564_, v___x_3571_);
if (!lean_is_scalar(v___x_3572_))
{
lean_object* v_val_3575_; lean_object* v___y_3576_; uint8_t v___y_3577_; 
v_val_3575_ = lean_ctor_get(v___x_3572_, 0);
lean_inc(v_val_3575_);
lean_dec_ref_known(v___x_3572_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_val_3575_, v_a_3565_, v_a_3566_, v_a_3567_, v_a_3568_, v_a_3569_);
v___y_3576_ = _res.v0;
v___y_3577_ = _res.v1;
}
lean_dec(v_val_3575_);
if (v___y_3577_ == 0)
{
lean_object* v_fst_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; lean_object* v___x_3581_; uint8_t v_tag_3582_; 
v_fst_3578_ = lean_ctor_get(v___y_3576_, 0);
lean_inc(v_fst_3578_);
lean_dec(v___y_3576_);
v___x_3579_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___closed__0));
v___x_3580_ = lean_unsigned_to_nat(1u);
v___x_3581_ = l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg(v___x_3579_, v___x_3580_, v_fst_3578_);
v_tag_3582_ = 0;
struct lean_results_1 _res = {v___x_3581_, v_tag_3582_};
return _res;
}
else
{
uint8_t v_tag_3583_; 
v_tag_3583_ = 1;
struct lean_results_1 _res = {v___y_3576_, v_tag_3583_};
return _res;
}
}
else
{
lean_object* v___x_3573_; uint8_t v_tag_3574_; 
v___x_3573_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___closed__0));
v_tag_3574_ = 0;
struct lean_results_1 _res = {v___x_3573_, v_tag_3574_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___boxed(lean_object* v_root_3584_, lean_object* v_a_3585_, lean_object* v_a_3586_, lean_object* v_a_3587_, lean_object* v_a_3588_, lean_object* v_a_3589_, lean_object* v_a_3590_){
_start:
{
lean_object* v_res_3591_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_getStarResult___redArg(v_root_3584_, v_a_3585_, v_a_3586_, v_a_3587_, v_a_3588_, v_a_3589_);
v_res_3591_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3591_, 0, _res.v0);
}
lean_dec(v_a_3589_);
lean_dec_ref(v_a_3588_);
lean_dec(v_a_3587_);
lean_dec_ref(v_a_3586_);
lean_dec(v_a_3585_);
lean_dec_ref(v_root_3584_);
return v_res_3591_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getStarResult(lean_object* v_00_u03b1_3592_, lean_object* v_root_3593_, lean_object* v_a_3594_, lean_object* v_a_3595_, lean_object* v_a_3596_, lean_object* v_a_3597_, lean_object* v_a_3598_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_getStarResult___redArg(v_root_3593_, v_a_3594_, v_a_3595_, v_a_3596_, v_a_3597_, v_a_3598_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult___boxed(lean_object* v_00_u03b1_3602_, lean_object* v_root_3603_, lean_object* v_a_3604_, lean_object* v_a_3605_, lean_object* v_a_3606_, lean_object* v_a_3607_, lean_object* v_a_3608_, lean_object* v_a_3609_){
_start:
{
lean_object* v_res_3610_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_getStarResult(v_00_u03b1_3602_, v_root_3603_, v_a_3604_, v_a_3605_, v_a_3606_, v_a_3607_, v_a_3608_);
v_res_3610_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3610_, 0, _res.v0);
}
lean_dec(v_a_3608_);
lean_dec_ref(v_a_3607_);
lean_dec(v_a_3606_);
lean_dec_ref(v_a_3605_);
lean_dec(v_a_3604_);
lean_dec_ref(v_root_3603_);
return v_res_3610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushRootCase(lean_object* v_r_3611_, lean_object* v_k_3612_, lean_object* v_args_3613_, lean_object* v_cases_3614_){
_start:
{
lean_object* v___x_3615_; 
v___x_3615_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_r_3611_, v_k_3612_);
if (!lean_is_scalar(v___x_3615_))
{
lean_object* v_val_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; 
v_val_3616_ = lean_ctor_get(v___x_3615_, 0);
lean_inc(v_val_3616_);
lean_dec_ref_known(v___x_3615_, 1);
v___x_3617_ = lean_unsigned_to_nat(1u);
v___x_3618_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3618_, 0, v_args_3613_);
lean_ctor_set(v___x_3618_, 1, v___x_3617_);
lean_ctor_set(v___x_3618_, 2, v_val_3616_);
v___x_3619_ = lean_array_push(v_cases_3614_, v___x_3618_);
return v___x_3619_;
}
else
{
lean_dec_ref(v_args_3613_);
return v_cases_3614_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushRootCase___boxed(lean_object* v_r_3620_, lean_object* v_k_3621_, lean_object* v_args_3622_, lean_object* v_cases_3623_){
_start:
{
lean_object* v_res_3624_; 
v_res_3624_ = l_Lean_Meta_LazyDiscrTree_pushRootCase(v_r_3620_, v_k_3621_, v_args_3622_, v_cases_3623_);
lean_dec(v_k_3621_);
lean_dec_ref(v_r_3620_);
return v_res_3624_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg(lean_object* v_root_3627_, lean_object* v_e_3628_, lean_object* v_a_3629_, lean_object* v_a_3630_, lean_object* v_a_3631_, lean_object* v_a_3632_, lean_object* v_a_3633_){
_start:
{
lean_object* v___y_3635_; uint8_t v___y_3636_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_getStarResult___redArg(v_root_3627_, v_a_3629_, v_a_3630_, v_a_3631_, v_a_3632_, v_a_3633_);
v___y_3635_ = _res.v0;
v___y_3636_ = _res.v1;
}
if (v___y_3636_ == 0)
{
uint8_t v___x_3637_; lean_object* v___y_3638_; uint8_t v___y_3639_; 
v___x_3637_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(v_e_3628_, v___x_3637_, v___x_3637_, v_a_3630_, v_a_3631_, v_a_3632_, v_a_3633_);
v___y_3638_ = _res.v0;
v___y_3639_ = _res.v1;
}
if (v___y_3639_ == 0)
{
lean_object* v_fst_3640_; 
v_fst_3640_ = lean_ctor_get(v___y_3638_, 0);
lean_inc(v_fst_3640_);
switch(lean_obj_tag(v_fst_3640_))
{
case 3:
{
lean_object* v___x_3641_; 
lean_dec(v___y_3638_);
v___x_3641_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___closed__0));
return l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(v___x_3641_, v___y_3635_, v_a_3629_, v_a_3630_, v_a_3631_, v_a_3632_, v_a_3633_);
}
case 5:
{
lean_object* v_snd_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___x_3648_; 
v_snd_3644_ = lean_ctor_get(v___y_3638_, 1);
lean_inc(v_snd_3644_);
lean_dec(v___y_3638_);
v___x_3645_ = lean_box(4);
v___x_3646_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___x_3647_ = l_Lean_Meta_LazyDiscrTree_pushRootCase(v_root_3627_, v___x_3645_, v___x_3646_, v___x_3646_);
v___x_3648_ = l_Lean_Meta_LazyDiscrTree_pushRootCase(v_root_3627_, v_fst_3640_, v_snd_3644_, v___x_3647_);
return l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(v___x_3648_, v___y_3635_, v_a_3629_, v_a_3630_, v_a_3631_, v_a_3632_, v_a_3633_);
}
default: 
{
lean_object* v_snd_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; 
v_snd_3651_ = lean_ctor_get(v___y_3638_, 1);
lean_inc(v_snd_3651_);
lean_dec(v___y_3638_);
v___x_3652_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___closed__0));
v___x_3653_ = l_Lean_Meta_LazyDiscrTree_pushRootCase(v_root_3627_, v_fst_3640_, v_snd_3651_, v___x_3652_);
lean_dec(v_fst_3640_);
return l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(v___x_3653_, v___y_3635_, v_a_3629_, v_a_3630_, v_a_3631_, v_a_3632_, v_a_3633_);
}
}
}
else
{
uint8_t v_tag_3656_; 
lean_dec(v___y_3635_);
v_tag_3656_ = 1;
struct lean_results_1 _res = {v___y_3638_, v_tag_3656_};
return _res;
}
}
else
{
lean_dec_ref(v_e_3628_);
struct lean_results_1 _res = {v___y_3635_, v___y_3636_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___boxed(lean_object* v_root_3657_, lean_object* v_e_3658_, lean_object* v_a_3659_, lean_object* v_a_3660_, lean_object* v_a_3661_, lean_object* v_a_3662_, lean_object* v_a_3663_, lean_object* v_a_3664_){
_start:
{
lean_object* v_res_3665_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg(v_root_3657_, v_e_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_, v_a_3663_);
v_res_3665_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3665_, 0, _res.v0);
}
lean_dec(v_a_3663_);
lean_dec_ref(v_a_3662_);
lean_dec(v_a_3661_);
lean_dec_ref(v_a_3660_);
lean_dec(v_a_3659_);
lean_dec_ref(v_root_3657_);
return v_res_3665_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getMatchCore(lean_object* v_00_u03b1_3666_, lean_object* v_root_3667_, lean_object* v_e_3668_, lean_object* v_a_3669_, lean_object* v_a_3670_, lean_object* v_a_3671_, lean_object* v_a_3672_, lean_object* v_a_3673_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg(v_root_3667_, v_e_3668_, v_a_3669_, v_a_3670_, v_a_3671_, v_a_3672_, v_a_3673_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore___boxed(lean_object* v_00_u03b1_3677_, lean_object* v_root_3678_, lean_object* v_e_3679_, lean_object* v_a_3680_, lean_object* v_a_3681_, lean_object* v_a_3682_, lean_object* v_a_3683_, lean_object* v_a_3684_, lean_object* v_a_3685_){
_start:
{
lean_object* v_res_3686_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_getMatchCore(v_00_u03b1_3677_, v_root_3678_, v_e_3679_, v_a_3680_, v_a_3681_, v_a_3682_, v_a_3683_, v_a_3684_);
v_res_3686_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3686_, 0, _res.v0);
}
lean_dec(v_a_3684_);
lean_dec_ref(v_a_3683_);
lean_dec(v_a_3682_);
lean_dec_ref(v_a_3681_);
lean_dec(v_a_3680_);
lean_dec_ref(v_root_3678_);
return v_res_3686_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getMatch___redArg(lean_object* v_d_3687_, lean_object* v_e_3688_, lean_object* v_a_3689_, lean_object* v_a_3690_, lean_object* v_a_3691_, lean_object* v_a_3692_){
_start:
{
lean_object* v___y_3695_; lean_object* v_roots_3700_; lean_object* v___x_3701_; uint8_t v_transparency_3702_; lean_object* v___x_3703_; uint8_t v___x_3704_; uint8_t v___x_3705_; 
v_roots_3700_ = lean_ctor_get(v_d_3687_, 1);
v___x_3701_ = l_Lean_Meta_Context_config(v_a_3689_);
v_transparency_3702_ = lean_ctor_get_uint8(v___x_3701_, 9);
lean_dec_ref(v___x_3701_);
lean_inc_ref(v_roots_3700_);
v___x_3703_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_getMatchCore___boxed), 9, 3);
lean_closure_set(v___x_3703_, 0, lean_box(0));
lean_closure_set(v___x_3703_, 1, v_roots_3700_);
lean_closure_set(v___x_3703_, 2, v_e_3688_);
v___x_3704_ = 2;
v___x_3705_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_3702_, v___x_3704_);
if (v___x_3705_ == 0)
{
lean_object* v_keyedConfig_3706_; uint8_t v_trackZetaDelta_3707_; lean_object* v_zetaDeltaSet_3708_; lean_object* v_lctx_3709_; lean_object* v_localInstances_3710_; lean_object* v_defEqCtx_x3f_3711_; lean_object* v_synthPendingDepth_3712_; lean_object* v_customCanUnfoldPredicate_x3f_3713_; uint8_t v_univApprox_3714_; uint8_t v_inTypeClassResolution_3715_; uint8_t v_cacheInferType_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; 
v_keyedConfig_3706_ = lean_ctor_get(v_a_3689_, 0);
v_trackZetaDelta_3707_ = lean_ctor_get_uint8(v_a_3689_, sizeof(void*)*7);
v_zetaDeltaSet_3708_ = lean_ctor_get(v_a_3689_, 1);
v_lctx_3709_ = lean_ctor_get(v_a_3689_, 2);
v_localInstances_3710_ = lean_ctor_get(v_a_3689_, 3);
v_defEqCtx_x3f_3711_ = lean_ctor_get(v_a_3689_, 4);
v_synthPendingDepth_3712_ = lean_ctor_get(v_a_3689_, 5);
v_customCanUnfoldPredicate_x3f_3713_ = lean_ctor_get(v_a_3689_, 6);
v_univApprox_3714_ = lean_ctor_get_uint8(v_a_3689_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_3715_ = lean_ctor_get_uint8(v_a_3689_, sizeof(void*)*7 + 2);
v_cacheInferType_3716_ = lean_ctor_get_uint8(v_a_3689_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_3706_);
v___x_3717_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_3704_, v_keyedConfig_3706_);
lean_inc(v_customCanUnfoldPredicate_x3f_3713_);
lean_inc(v_synthPendingDepth_3712_);
lean_inc(v_defEqCtx_x3f_3711_);
lean_inc_ref(v_localInstances_3710_);
lean_inc_ref(v_lctx_3709_);
lean_inc(v_zetaDeltaSet_3708_);
v___x_3718_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3718_, 0, v___x_3717_);
lean_ctor_set(v___x_3718_, 1, v_zetaDeltaSet_3708_);
lean_ctor_set(v___x_3718_, 2, v_lctx_3709_);
lean_ctor_set(v___x_3718_, 3, v_localInstances_3710_);
lean_ctor_set(v___x_3718_, 4, v_defEqCtx_x3f_3711_);
lean_ctor_set(v___x_3718_, 5, v_synthPendingDepth_3712_);
lean_ctor_set(v___x_3718_, 6, v_customCanUnfoldPredicate_x3f_3713_);
lean_ctor_set_uint8(v___x_3718_, sizeof(void*)*7, v_trackZetaDelta_3707_);
lean_ctor_set_uint8(v___x_3718_, sizeof(void*)*7 + 1, v_univApprox_3714_);
lean_ctor_set_uint8(v___x_3718_, sizeof(void*)*7 + 2, v_inTypeClassResolution_3715_);
lean_ctor_set_uint8(v___x_3718_, sizeof(void*)*7 + 3, v_cacheInferType_3716_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_d_3687_, v___x_3703_, v___x_3718_, v_a_3690_, v_a_3691_, v_a_3692_);
v___x_3719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3719_, 0, _res.v0);
}
lean_dec_ref_known(v___x_3718_, 7);
v___y_3695_ = v___x_3719_;
goto v___jp_3694_;
}
else
{
lean_object* v___x_3720_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_d_3687_, v___x_3703_, v_a_3689_, v_a_3690_, v_a_3691_, v_a_3692_);
v___x_3720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3720_, 0, _res.v0);
}
v___y_3695_ = v___x_3720_;
goto v___jp_3694_;
}
v___jp_3694_:
{
if (lean_ptr_tag(v___y_3695_) == 0)
{
lean_object* v_a_3696_; uint8_t v_tag_3697_; 
v_a_3696_ = lean_ctor_get(v___y_3695_, 0);
lean_inc(v_a_3696_);
lean_dec_ref_known(v___y_3695_, 1);
v_tag_3697_ = 0;
struct lean_results_1 _res = {v_a_3696_, v_tag_3697_};
return _res;
}
else
{
lean_object* v_a_3698_; uint8_t v_tag_3699_; 
v_a_3698_ = lean_ctor_get(v___y_3695_, 0);
lean_inc(v_a_3698_);
lean_dec_ref_known(v___y_3695_, 1);
v_tag_3699_ = 1;
struct lean_results_1 _res = {v_a_3698_, v_tag_3699_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatch___redArg___boxed(lean_object* v_d_3721_, lean_object* v_e_3722_, lean_object* v_a_3723_, lean_object* v_a_3724_, lean_object* v_a_3725_, lean_object* v_a_3726_, lean_object* v_a_3727_){
_start:
{
lean_object* v_res_3728_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_getMatch___redArg(v_d_3721_, v_e_3722_, v_a_3723_, v_a_3724_, v_a_3725_, v_a_3726_);
v_res_3728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3728_, 0, _res.v0);
}
lean_dec(v_a_3726_);
lean_dec_ref(v_a_3725_);
lean_dec(v_a_3724_);
lean_dec_ref(v_a_3723_);
return v_res_3728_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getMatch(lean_object* v_00_u03b1_3729_, lean_object* v_d_3730_, lean_object* v_e_3731_, lean_object* v_a_3732_, lean_object* v_a_3733_, lean_object* v_a_3734_, lean_object* v_a_3735_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_getMatch___redArg(v_d_3730_, v_e_3731_, v_a_3732_, v_a_3733_, v_a_3734_, v_a_3735_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatch___boxed(lean_object* v_00_u03b1_3739_, lean_object* v_d_3740_, lean_object* v_e_3741_, lean_object* v_a_3742_, lean_object* v_a_3743_, lean_object* v_a_3744_, lean_object* v_a_3745_, lean_object* v_a_3746_){
_start:
{
lean_object* v_res_3747_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_getMatch(v_00_u03b1_3739_, v_d_3740_, v_e_3741_, v_a_3742_, v_a_3743_, v_a_3744_, v_a_3745_);
v_res_3747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3747_, 0, _res.v0);
}
lean_dec(v_a_3745_);
lean_dec_ref(v_a_3744_);
lean_dec(v_a_3743_);
lean_dec_ref(v_a_3742_);
return v_res_3747_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1(void){
_start:
{
lean_object* v___x_3750_; lean_object* v___x_3751_; lean_object* v___x_3752_; 
v___x_3750_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__0));
v___x_3751_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_3752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3752_, 0, v___x_3751_);
lean_ctor_set(v___x_3752_, 1, v___x_3750_);
return v___x_3752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg(){
_start:
{
lean_object* v___x_3754_; 
v___x_3754_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1);
return v___x_3754_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___boxed(lean_object* v___dummy_3755_){
_start:
{
lean_object* v_res_3756_; 
v_res_3756_ = l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg();
return v_res_3756_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0(void){
_start:
{
lean_object* v___x_3757_; 
v___x_3757_ = l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg();
return v___x_3757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default(lean_object* v_00_u03b1_3758_){
_start:
{
lean_object* v___x_3759_; 
v___x_3759_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0);
return v___x_3759_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree___redArg(){
_start:
{
lean_object* v___x_3761_; 
v___x_3761_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0);
return v___x_3761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree___redArg___boxed(lean_object* v___dummy_3762_){
_start:
{
lean_object* v_res_3763_; 
v_res_3763_ = l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree___redArg();
return v_res_3763_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree(lean_object* v_a_3764_){
_start:
{
lean_object* v___x_3765_; 
v___x_3765_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0);
return v___x_3765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt___redArg(lean_object* v_d_3766_, lean_object* v_k_3767_, lean_object* v_f_3768_){
_start:
{
lean_object* v_roots_3769_; lean_object* v_tries_3770_; lean_object* v___x_3771_; 
v_roots_3769_ = lean_ctor_get(v_d_3766_, 0);
v_tries_3770_ = lean_ctor_get(v_d_3766_, 1);
v___x_3771_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_roots_3769_, v_k_3767_);
if (!lean_is_scalar(v___x_3771_))
{
lean_object* v_val_3786_; lean_object* v___x_3787_; uint8_t v___x_3788_; 
lean_dec(v_k_3767_);
v_val_3786_ = lean_ctor_get(v___x_3771_, 0);
lean_inc(v_val_3786_);
lean_dec_ref_known(v___x_3771_, 1);
v___x_3787_ = lean_array_get_size(v_tries_3770_);
v___x_3788_ = lean_nat_dec_lt(v_val_3786_, v___x_3787_);
if (v___x_3788_ == 0)
{
lean_dec(v_val_3786_);
lean_dec_ref(v_f_3768_);
return v_d_3766_;
}
else
{
lean_object* v___x_3790_; uint8_t v_isShared_3791_; uint8_t v_isSharedCheck_3801_; 
lean_inc_ref(v_tries_3770_);
lean_inc_ref(v_roots_3769_);
v_isSharedCheck_3801_ = !lean_is_exclusive(v_d_3766_);
if (v_isSharedCheck_3801_ == 0)
{
lean_object* v_unused_3802_; lean_object* v_unused_3803_; 
v_unused_3802_ = lean_ctor_get(v_d_3766_, 1);
lean_dec(v_unused_3802_);
v_unused_3803_ = lean_ctor_get(v_d_3766_, 0);
lean_dec(v_unused_3803_);
v___x_3790_ = v_d_3766_;
v_isShared_3791_ = v_isSharedCheck_3801_;
goto v_resetjp_3789_;
}
else
{
lean_dec(v_d_3766_);
v___x_3790_ = lean_box(0);
v_isShared_3791_ = v_isSharedCheck_3801_;
goto v_resetjp_3789_;
}
v_resetjp_3789_:
{
lean_object* v_xs_3792_; lean_object* v_v_3793_; lean_object* v___x_3794_; lean_object* v_xs_x27_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3799_; 
v_xs_3792_ = lean_ensure_exclusive_array(v_tries_3770_);
v_v_3793_ = lean_array_fget_borrowed(v_xs_3792_, v_val_3786_);
v___x_3794_ = lean_box(0);
v_xs_x27_3795_ = lean_array_fset_exclusive_no_dec(v_xs_3792_, v_val_3786_, v___x_3794_);
v___x_3796_ = lean_apply_1(v_f_3768_, v_v_3793_);
v___x_3797_ = lean_array_fset(v_xs_x27_3795_, v_val_3786_, v___x_3796_);
lean_dec(v_val_3786_);
if (v_isShared_3791_ == 0)
{
lean_ctor_set(v___x_3790_, 1, v___x_3797_);
v___x_3799_ = v___x_3790_;
goto v_reusejp_3798_;
}
else
{
lean_object* v_reuseFailAlloc_3800_; 
v_reuseFailAlloc_3800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3800_, 0, v_roots_3769_);
lean_ctor_set(v_reuseFailAlloc_3800_, 1, v___x_3797_);
v___x_3799_ = v_reuseFailAlloc_3800_;
goto v_reusejp_3798_;
}
v_reusejp_3798_:
{
return v___x_3799_;
}
}
}
}
else
{
lean_object* v___x_3773_; uint8_t v_isShared_3774_; uint8_t v_isSharedCheck_3783_; 
lean_inc_ref(v_tries_3770_);
lean_inc_ref(v_roots_3769_);
v_isSharedCheck_3783_ = !lean_is_exclusive(v_d_3766_);
if (v_isSharedCheck_3783_ == 0)
{
lean_object* v_unused_3784_; lean_object* v_unused_3785_; 
v_unused_3784_ = lean_ctor_get(v_d_3766_, 1);
lean_dec(v_unused_3784_);
v_unused_3785_ = lean_ctor_get(v_d_3766_, 0);
lean_dec(v_unused_3785_);
v___x_3773_ = v_d_3766_;
v_isShared_3774_ = v_isSharedCheck_3783_;
goto v_resetjp_3772_;
}
else
{
lean_dec(v_d_3766_);
v___x_3773_ = lean_box(0);
v_isShared_3774_ = v_isSharedCheck_3783_;
goto v_resetjp_3772_;
}
v_resetjp_3772_:
{
lean_object* v___x_3775_; lean_object* v_roots_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3781_; 
v___x_3775_ = lean_array_get_size(v_tries_3770_);
v_roots_3776_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3___redArg(v_roots_3769_, v_k_3767_, v___x_3775_);
v___x_3777_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__3));
v___x_3778_ = lean_apply_1(v_f_3768_, v___x_3777_);
v___x_3779_ = lean_array_push(v_tries_3770_, v___x_3778_);
if (v_isShared_3774_ == 0)
{
lean_ctor_set(v___x_3773_, 1, v___x_3779_);
lean_ctor_set(v___x_3773_, 0, v_roots_3776_);
v___x_3781_ = v___x_3773_;
goto v_reusejp_3780_;
}
else
{
lean_object* v_reuseFailAlloc_3782_; 
v_reuseFailAlloc_3782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3782_, 0, v_roots_3776_);
lean_ctor_set(v_reuseFailAlloc_3782_, 1, v___x_3779_);
v___x_3781_ = v_reuseFailAlloc_3782_;
goto v_reusejp_3780_;
}
v_reusejp_3780_:
{
return v___x_3781_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt(lean_object* v_00_u03b1_3804_, lean_object* v_d_3805_, lean_object* v_k_3806_, lean_object* v_f_3807_){
_start:
{
lean_object* v___x_3808_; 
v___x_3808_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt___redArg(v_d_3805_, v_k_3806_, v_f_3807_);
return v___x_3808_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg___lam__0(lean_object* v_e_3809_, lean_object* v_x_3810_){
_start:
{
lean_object* v___x_3811_; 
v___x_3811_ = lean_array_push(v_x_3810_, v_e_3809_);
return v___x_3811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg(lean_object* v_d_3812_, lean_object* v_k_3813_, lean_object* v_e_3814_){
_start:
{
lean_object* v___f_3815_; lean_object* v___x_3816_; 
v___f_3815_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3815_, 0, v_e_3814_);
v___x_3816_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt___redArg(v_d_3812_, v_k_3813_, v___f_3815_);
return v___x_3816_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push(lean_object* v_00_u03b1_3817_, lean_object* v_d_3818_, lean_object* v_k_3819_, lean_object* v_e_3820_){
_start:
{
lean_object* v___x_3821_; 
v___x_3821_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg(v_d_3818_, v_k_3819_, v_e_3820_);
return v___x_3821_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg(size_t v_sz_3822_, size_t v_i_3823_, lean_object* v_bs_3824_){
_start:
{
uint8_t v___x_3825_; 
v___x_3825_ = lean_usize_dec_lt(v_i_3823_, v_sz_3822_);
if (v___x_3825_ == 0)
{
return v_bs_3824_;
}
else
{
lean_object* v_v_3826_; lean_object* v___x_3827_; lean_object* v_bs_x27_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; lean_object* v___x_3831_; size_t v___x_3832_; size_t v___x_3833_; lean_object* v___x_3834_; 
v_v_3826_ = lean_array_uget(v_bs_3824_, v_i_3823_);
v___x_3827_ = lean_unsigned_to_nat(0u);
v_bs_x27_3828_ = lean_array_uset(v_bs_3824_, v_i_3823_, v___x_3827_);
v___x_3829_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__0));
v___x_3830_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_3831_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3831_, 0, v___x_3829_);
lean_ctor_set(v___x_3831_, 1, v___x_3827_);
lean_ctor_set(v___x_3831_, 2, v___x_3830_);
lean_ctor_set(v___x_3831_, 3, v_v_3826_);
v___x_3832_ = ((size_t)1ULL);
v___x_3833_ = lean_usize_add(v_i_3823_, v___x_3832_);
v___x_3834_ = lean_array_uset(v_bs_x27_3828_, v_i_3823_, v___x_3831_);
v_i_3823_ = v___x_3833_;
v_bs_3824_ = v___x_3834_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg___boxed(lean_object* v_sz_3836_, lean_object* v_i_3837_, lean_object* v_bs_3838_){
_start:
{
size_t v_sz_boxed_3839_; size_t v_i_boxed_3840_; lean_object* v_res_3841_; 
v_sz_boxed_3839_ = lean_unbox_usize(v_sz_3836_);
lean_dec(v_sz_3836_);
v_i_boxed_3840_ = lean_unbox_usize(v_i_3837_);
lean_dec(v_i_3837_);
v_res_3841_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg(v_sz_boxed_3839_, v_i_boxed_3840_, v_bs_3838_);
return v_res_3841_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__1(lean_object* v_x_3842_, lean_object* v_x_3843_){
_start:
{
if (!lean_is_scalar(v_x_3843_))
{
lean_object* v_key_3844_; lean_object* v_value_3845_; lean_object* v_tail_3846_; lean_object* v___x_3847_; lean_object* v___x_3848_; lean_object* v___x_3849_; 
v_key_3844_ = lean_ctor_get(v_x_3843_, 0);
lean_inc(v_key_3844_);
v_value_3845_ = lean_ctor_get(v_x_3843_, 1);
lean_inc(v_value_3845_);
v_tail_3846_ = lean_ctor_get(v_x_3843_, 2);
lean_inc(v_tail_3846_);
lean_dec_ref_known(v_x_3843_, 3);
v___x_3847_ = lean_unsigned_to_nat(1u);
v___x_3848_ = lean_nat_add(v_value_3845_, v___x_3847_);
lean_dec(v_value_3845_);
v___x_3849_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3___redArg(v_x_3842_, v_key_3844_, v___x_3848_);
v_x_3842_ = v___x_3849_;
v_x_3843_ = v_tail_3846_;
goto _start;
}
else
{
return v_x_3842_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__2(lean_object* v_as_3851_, size_t v_i_3852_, size_t v_stop_3853_, lean_object* v_b_3854_){
_start:
{
uint8_t v___x_3855_; 
v___x_3855_ = lean_usize_dec_eq(v_i_3852_, v_stop_3853_);
if (v___x_3855_ == 0)
{
lean_object* v___x_3856_; lean_object* v___x_3857_; size_t v___x_3858_; size_t v___x_3859_; 
v___x_3856_ = lean_array_uget_borrowed(v_as_3851_, v_i_3852_);
lean_inc(v___x_3856_);
v___x_3857_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__1(v_b_3854_, v___x_3856_);
v___x_3858_ = ((size_t)1ULL);
v___x_3859_ = lean_usize_add(v_i_3852_, v___x_3858_);
v_i_3852_ = v___x_3859_;
v_b_3854_ = v___x_3857_;
goto _start;
}
else
{
return v_b_3854_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__2___boxed(lean_object* v_as_3861_, lean_object* v_i_3862_, lean_object* v_stop_3863_, lean_object* v_b_3864_){
_start:
{
size_t v_i_boxed_3865_; size_t v_stop_boxed_3866_; lean_object* v_res_3867_; 
v_i_boxed_3865_ = lean_unbox_usize(v_i_3862_);
lean_dec(v_i_3862_);
v_stop_boxed_3866_ = lean_unbox_usize(v_stop_3863_);
lean_dec(v_stop_3863_);
v_res_3867_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__2(v_as_3861_, v_i_boxed_3865_, v_stop_boxed_3866_, v_b_3864_);
lean_dec_ref(v_as_3861_);
return v_res_3867_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(lean_object* v_d_3868_){
_start:
{
lean_object* v_roots_3869_; lean_object* v_tries_3870_; lean_object* v___x_3872_; uint8_t v_isShared_3873_; uint8_t v_isSharedCheck_3893_; 
v_roots_3869_ = lean_ctor_get(v_d_3868_, 0);
v_tries_3870_ = lean_ctor_get(v_d_3868_, 1);
v_isSharedCheck_3893_ = !lean_is_exclusive(v_d_3868_);
if (v_isSharedCheck_3893_ == 0)
{
v___x_3872_ = v_d_3868_;
v_isShared_3873_ = v_isSharedCheck_3893_;
goto v_resetjp_3871_;
}
else
{
lean_inc(v_tries_3870_);
lean_inc(v_roots_3869_);
lean_dec(v_d_3868_);
v___x_3872_ = lean_box(0);
v_isShared_3873_ = v_isSharedCheck_3893_;
goto v_resetjp_3871_;
}
v_resetjp_3871_:
{
lean_object* v___y_3875_; lean_object* v_buckets_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; uint8_t v___x_3889_; 
v_buckets_3886_ = lean_ctor_get(v_roots_3869_, 1);
v___x_3887_ = lean_unsigned_to_nat(0u);
v___x_3888_ = lean_array_get_size(v_buckets_3886_);
v___x_3889_ = lean_nat_dec_lt(v___x_3887_, v___x_3888_);
if (v___x_3889_ == 0)
{
v___y_3875_ = v_roots_3869_;
goto v___jp_3874_;
}
else
{
size_t v___x_3890_; size_t v___x_3891_; lean_object* v___x_3892_; 
lean_inc_ref(v_buckets_3886_);
v___x_3890_ = ((size_t)0ULL);
v___x_3891_ = lean_usize_of_nat(v___x_3888_);
v___x_3892_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__2(v_buckets_3886_, v___x_3890_, v___x_3891_, v_roots_3869_);
lean_dec_ref(v_buckets_3886_);
v___y_3875_ = v___x_3892_;
goto v___jp_3874_;
}
v___jp_3874_:
{
lean_object* v___x_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; size_t v_sz_3879_; size_t v___x_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3884_; 
v___x_3876_ = lean_unsigned_to_nat(1u);
v___x_3877_ = lean_mk_empty_array_with_capacity(v___x_3876_);
lean_dec_ref(v___x_3877_);
v___x_3878_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0);
v_sz_3879_ = lean_array_size(v_tries_3870_);
v___x_3880_ = ((size_t)0ULL);
v___x_3881_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg(v_sz_3879_, v___x_3880_, v_tries_3870_);
v___x_3882_ = l_Array_append___redArg(v___x_3878_, v___x_3881_);
lean_dec_ref(v___x_3881_);
if (v_isShared_3873_ == 0)
{
lean_ctor_set(v___x_3872_, 1, v___y_3875_);
lean_ctor_set(v___x_3872_, 0, v___x_3882_);
v___x_3884_ = v___x_3872_;
goto v_reusejp_3883_;
}
else
{
lean_object* v_reuseFailAlloc_3885_; 
v_reuseFailAlloc_3885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3885_, 0, v___x_3882_);
lean_ctor_set(v_reuseFailAlloc_3885_, 1, v___y_3875_);
v___x_3884_ = v_reuseFailAlloc_3885_;
goto v_reusejp_3883_;
}
v_reusejp_3883_:
{
return v___x_3884_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy(lean_object* v_00_u03b1_3894_, lean_object* v_d_3895_){
_start:
{
lean_object* v___x_3896_; 
v___x_3896_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(v_d_3895_);
return v___x_3896_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0(lean_object* v_00_u03b1_3897_, size_t v_sz_3898_, size_t v_i_3899_, lean_object* v_bs_3900_){
_start:
{
lean_object* v___x_3901_; 
v___x_3901_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg(v_sz_3898_, v_i_3899_, v_bs_3900_);
return v___x_3901_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___boxed(lean_object* v_00_u03b1_3902_, lean_object* v_sz_3903_, lean_object* v_i_3904_, lean_object* v_bs_3905_){
_start:
{
size_t v_sz_boxed_3906_; size_t v_i_boxed_3907_; lean_object* v_res_3908_; 
v_sz_boxed_3906_ = lean_unbox_usize(v_sz_3903_);
lean_dec(v_sz_3903_);
v_i_boxed_3907_ = lean_unbox_usize(v_i_3904_);
lean_dec(v_i_3904_);
v_res_3908_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0(v_00_u03b1_3902_, v_sz_boxed_3906_, v_i_boxed_3907_, v_bs_3905_);
return v_res_3908_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___lam__0(lean_object* v_y_3909_, lean_object* v_x_3910_){
_start:
{
lean_object* v___x_3911_; 
v___x_3911_ = l_Array_append___redArg(v_x_3910_, v_y_3909_);
return v___x_3911_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___lam__0___boxed(lean_object* v_y_3912_, lean_object* v_x_3913_){
_start:
{
lean_object* v_res_3914_; 
v_res_3914_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___lam__0(v_y_3912_, v_x_3913_);
lean_dec_ref(v_y_3912_);
return v_res_3914_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_3915_; 
v___x_3915_ = l_Array_instInhabited___redArg();
return v___x_3915_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg(lean_object* v_tries_3916_, lean_object* v_snd_3917_, lean_object* v_x_3918_, lean_object* v_x_3919_){
_start:
{
if (!lean_is_scalar(v_x_3919_))
{
lean_object* v_key_3920_; lean_object* v_value_3921_; lean_object* v_tail_3922_; lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; 
v_key_3920_ = lean_ctor_get(v_x_3919_, 0);
lean_inc(v_key_3920_);
v_value_3921_ = lean_ctor_get(v_x_3919_, 1);
lean_inc(v_value_3921_);
v_tail_3922_ = lean_ctor_get(v_x_3919_, 2);
lean_inc(v_tail_3922_);
lean_dec_ref_known(v_x_3919_, 3);
v___x_3923_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___closed__0, &l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___closed__0_once, _init_l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___closed__0);
v___x_3924_ = lean_array_get_borrowed(v___x_3923_, v_tries_3916_, v_value_3921_);
lean_dec(v_value_3921_);
lean_inc_ref(v_snd_3917_);
lean_inc(v___x_3924_);
v___x_3925_ = lean_apply_1(v_snd_3917_, v___x_3924_);
v___x_3926_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt___redArg(v_x_3918_, v_key_3920_, v___x_3925_);
v_x_3918_ = v___x_3926_;
v_x_3919_ = v_tail_3922_;
goto _start;
}
else
{
lean_dec_ref(v_snd_3917_);
return v_x_3918_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___boxed(lean_object* v_tries_3928_, lean_object* v_snd_3929_, lean_object* v_x_3930_, lean_object* v_x_3931_){
_start:
{
lean_object* v_res_3932_; 
v_res_3932_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg(v_tries_3928_, v_snd_3929_, v_x_3930_, v_x_3931_);
lean_dec_ref(v_tries_3928_);
return v_res_3932_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg(lean_object* v_tries_3933_, lean_object* v_snd_3934_, lean_object* v_as_3935_, size_t v_i_3936_, size_t v_stop_3937_, lean_object* v_b_3938_){
_start:
{
uint8_t v___x_3939_; 
v___x_3939_ = lean_usize_dec_eq(v_i_3936_, v_stop_3937_);
if (v___x_3939_ == 0)
{
lean_object* v___x_3940_; lean_object* v___x_3941_; size_t v___x_3942_; size_t v___x_3943_; 
v___x_3940_ = lean_array_uget_borrowed(v_as_3935_, v_i_3936_);
lean_inc(v___x_3940_);
lean_inc_ref(v_snd_3934_);
v___x_3941_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg(v_tries_3933_, v_snd_3934_, v_b_3938_, v___x_3940_);
v___x_3942_ = ((size_t)1ULL);
v___x_3943_ = lean_usize_add(v_i_3936_, v___x_3942_);
v_i_3936_ = v___x_3943_;
v_b_3938_ = v___x_3941_;
goto _start;
}
else
{
lean_dec_ref(v_snd_3934_);
return v_b_3938_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg___boxed(lean_object* v_tries_3945_, lean_object* v_snd_3946_, lean_object* v_as_3947_, lean_object* v_i_3948_, lean_object* v_stop_3949_, lean_object* v_b_3950_){
_start:
{
size_t v_i_boxed_3951_; size_t v_stop_boxed_3952_; lean_object* v_res_3953_; 
v_i_boxed_3951_ = lean_unbox_usize(v_i_3948_);
lean_dec(v_i_3948_);
v_stop_boxed_3952_ = lean_unbox_usize(v_stop_3949_);
lean_dec(v_stop_3949_);
v_res_3953_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg(v_tries_3945_, v_snd_3946_, v_as_3947_, v_i_boxed_3951_, v_stop_boxed_3952_, v_b_3950_);
lean_dec_ref(v_as_3947_);
lean_dec_ref(v_tries_3945_);
return v_res_3953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg(lean_object* v_x_3956_, lean_object* v_y_3957_){
_start:
{
lean_object* v_fst_3959_; lean_object* v_buckets_3960_; lean_object* v_tries_3961_; lean_object* v_snd_3962_; lean_object* v_roots_3969_; lean_object* v_roots_3970_; lean_object* v_tries_3971_; lean_object* v_size_3972_; lean_object* v_buckets_3973_; lean_object* v_tries_3974_; lean_object* v_size_3975_; lean_object* v_buckets_3976_; uint8_t v___x_3977_; 
v_roots_3969_ = lean_ctor_get(v_y_3957_, 0);
v_roots_3970_ = lean_ctor_get(v_x_3956_, 0);
v_tries_3971_ = lean_ctor_get(v_y_3957_, 1);
v_size_3972_ = lean_ctor_get(v_roots_3969_, 0);
v_buckets_3973_ = lean_ctor_get(v_roots_3969_, 1);
v_tries_3974_ = lean_ctor_get(v_x_3956_, 1);
v_size_3975_ = lean_ctor_get(v_roots_3970_, 0);
v_buckets_3976_ = lean_ctor_get(v_roots_3970_, 1);
v___x_3977_ = lean_nat_dec_le(v_size_3972_, v_size_3975_);
if (v___x_3977_ == 0)
{
lean_object* v___f_3978_; 
lean_inc_ref(v_buckets_3976_);
lean_inc_ref(v_tries_3974_);
lean_dec_ref(v_x_3956_);
v___f_3978_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___closed__0));
v_fst_3959_ = v_y_3957_;
v_buckets_3960_ = v_buckets_3976_;
v_tries_3961_ = v_tries_3974_;
v_snd_3962_ = v___f_3978_;
goto v___jp_3958_;
}
else
{
lean_object* v___f_3979_; 
lean_inc_ref(v_buckets_3973_);
lean_inc_ref(v_tries_3971_);
lean_dec_ref(v_y_3957_);
v___f_3979_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___closed__1));
v_fst_3959_ = v_x_3956_;
v_buckets_3960_ = v_buckets_3973_;
v_tries_3961_ = v_tries_3971_;
v_snd_3962_ = v___f_3979_;
goto v___jp_3958_;
}
v___jp_3958_:
{
lean_object* v___x_3963_; lean_object* v___x_3964_; uint8_t v___x_3965_; 
v___x_3963_ = lean_unsigned_to_nat(0u);
v___x_3964_ = lean_array_get_size(v_buckets_3960_);
v___x_3965_ = lean_nat_dec_lt(v___x_3963_, v___x_3964_);
if (v___x_3965_ == 0)
{
lean_dec_ref(v_tries_3961_);
lean_dec_ref(v_buckets_3960_);
return v_fst_3959_;
}
else
{
size_t v___x_3966_; size_t v___x_3967_; lean_object* v___x_3968_; 
v___x_3966_ = ((size_t)0ULL);
v___x_3967_ = lean_usize_of_nat(v___x_3964_);
lean_inc_ref(v_snd_3962_);
v___x_3968_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg(v_tries_3961_, v_snd_3962_, v_buckets_3960_, v___x_3966_, v___x_3967_, v_fst_3959_);
lean_dec_ref(v_buckets_3960_);
lean_dec_ref(v_tries_3961_);
return v___x_3968_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append(lean_object* v_00_u03b1_3980_, lean_object* v_x_3981_, lean_object* v_y_3982_){
_start:
{
lean_object* v___x_3983_; 
v___x_3983_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg(v_x_3981_, v_y_3982_);
return v___x_3983_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0(lean_object* v_00_u03b1_3984_, lean_object* v_tries_3985_, lean_object* v_snd_3986_, lean_object* v_x_3987_, lean_object* v_x_3988_){
_start:
{
lean_object* v___x_3989_; 
v___x_3989_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg(v_tries_3985_, v_snd_3986_, v_x_3987_, v_x_3988_);
return v___x_3989_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___boxed(lean_object* v_00_u03b1_3990_, lean_object* v_tries_3991_, lean_object* v_snd_3992_, lean_object* v_x_3993_, lean_object* v_x_3994_){
_start:
{
lean_object* v_res_3995_; 
v_res_3995_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0(v_00_u03b1_3990_, v_tries_3991_, v_snd_3992_, v_x_3993_, v_x_3994_);
lean_dec_ref(v_tries_3991_);
return v_res_3995_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1(lean_object* v_00_u03b1_3996_, lean_object* v_tries_3997_, lean_object* v_snd_3998_, lean_object* v_as_3999_, size_t v_i_4000_, size_t v_stop_4001_, lean_object* v_b_4002_){
_start:
{
lean_object* v___x_4003_; 
v___x_4003_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg(v_tries_3997_, v_snd_3998_, v_as_3999_, v_i_4000_, v_stop_4001_, v_b_4002_);
return v___x_4003_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___boxed(lean_object* v_00_u03b1_4004_, lean_object* v_tries_4005_, lean_object* v_snd_4006_, lean_object* v_as_4007_, lean_object* v_i_4008_, lean_object* v_stop_4009_, lean_object* v_b_4010_){
_start:
{
size_t v_i_boxed_4011_; size_t v_stop_boxed_4012_; lean_object* v_res_4013_; 
v_i_boxed_4011_ = lean_unbox_usize(v_i_4008_);
lean_dec(v_i_4008_);
v_stop_boxed_4012_ = lean_unbox_usize(v_stop_4009_);
lean_dec(v_stop_4009_);
v_res_4013_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1(v_00_u03b1_4004_, v_tries_4005_, v_snd_4006_, v_as_4007_, v_i_boxed_4011_, v_stop_boxed_4012_, v_b_4010_);
lean_dec_ref(v_as_4007_);
lean_dec_ref(v_tries_4005_);
return v_res_4013_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg(){
_start:
{
lean_object* v___x_4016_; 
v___x_4016_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg___closed__0));
return v___x_4016_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg___boxed(lean_object* v___dummy_4017_){
_start:
{
lean_object* v_res_4018_; 
v_res_4018_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg();
return v_res_4018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend(lean_object* v_00_u03b1_4019_){
_start:
{
lean_object* v___x_4020_; 
v___x_4020_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg___closed__0));
return v___x_4020_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(lean_object* v_expr_4021_, lean_object* v_value_4022_, lean_object* v_a_4023_, lean_object* v_a_4024_, lean_object* v_a_4025_, lean_object* v_a_4026_){
_start:
{
lean_object* v_lctx_4028_; lean_object* v_localInstances_4029_; lean_object* v___x_4030_; lean_object* v___y_4031_; uint8_t v___y_4032_; 
v_lctx_4028_ = lean_ctor_get(v_a_4023_, 2);
v_localInstances_4029_ = lean_ctor_get(v_a_4023_, 3);
lean_inc_ref(v_localInstances_4029_);
lean_inc_ref(v_lctx_4028_);
v___x_4030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4030_, 0, v_lctx_4028_);
lean_ctor_set(v___x_4030_, 1, v_localInstances_4029_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_rootKey(v_expr_4021_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_);
v___y_4031_ = _res.v0;
v___y_4032_ = _res.v1;
}
if (v___y_4032_ == 0)
{
lean_object* v_fst_4033_; lean_object* v_snd_4034_; lean_object* v___x_4036_; uint8_t v_isShared_4037_; uint8_t v_isSharedCheck_4044_; 
v_fst_4033_ = lean_ctor_get(v___y_4031_, 0);
v_snd_4034_ = lean_ctor_get(v___y_4031_, 1);
v_isSharedCheck_4044_ = !lean_is_exclusive(v___y_4031_);
if (v_isSharedCheck_4044_ == 0)
{
v___x_4036_ = v___y_4031_;
v_isShared_4037_ = v_isSharedCheck_4044_;
goto v_resetjp_4035_;
}
else
{
lean_inc(v_snd_4034_);
lean_inc(v_fst_4033_);
lean_dec(v___y_4031_);
v___x_4036_ = lean_box(0);
v_isShared_4037_ = v_isSharedCheck_4044_;
goto v_resetjp_4035_;
}
v_resetjp_4035_:
{
lean_object* v___x_4039_; 
if (v_isShared_4037_ == 0)
{
lean_ctor_set(v___x_4036_, 1, v_value_4022_);
lean_ctor_set(v___x_4036_, 0, v___x_4030_);
v___x_4039_ = v___x_4036_;
goto v_reusejp_4038_;
}
else
{
lean_object* v_reuseFailAlloc_4043_; 
v_reuseFailAlloc_4043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4043_, 0, v___x_4030_);
lean_ctor_set(v_reuseFailAlloc_4043_, 1, v_value_4022_);
v___x_4039_ = v_reuseFailAlloc_4043_;
goto v_reusejp_4038_;
}
v_reusejp_4038_:
{
lean_object* v___x_4040_; lean_object* v___x_4041_; uint8_t v_tag_4042_; 
v___x_4040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4040_, 0, v_snd_4034_);
lean_ctor_set(v___x_4040_, 1, v___x_4039_);
v___x_4041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4041_, 0, v_fst_4033_);
lean_ctor_set(v___x_4041_, 1, v___x_4040_);
v_tag_4042_ = 0;
struct lean_results_1 _res = {v___x_4041_, v_tag_4042_};
return _res;
}
}
}
else
{
uint8_t v_tag_4045_; 
lean_dec_ref_known(v___x_4030_, 2);
lean_dec(v_value_4022_);
v_tag_4045_ = 1;
struct lean_results_1 _res = {v___y_4031_, v_tag_4045_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg___boxed(lean_object* v_expr_4046_, lean_object* v_value_4047_, lean_object* v_a_4048_, lean_object* v_a_4049_, lean_object* v_a_4050_, lean_object* v_a_4051_, lean_object* v_a_4052_){
_start:
{
lean_object* v_res_4053_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(v_expr_4046_, v_value_4047_, v_a_4048_, v_a_4049_, v_a_4050_, v_a_4051_);
v_res_4053_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4053_, 0, _res.v0);
}
lean_dec(v_a_4051_);
lean_dec_ref(v_a_4050_);
lean_dec(v_a_4049_);
lean_dec_ref(v_a_4048_);
return v_res_4053_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr(lean_object* v_00_u03b1_4054_, lean_object* v_expr_4055_, lean_object* v_value_4056_, lean_object* v_a_4057_, lean_object* v_a_4058_, lean_object* v_a_4059_, lean_object* v_a_4060_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(v_expr_4055_, v_value_4056_, v_a_4057_, v_a_4058_, v_a_4059_, v_a_4060_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___boxed(lean_object* v_00_u03b1_4064_, lean_object* v_expr_4065_, lean_object* v_value_4066_, lean_object* v_a_4067_, lean_object* v_a_4068_, lean_object* v_a_4069_, lean_object* v_a_4070_, lean_object* v_a_4071_){
_start:
{
lean_object* v_res_4072_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr(v_00_u03b1_4064_, v_expr_4065_, v_value_4066_, v_a_4067_, v_a_4068_, v_a_4069_, v_a_4070_);
v_res_4072_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4072_, 0, _res.v0);
}
lean_dec(v_a_4070_);
lean_dec_ref(v_a_4069_);
lean_dec(v_a_4068_);
lean_dec_ref(v_a_4067_);
return v_res_4072_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg(lean_object* v_e_4073_, lean_object* v_idx_4074_, lean_object* v_value_4075_, lean_object* v_a_4076_, lean_object* v_a_4077_, lean_object* v_a_4078_, lean_object* v_a_4079_){
_start:
{
lean_object* v_entry_4081_; lean_object* v___x_4083_; uint8_t v_isShared_4084_; uint8_t v_isSharedCheck_4114_; 
v_entry_4081_ = lean_ctor_get(v_e_4073_, 1);
v_isSharedCheck_4114_ = !lean_is_exclusive(v_e_4073_);
if (v_isSharedCheck_4114_ == 0)
{
lean_object* v_unused_4115_; 
v_unused_4115_ = lean_ctor_get(v_e_4073_, 0);
lean_dec(v_unused_4115_);
v___x_4083_ = v_e_4073_;
v_isShared_4084_ = v_isSharedCheck_4114_;
goto v_resetjp_4082_;
}
else
{
lean_inc(v_entry_4081_);
lean_dec(v_e_4073_);
v___x_4083_ = lean_box(0);
v_isShared_4084_ = v_isSharedCheck_4114_;
goto v_resetjp_4082_;
}
v_resetjp_4082_:
{
lean_object* v_snd_4085_; lean_object* v_fst_4086_; lean_object* v_fst_4087_; lean_object* v___x_4089_; uint8_t v_isShared_4090_; uint8_t v_isSharedCheck_4112_; 
v_snd_4085_ = lean_ctor_get(v_entry_4081_, 1);
lean_inc(v_snd_4085_);
v_fst_4086_ = lean_ctor_get(v_entry_4081_, 0);
lean_inc(v_fst_4086_);
lean_dec_ref(v_entry_4081_);
v_fst_4087_ = lean_ctor_get(v_snd_4085_, 0);
v_isSharedCheck_4112_ = !lean_is_exclusive(v_snd_4085_);
if (v_isSharedCheck_4112_ == 0)
{
lean_object* v_unused_4113_; 
v_unused_4113_ = lean_ctor_get(v_snd_4085_, 1);
lean_dec(v_unused_4113_);
v___x_4089_ = v_snd_4085_;
v_isShared_4090_ = v_isSharedCheck_4112_;
goto v_resetjp_4088_;
}
else
{
lean_inc(v_fst_4087_);
lean_dec(v_snd_4085_);
v___x_4089_ = lean_box(0);
v_isShared_4090_ = v_isSharedCheck_4112_;
goto v_resetjp_4088_;
}
v_resetjp_4088_:
{
lean_object* v___x_4091_; lean_object* v___x_4092_; lean_object* v___y_4093_; uint8_t v___y_4094_; 
v___x_4091_ = l_Lean_instInhabitedExpr;
v___x_4092_ = lean_array_get(v___x_4091_, v_fst_4086_, v_idx_4074_);
lean_dec(v_fst_4086_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_rootKey(v___x_4092_, v_a_4076_, v_a_4077_, v_a_4078_, v_a_4079_);
v___y_4093_ = _res.v0;
v___y_4094_ = _res.v1;
}
if (v___y_4094_ == 0)
{
lean_object* v_fst_4095_; lean_object* v_snd_4096_; lean_object* v___x_4098_; uint8_t v_isShared_4099_; uint8_t v_isSharedCheck_4110_; 
v_fst_4095_ = lean_ctor_get(v___y_4093_, 0);
v_snd_4096_ = lean_ctor_get(v___y_4093_, 1);
v_isSharedCheck_4110_ = !lean_is_exclusive(v___y_4093_);
if (v_isSharedCheck_4110_ == 0)
{
v___x_4098_ = v___y_4093_;
v_isShared_4099_ = v_isSharedCheck_4110_;
goto v_resetjp_4097_;
}
else
{
lean_inc(v_snd_4096_);
lean_inc(v_fst_4095_);
lean_dec(v___y_4093_);
v___x_4098_ = lean_box(0);
v_isShared_4099_ = v_isSharedCheck_4110_;
goto v_resetjp_4097_;
}
v_resetjp_4097_:
{
lean_object* v___x_4101_; 
if (v_isShared_4099_ == 0)
{
lean_ctor_set(v___x_4098_, 1, v_value_4075_);
lean_ctor_set(v___x_4098_, 0, v_fst_4087_);
v___x_4101_ = v___x_4098_;
goto v_reusejp_4100_;
}
else
{
lean_object* v_reuseFailAlloc_4109_; 
v_reuseFailAlloc_4109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4109_, 0, v_fst_4087_);
lean_ctor_set(v_reuseFailAlloc_4109_, 1, v_value_4075_);
v___x_4101_ = v_reuseFailAlloc_4109_;
goto v_reusejp_4100_;
}
v_reusejp_4100_:
{
lean_object* v___x_4103_; 
if (v_isShared_4090_ == 0)
{
lean_ctor_set(v___x_4089_, 1, v___x_4101_);
lean_ctor_set(v___x_4089_, 0, v_snd_4096_);
v___x_4103_ = v___x_4089_;
goto v_reusejp_4102_;
}
else
{
lean_object* v_reuseFailAlloc_4108_; 
v_reuseFailAlloc_4108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4108_, 0, v_snd_4096_);
lean_ctor_set(v_reuseFailAlloc_4108_, 1, v___x_4101_);
v___x_4103_ = v_reuseFailAlloc_4108_;
goto v_reusejp_4102_;
}
v_reusejp_4102_:
{
lean_object* v___x_4105_; 
if (v_isShared_4084_ == 0)
{
lean_ctor_set(v___x_4083_, 1, v___x_4103_);
lean_ctor_set(v___x_4083_, 0, v_fst_4095_);
v___x_4105_ = v___x_4083_;
goto v_reusejp_4104_;
}
else
{
lean_object* v_reuseFailAlloc_4107_; 
v_reuseFailAlloc_4107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4107_, 0, v_fst_4095_);
lean_ctor_set(v_reuseFailAlloc_4107_, 1, v___x_4103_);
v___x_4105_ = v_reuseFailAlloc_4107_;
goto v_reusejp_4104_;
}
v_reusejp_4104_:
{
uint8_t v_tag_4106_; 
v_tag_4106_ = 0;
struct lean_results_1 _res = {v___x_4105_, v_tag_4106_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_4111_; 
lean_del_object(v___x_4089_);
lean_dec(v_fst_4087_);
lean_del_object(v___x_4083_);
lean_dec(v_value_4075_);
v_tag_4111_ = 1;
struct lean_results_1 _res = {v___y_4093_, v_tag_4111_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg___boxed(lean_object* v_e_4116_, lean_object* v_idx_4117_, lean_object* v_value_4118_, lean_object* v_a_4119_, lean_object* v_a_4120_, lean_object* v_a_4121_, lean_object* v_a_4122_, lean_object* v_a_4123_){
_start:
{
lean_object* v_res_4124_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg(v_e_4116_, v_idx_4117_, v_value_4118_, v_a_4119_, v_a_4120_, v_a_4121_, v_a_4122_);
v_res_4124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4124_, 0, _res.v0);
}
lean_dec(v_a_4122_);
lean_dec_ref(v_a_4121_);
lean_dec(v_a_4120_);
lean_dec_ref(v_a_4119_);
lean_dec(v_idx_4117_);
return v_res_4124_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry(lean_object* v_00_u03b1_4125_, lean_object* v_e_4126_, lean_object* v_idx_4127_, lean_object* v_value_4128_, lean_object* v_a_4129_, lean_object* v_a_4130_, lean_object* v_a_4131_, lean_object* v_a_4132_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg(v_e_4126_, v_idx_4127_, v_value_4128_, v_a_4129_, v_a_4130_, v_a_4131_, v_a_4132_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___boxed(lean_object* v_00_u03b1_4136_, lean_object* v_e_4137_, lean_object* v_idx_4138_, lean_object* v_value_4139_, lean_object* v_a_4140_, lean_object* v_a_4141_, lean_object* v_a_4142_, lean_object* v_a_4143_, lean_object* v_a_4144_){
_start:
{
lean_object* v_res_4145_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry(v_00_u03b1_4136_, v_e_4137_, v_idx_4138_, v_value_4139_, v_a_4140_, v_a_4141_, v_a_4142_, v_a_4143_);
v_res_4145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4145_, 0, _res.v0);
}
lean_dec(v_a_4143_);
lean_dec_ref(v_a_4142_);
lean_dec(v_a_4141_);
lean_dec_ref(v_a_4140_);
lean_dec(v_idx_4138_);
return v_res_4145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_ImportData_new(){
_start:
{
lean_object* v___x_4149_; lean_object* v___x_4150_; 
v___x_4149_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_ImportData_new___closed__0));
v___x_4150_ = lean_st_mk_ref(v___x_4149_);
return v___x_4150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_ImportData_new___boxed(lean_object* v_a_4151_){
_start:
{
lean_object* v_res_4152_; 
v_res_4152_ = l_Lean_Meta_LazyDiscrTree_ImportData_new();
return v_res_4152_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_4153_; 
v___x_4153_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_4153_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_4154_; lean_object* v___x_4155_; 
v___x_4154_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0);
v___x_4155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4155_, 0, v___x_4154_);
return v___x_4155_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg(){
_start:
{
lean_object* v___x_4157_; 
v___x_4157_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__1);
return v___x_4157_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___boxed(lean_object* v___dummy_4158_){
_start:
{
lean_object* v_res_4159_; 
v_res_4159_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg();
return v_res_4159_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0(void){
_start:
{
lean_object* v___x_4160_; 
v___x_4160_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg();
return v___x_4160_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1(lean_object* v_00_u03b2_4161_){
_start:
{
lean_object* v___x_4162_; 
v___x_4162_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0);
return v___x_4162_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4163_; lean_object* v___x_4164_; 
v___x_4163_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0);
v___x_4164_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4164_, 0, v___x_4163_);
return v___x_4164_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg(){
_start:
{
lean_object* v___x_4166_; 
v___x_4166_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___closed__0);
return v___x_4166_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___boxed(lean_object* v___dummy_4167_){
_start:
{
lean_object* v_res_4168_; 
v_res_4168_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg();
return v_res_4168_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0(void){
_start:
{
lean_object* v___x_4169_; lean_object* v___x_4170_; 
v___x_4169_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0);
v___x_4170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4170_, 0, v___x_4169_);
return v___x_4170_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__1(void){
_start:
{
lean_object* v___x_4171_; lean_object* v___x_4172_; 
v___x_4171_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0);
v___x_4172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4172_, 0, v___x_4171_);
lean_ctor_set(v___x_4172_, 1, v___x_4171_);
return v___x_4172_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2(void){
_start:
{
lean_object* v___x_4173_; 
v___x_4173_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg();
return v___x_4173_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__3(void){
_start:
{
lean_object* v___x_4174_; lean_object* v___x_4175_; 
v___x_4174_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0);
v___x_4175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4175_, 0, v___x_4174_);
lean_ctor_set(v___x_4175_, 1, v___x_4174_);
return v___x_4175_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__4(void){
_start:
{
lean_object* v___x_4176_; lean_object* v___x_4177_; lean_object* v___x_4178_; 
v___x_4176_ = lean_unsigned_to_nat(0u);
v___x_4177_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0);
v___x_4178_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4178_, 0, v___x_4177_);
lean_ctor_set(v___x_4178_, 1, v___x_4177_);
lean_ctor_set(v___x_4178_, 2, v___x_4176_);
return v___x_4178_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__5(void){
_start:
{
lean_object* v___x_4179_; lean_object* v___x_4180_; 
v___x_4179_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0);
v___x_4180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4180_, 0, v___x_4179_);
lean_ctor_set(v___x_4180_, 1, v___x_4179_);
return v___x_4180_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__6(void){
_start:
{
lean_object* v___x_4181_; lean_object* v___x_4182_; lean_object* v___x_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; lean_object* v___x_4186_; lean_object* v___x_4187_; 
v___x_4181_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0);
v___x_4182_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__5, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__5_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__5);
v___x_4183_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__4, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__4_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__4);
v___x_4184_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__3, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__3);
v___x_4185_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0);
v___x_4186_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2);
v___x_4187_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_4187_, 0, v___x_4186_);
lean_ctor_set(v___x_4187_, 1, v___x_4185_);
lean_ctor_set(v___x_4187_, 2, v___x_4184_);
lean_ctor_set(v___x_4187_, 3, v___x_4185_);
lean_ctor_set(v___x_4187_, 4, v___x_4185_);
lean_ctor_set(v___x_4187_, 5, v___x_4185_);
lean_ctor_set(v___x_4187_, 6, v___x_4183_);
lean_ctor_set(v___x_4187_, 7, v___x_4182_);
lean_ctor_set(v___x_4187_, 8, v___x_4181_);
return v___x_4187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Cache_empty(lean_object* v_ngen_4188_){
_start:
{
lean_object* v___x_4189_; lean_object* v___x_4190_; lean_object* v___x_4191_; 
v___x_4189_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__1, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__1);
v___x_4190_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__6, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__6_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__6);
v___x_4191_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4191_, 0, v_ngen_4188_);
lean_ctor_set(v___x_4191_, 1, v___x_4189_);
lean_ctor_set(v___x_4191_, 2, v___x_4190_);
return v___x_4191_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0(lean_object* v_00_u03b2_4192_){
_start:
{
lean_object* v___x_4193_; 
v___x_4193_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2);
return v___x_4193_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0___redArg(){
_start:
{
lean_object* v___x_4195_; 
v___x_4195_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2);
return v___x_4195_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0___redArg___boxed(lean_object* v___dummy_4196_){
_start:
{
lean_object* v_res_4197_; 
v_res_4197_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0___redArg();
return v_res_4197_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0(lean_object* v_00_u03b2_4198_){
_start:
{
lean_object* v___x_4199_; 
v___x_4199_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2);
return v___x_4199_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_isAccessiblePrivateName(lean_object* v_env_4200_, lean_object* v_declName_4201_){
_start:
{
uint8_t v___x_4202_; 
v___x_4202_ = l_Lean_isPrivateName(v_declName_4201_);
if (v___x_4202_ == 0)
{
return v___x_4202_;
}
else
{
lean_object* v___x_4203_; 
v___x_4203_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_4200_, v_declName_4201_);
if (!lean_is_scalar(v___x_4203_))
{
lean_object* v_val_4204_; lean_object* v___x_4205_; uint8_t v_isModule_4206_; lean_object* v_modules_4207_; uint8_t v___x_4208_; 
v_val_4204_ = lean_ctor_get(v___x_4203_, 0);
lean_inc(v_val_4204_);
lean_dec_ref_known(v___x_4203_, 1);
v___x_4205_ = l_Lean_Environment_header(v_env_4200_);
v_isModule_4206_ = lean_ctor_get_uint8(v___x_4205_, sizeof(void*)*8 + 4);
v_modules_4207_ = lean_ctor_get(v___x_4205_, 3);
lean_inc_ref(v_modules_4207_);
lean_dec_ref(v___x_4205_);
v___x_4208_ = 0;
if (v_isModule_4206_ == 0)
{
lean_dec_ref(v_modules_4207_);
lean_dec(v_val_4204_);
return v___x_4208_;
}
else
{
lean_object* v___x_4209_; uint8_t v___x_4210_; 
v___x_4209_ = lean_array_get_size(v_modules_4207_);
v___x_4210_ = lean_nat_dec_lt(v_val_4204_, v___x_4209_);
if (v___x_4210_ == 0)
{
lean_dec_ref(v_modules_4207_);
lean_dec(v_val_4204_);
return v___x_4208_;
}
else
{
lean_object* v___x_4211_; lean_object* v_toImport_4212_; uint8_t v_importAll_4213_; 
v___x_4211_ = lean_array_fget(v_modules_4207_, v_val_4204_);
lean_dec(v_val_4204_);
lean_dec_ref(v_modules_4207_);
v_toImport_4212_ = lean_ctor_get(v___x_4211_, 0);
lean_inc_ref(v_toImport_4212_);
lean_dec(v___x_4211_);
v_importAll_4213_ = lean_ctor_get_uint8(v_toImport_4212_, sizeof(void*)*1);
lean_dec_ref(v_toImport_4212_);
return v_importAll_4213_;
}
}
}
else
{
return v___x_4202_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_isAccessiblePrivateName___boxed(lean_object* v_env_4214_, lean_object* v_declName_4215_){
_start:
{
uint8_t v_res_4216_; lean_object* v_r_4217_; 
v_res_4216_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_isAccessiblePrivateName(v_env_4214_, v_declName_4215_);
lean_dec(v_declName_4215_);
lean_dec_ref(v_env_4214_);
v_r_4217_ = lean_box(v_res_4216_);
return v_r_4217_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_LazyDiscrTree_blacklistInsertion(lean_object* v_env_4223_, lean_object* v_declName_4224_){
_start:
{
uint8_t v___x_4225_; 
lean_inc(v_declName_4224_);
v___x_4225_ = l_Lean_Meta_allowCompletion(v_env_4223_, v_declName_4224_);
if (v___x_4225_ == 0)
{
uint8_t v___x_4226_; 
lean_dec(v_declName_4224_);
v___x_4226_ = 1;
return v___x_4226_;
}
else
{
lean_object* v___x_4227_; uint8_t v___x_4228_; 
v___x_4227_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__1));
v___x_4228_ = lean_name_eq(v_declName_4224_, v___x_4227_);
if (v___x_4228_ == 0)
{
uint8_t v___x_4237_; 
lean_inc(v_declName_4224_);
v___x_4237_ = l_Lean_Name_isInternalDetail(v_declName_4224_);
if (v___x_4237_ == 0)
{
goto v___jp_4233_;
}
else
{
uint8_t v___x_4238_; 
v___x_4238_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_isAccessiblePrivateName(v_env_4223_, v_declName_4224_);
if (v___x_4238_ == 0)
{
lean_dec(v_declName_4224_);
return v___x_4237_;
}
else
{
goto v___jp_4233_;
}
}
}
else
{
lean_dec(v_declName_4224_);
return v___x_4228_;
}
v___jp_4229_:
{
if (lean_obj_tag(v_declName_4224_) == 1)
{
lean_object* v_str_4230_; lean_object* v___x_4231_; uint8_t v___x_4232_; 
v_str_4230_ = lean_ctor_get(v_declName_4224_, 1);
lean_inc_ref(v_str_4230_);
lean_dec_ref_known(v_declName_4224_, 2);
v___x_4231_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__2));
v___x_4232_ = lean_string_dec_eq(v_str_4230_, v___x_4231_);
lean_dec_ref(v_str_4230_);
return v___x_4232_;
}
else
{
lean_dec(v_declName_4224_);
return v___x_4228_;
}
}
v___jp_4233_:
{
if (lean_obj_tag(v_declName_4224_) == 1)
{
lean_object* v_str_4234_; lean_object* v___x_4235_; uint8_t v___x_4236_; 
v_str_4234_ = lean_ctor_get(v_declName_4224_, 1);
v___x_4235_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__3));
v___x_4236_ = lean_string_dec_eq(v_str_4234_, v___x_4235_);
if (v___x_4236_ == 0)
{
goto v___jp_4229_;
}
else
{
lean_dec_ref_known(v_declName_4224_, 2);
return v___x_4236_;
}
}
else
{
goto v___jp_4229_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_blacklistInsertion___boxed(lean_object* v_env_4239_, lean_object* v_declName_4240_){
_start:
{
uint8_t v_res_4241_; lean_object* v_r_4242_; 
v_res_4241_ = l_Lean_Meta_LazyDiscrTree_blacklistInsertion(v_env_4239_, v_declName_4240_);
lean_dec_ref(v_env_4239_);
v_r_4242_ = lean_box(v_res_4241_);
return v_r_4242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__0(lean_object* v_opts_4243_, lean_object* v_opt_4244_){
_start:
{
lean_object* v_name_4245_; lean_object* v_defValue_4246_; lean_object* v_map_4247_; lean_object* v___x_4248_; 
v_name_4245_ = lean_ctor_get(v_opt_4244_, 0);
v_defValue_4246_ = lean_ctor_get(v_opt_4244_, 1);
v_map_4247_ = lean_ctor_get(v_opts_4243_, 0);
v___x_4248_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4247_, v_name_4245_);
if (!lean_is_scalar(v___x_4248_))
{
lean_object* v_val_4249_; 
v_val_4249_ = lean_ctor_get(v___x_4248_, 0);
lean_inc(v_val_4249_);
lean_dec_ref_known(v___x_4248_, 1);
if (lean_obj_tag(v_val_4249_) == 3)
{
lean_object* v_v_4250_; 
v_v_4250_ = lean_ctor_get(v_val_4249_, 0);
lean_inc(v_v_4250_);
lean_dec_ref_known(v_val_4249_, 1);
return v_v_4250_;
}
else
{
lean_dec(v_val_4249_);
lean_inc(v_defValue_4246_);
return v_defValue_4246_;
}
}
else
{
lean_inc(v_defValue_4246_);
return v_defValue_4246_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__0___boxed(lean_object* v_opts_4251_, lean_object* v_opt_4252_){
_start:
{
lean_object* v_res_4253_; 
v_res_4253_ = l_Lean_Option_get___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__0(v_opts_4251_, v_opt_4252_);
lean_dec_ref(v_opt_4252_);
lean_dec_ref(v_opts_4251_);
return v_res_4253_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg(lean_object* v_as_4254_, size_t v_i_4255_, size_t v_stop_4256_, lean_object* v_b_4257_){
_start:
{
uint8_t v___x_4258_; 
v___x_4258_ = lean_usize_dec_eq(v_i_4255_, v_stop_4256_);
if (v___x_4258_ == 0)
{
lean_object* v___x_4259_; lean_object* v_key_4260_; lean_object* v_entry_4261_; lean_object* v___x_4262_; size_t v___x_4263_; size_t v___x_4264_; 
v___x_4259_ = lean_array_uget_borrowed(v_as_4254_, v_i_4255_);
v_key_4260_ = lean_ctor_get(v___x_4259_, 0);
v_entry_4261_ = lean_ctor_get(v___x_4259_, 1);
lean_inc_ref(v_entry_4261_);
lean_inc(v_key_4260_);
v___x_4262_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg(v_b_4257_, v_key_4260_, v_entry_4261_);
v___x_4263_ = ((size_t)1ULL);
v___x_4264_ = lean_usize_add(v_i_4255_, v___x_4263_);
v_i_4255_ = v___x_4264_;
v_b_4257_ = v___x_4262_;
goto _start;
}
else
{
return v_b_4257_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg___boxed(lean_object* v_as_4266_, lean_object* v_i_4267_, lean_object* v_stop_4268_, lean_object* v_b_4269_){
_start:
{
size_t v_i_boxed_4270_; size_t v_stop_boxed_4271_; lean_object* v_res_4272_; 
v_i_boxed_4270_ = lean_unbox_usize(v_i_4267_);
lean_dec(v_i_4267_);
v_stop_boxed_4271_ = lean_unbox_usize(v_stop_4268_);
lean_dec(v_stop_4268_);
v_res_4272_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg(v_as_4266_, v_i_boxed_4270_, v_stop_boxed_4271_, v_b_4269_);
lean_dec_ref(v_as_4266_);
return v_res_4272_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0(void){
_start:
{
lean_object* v___x_4273_; lean_object* v___x_4274_; 
v___x_4273_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0);
v___x_4274_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4274_, 0, v___x_4273_);
return v___x_4274_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1(void){
_start:
{
lean_object* v___x_4275_; lean_object* v___x_4276_; lean_object* v___x_4277_; 
v___x_4275_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_4276_ = lean_unsigned_to_nat(0u);
v___x_4277_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_4277_, 0, v___x_4276_);
lean_ctor_set(v___x_4277_, 1, v___x_4276_);
lean_ctor_set(v___x_4277_, 2, v___x_4276_);
lean_ctor_set(v___x_4277_, 3, v___x_4276_);
lean_ctor_set(v___x_4277_, 4, v___x_4275_);
lean_ctor_set(v___x_4277_, 5, v___x_4275_);
lean_ctor_set(v___x_4277_, 6, v___x_4275_);
lean_ctor_set(v___x_4277_, 7, v___x_4275_);
lean_ctor_set(v___x_4277_, 8, v___x_4275_);
lean_ctor_set(v___x_4277_, 9, v___x_4275_);
lean_ctor_set(v___x_4277_, 10, v___x_4275_);
return v___x_4277_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__2(void){
_start:
{
lean_object* v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; 
v___x_4278_ = lean_unsigned_to_nat(32u);
v___x_4279_ = lean_mk_empty_array_with_capacity(v___x_4278_);
v___x_4280_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4280_, 0, v___x_4279_);
return v___x_4280_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3(void){
_start:
{
size_t v___x_4281_; lean_object* v___x_4282_; lean_object* v___x_4283_; lean_object* v___x_4284_; lean_object* v___x_4285_; lean_object* v___x_4286_; 
v___x_4281_ = ((size_t)5ULL);
v___x_4282_ = lean_unsigned_to_nat(0u);
v___x_4283_ = lean_unsigned_to_nat(32u);
v___x_4284_ = lean_mk_empty_array_with_capacity(v___x_4283_);
v___x_4285_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__2);
v___x_4286_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_4286_, 0, v___x_4285_);
lean_ctor_set(v___x_4286_, 1, v___x_4284_);
lean_ctor_set(v___x_4286_, 2, v___x_4282_);
lean_ctor_set(v___x_4286_, 3, v___x_4282_);
lean_ctor_set_usize(v___x_4286_, 4, v___x_4281_);
return v___x_4286_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__4(void){
_start:
{
lean_object* v___x_4287_; lean_object* v___x_4288_; 
v___x_4287_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_4288_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4288_, 0, v___x_4287_);
lean_ctor_set(v___x_4288_, 1, v___x_4287_);
lean_ctor_set(v___x_4288_, 2, v___x_4287_);
lean_ctor_set(v___x_4288_, 3, v___x_4287_);
lean_ctor_set(v___x_4288_, 4, v___x_4287_);
return v___x_4288_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__5(void){
_start:
{
lean_object* v___x_4289_; lean_object* v___x_4290_; lean_object* v___x_4291_; lean_object* v___x_4292_; 
v___x_4289_ = lean_box(1);
v___x_4290_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3);
v___x_4291_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_4292_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4292_, 0, v___x_4291_);
lean_ctor_set(v___x_4292_, 1, v___x_4290_);
lean_ctor_set(v___x_4292_, 2, v___x_4289_);
return v___x_4292_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__7(void){
_start:
{
lean_object* v___x_4295_; lean_object* v___x_4296_; lean_object* v___x_4297_; 
v___x_4295_ = lean_unsigned_to_nat(1u);
v___x_4296_ = l_Lean_firstFrontendMacroScope;
v___x_4297_ = lean_nat_add(v___x_4296_, v___x_4295_);
return v___x_4297_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__9(void){
_start:
{
lean_object* v___x_4302_; uint64_t v___x_4303_; lean_object* v___x_4304_; 
v___x_4302_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3);
v___x_4303_ = 0ULL;
v___x_4304_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4304_, 0, v___x_4302_);
lean_ctor_set_uint64(v___x_4304_, sizeof(void*)*1, v___x_4303_);
return v___x_4304_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__10(void){
_start:
{
lean_object* v___x_4305_; lean_object* v___x_4306_; lean_object* v___x_4307_; lean_object* v___x_4308_; 
v___x_4305_ = lean_unsigned_to_nat(0u);
v___x_4306_ = l_Lean_Options_empty;
v___x_4307_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__6));
v___x_4308_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_4308_, 0, v___x_4307_);
lean_ctor_set(v___x_4308_, 1, v___x_4306_);
lean_ctor_set(v___x_4308_, 2, v___x_4307_);
lean_ctor_set(v___x_4308_, 3, v___x_4305_);
lean_ctor_set(v___x_4308_, 4, v___x_4305_);
lean_ctor_set(v___x_4308_, 5, v___x_4305_);
lean_ctor_set(v___x_4308_, 6, v___x_4307_);
lean_ctor_set(v___x_4308_, 7, v___x_4307_);
return v___x_4308_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__11(void){
_start:
{
lean_object* v___x_4309_; lean_object* v___x_4310_; lean_object* v___x_4311_; 
v___x_4309_ = l_Lean_NameSet_empty;
v___x_4310_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3);
v___x_4311_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4311_, 0, v___x_4310_);
lean_ctor_set(v___x_4311_, 1, v___x_4310_);
lean_ctor_set(v___x_4311_, 2, v___x_4309_);
return v___x_4311_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__12(void){
_start:
{
lean_object* v___x_4312_; lean_object* v___x_4313_; uint8_t v___x_4314_; lean_object* v___x_4315_; 
v___x_4312_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3);
v___x_4313_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_4314_ = 1;
v___x_4315_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_4315_, 0, v___x_4313_);
lean_ctor_set(v___x_4315_, 1, v___x_4313_);
lean_ctor_set(v___x_4315_, 2, v___x_4312_);
lean_ctor_set_uint8(v___x_4315_, sizeof(void*)*3, v___x_4314_);
return v___x_4315_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__13(void){
_start:
{
lean_object* v___x_4316_; lean_object* v___x_4317_; 
v___x_4316_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_4317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4317_, 0, v___x_4316_);
lean_ctor_set(v___x_4317_, 1, v___x_4316_);
return v___x_4317_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg(lean_object* v_cctx_4318_, lean_object* v_env_4319_, lean_object* v_modName_4320_, lean_object* v_d_4321_, lean_object* v_cacheRef_4322_, lean_object* v_tree_4323_, lean_object* v_act_4324_, lean_object* v_c_4325_){
_start:
{
uint8_t v___x_4327_; 
lean_inc_ref(v_c_4325_);
v___x_4327_ = l_Lean_AsyncConstantInfo_isUnsafe(v_c_4325_);
if (v___x_4327_ == 0)
{
lean_object* v_name_4328_; uint8_t v___x_4329_; 
v_name_4328_ = lean_ctor_get(v_c_4325_, 0);
lean_inc_n(v_name_4328_, 2);
v___x_4329_ = l_Lean_Meta_LazyDiscrTree_blacklistInsertion(v_env_4319_, v_name_4328_);
if (v___x_4329_ == 0)
{
lean_object* v___x_4330_; uint8_t v___x_4331_; lean_object* v___x_4332_; lean_object* v_ngen_4333_; lean_object* v_core_4334_; lean_object* v_meta_4335_; lean_object* v___x_4337_; uint8_t v_isShared_4338_; uint8_t v_isSharedCheck_4461_; 
v___x_4330_ = lean_box(1);
v___x_4331_ = 1;
v___x_4332_ = lean_st_ref_get(v_cacheRef_4322_);
v_ngen_4333_ = lean_ctor_get(v___x_4332_, 0);
v_core_4334_ = lean_ctor_get(v___x_4332_, 1);
v_meta_4335_ = lean_ctor_get(v___x_4332_, 2);
v_isSharedCheck_4461_ = !lean_is_exclusive(v___x_4332_);
if (v_isSharedCheck_4461_ == 0)
{
v___x_4337_ = v___x_4332_;
v_isShared_4338_ = v_isSharedCheck_4461_;
goto v_resetjp_4336_;
}
else
{
lean_inc(v_meta_4335_);
lean_inc(v_core_4334_);
lean_inc(v_ngen_4333_);
lean_dec(v___x_4332_);
v___x_4337_ = lean_box(0);
v_isShared_4338_ = v_isSharedCheck_4461_;
goto v_resetjp_4336_;
}
v_resetjp_4336_:
{
lean_object* v___x_4339_; lean_object* v___x_4340_; lean_object* v___x_4341_; lean_object* v___x_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; uint8_t v___x_4346_; uint8_t v___x_4347_; uint8_t v___x_4348_; lean_object* v___x_4349_; lean_object* v___x_4350_; lean_object* v___x_4351_; lean_object* v___x_4352_; lean_object* v___x_4353_; lean_object* v___x_4354_; lean_object* v___x_4355_; lean_object* v___x_4356_; lean_object* v___x_4357_; lean_object* v___x_4358_; lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; lean_object* v___x_4362_; lean_object* v___y_4364_; uint16_t v___y_4365_; lean_object* v_fileName_4366_; lean_object* v_fileMap_4367_; lean_object* v_currNamespace_4368_; lean_object* v_openDecls_4369_; lean_object* v_initHeartbeats_4370_; lean_object* v_maxHeartbeats_4371_; lean_object* v_quotContext_4372_; lean_object* v_currMacroScope_4373_; lean_object* v_cancelTk_x3f_4374_; lean_object* v_inheritedTraceOptions_4375_; lean_object* v_currRecDepth_4376_; lean_object* v_ref_4377_; uint8_t v_suppressElabErrors_4378_; uint8_t v_checkDeprecated_4379_; uint8_t v_isRecordingDeps_4380_; lean_object* v___x_4407_; lean_object* v___x_4408_; lean_object* v_toCold_4409_; lean_object* v_currRecDepth_4410_; lean_object* v_ref_4411_; uint8_t v_suppressElabErrors_4412_; uint8_t v_checkDeprecated_4413_; uint8_t v_isRecordingDeps_4414_; lean_object* v_fileName_4415_; lean_object* v_fileMap_4416_; lean_object* v_options_4417_; lean_object* v_currNamespace_4418_; lean_object* v_openDecls_4419_; lean_object* v_initHeartbeats_4420_; lean_object* v_maxHeartbeats_4421_; lean_object* v_quotContext_4422_; lean_object* v_currMacroScope_4423_; lean_object* v_cancelTk_x3f_4424_; lean_object* v___y_4426_; uint16_t v___y_4427_; uint8_t v___y_4428_; lean_object* v___y_4451_; 
v___x_4339_ = lean_unsigned_to_nat(0u);
v___x_4340_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1);
v___x_4341_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3);
v___x_4342_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__4, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__4_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__4);
v___x_4343_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4343_, 0, v___x_4340_);
lean_ctor_set(v___x_4343_, 1, v_meta_4335_);
lean_ctor_set(v___x_4343_, 2, v___x_4330_);
lean_ctor_set(v___x_4343_, 3, v___x_4341_);
lean_ctor_set(v___x_4343_, 4, v___x_4342_);
lean_inc_ref(v_ngen_4333_);
v___x_4344_ = l_Lean_Meta_LazyDiscrTree_Cache_empty(v_ngen_4333_);
v___x_4345_ = lean_st_ref_swap(v_cacheRef_4322_, v___x_4344_);
lean_dec(v___x_4345_);
v___x_4346_ = 2;
v___x_4347_ = 0;
v___x_4348_ = 2;
v___x_4349_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_4349_, 0, v___x_4329_);
lean_ctor_set_uint8(v___x_4349_, 1, v___x_4329_);
lean_ctor_set_uint8(v___x_4349_, 2, v___x_4329_);
lean_ctor_set_uint8(v___x_4349_, 3, v___x_4329_);
lean_ctor_set_uint8(v___x_4349_, 4, v___x_4329_);
lean_ctor_set_uint8(v___x_4349_, 5, v___x_4331_);
lean_ctor_set_uint8(v___x_4349_, 6, v___x_4331_);
lean_ctor_set_uint8(v___x_4349_, 7, v___x_4329_);
lean_ctor_set_uint8(v___x_4349_, 8, v___x_4331_);
lean_ctor_set_uint8(v___x_4349_, 9, v___x_4346_);
lean_ctor_set_uint8(v___x_4349_, 10, v___x_4347_);
lean_ctor_set_uint8(v___x_4349_, 11, v___x_4331_);
lean_ctor_set_uint8(v___x_4349_, 12, v___x_4331_);
lean_ctor_set_uint8(v___x_4349_, 13, v___x_4331_);
lean_ctor_set_uint8(v___x_4349_, 14, v___x_4348_);
lean_ctor_set_uint8(v___x_4349_, 15, v___x_4331_);
lean_ctor_set_uint8(v___x_4349_, 16, v___x_4331_);
lean_ctor_set_uint8(v___x_4349_, 17, v___x_4331_);
lean_ctor_set_uint8(v___x_4349_, 18, v___x_4331_);
lean_ctor_set_uint8(v___x_4349_, 19, v___x_4329_);
lean_ctor_set_uint8(v___x_4349_, 20, v___x_4331_);
v___x_4350_ = l_Lean_Meta_Config_toConfigWithKey(v___x_4349_);
v___x_4351_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__5, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__5_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__5);
v___x_4352_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__6));
v___x_4353_ = lean_box(0);
v___x_4354_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4354_, 0, v___x_4350_);
lean_ctor_set(v___x_4354_, 1, v___x_4330_);
lean_ctor_set(v___x_4354_, 2, v___x_4351_);
lean_ctor_set(v___x_4354_, 3, v___x_4352_);
lean_ctor_set(v___x_4354_, 4, v___x_4353_);
lean_ctor_set(v___x_4354_, 5, v___x_4339_);
lean_ctor_set(v___x_4354_, 6, v___x_4353_);
lean_ctor_set_uint8(v___x_4354_, sizeof(void*)*7, v___x_4329_);
lean_ctor_set_uint8(v___x_4354_, sizeof(void*)*7 + 1, v___x_4329_);
lean_ctor_set_uint8(v___x_4354_, sizeof(void*)*7 + 2, v___x_4329_);
lean_ctor_set_uint8(v___x_4354_, sizeof(void*)*7 + 3, v___x_4331_);
v___x_4355_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__7, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__7_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__7);
v___x_4356_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__8));
v___x_4357_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__9, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__9_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__9);
v___x_4358_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__10, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__10_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__10);
v___x_4359_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__11, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__11_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__11);
v___x_4360_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__12, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__12_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__12);
v___x_4361_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_4361_, 0, v_env_4319_);
lean_ctor_set(v___x_4361_, 1, v___x_4355_);
lean_ctor_set(v___x_4361_, 2, v_ngen_4333_);
lean_ctor_set(v___x_4361_, 3, v___x_4356_);
lean_ctor_set(v___x_4361_, 4, v___x_4357_);
lean_ctor_set(v___x_4361_, 5, v_core_4334_);
lean_ctor_set(v___x_4361_, 6, v___x_4358_);
lean_ctor_set(v___x_4361_, 7, v___x_4359_);
lean_ctor_set(v___x_4361_, 8, v___x_4360_);
lean_ctor_set(v___x_4361_, 9, v___x_4352_);
v___x_4362_ = lean_st_mk_ref(v___x_4361_);
v___x_4407_ = l_Lean_inheritedTraceOptions;
v___x_4408_ = lean_st_ref_get(v___x_4407_);
v_toCold_4409_ = lean_ctor_get(v_cctx_4318_, 0);
lean_inc_ref(v_toCold_4409_);
v_currRecDepth_4410_ = lean_ctor_get(v_cctx_4318_, 1);
lean_inc(v_currRecDepth_4410_);
v_ref_4411_ = lean_ctor_get(v_cctx_4318_, 2);
lean_inc(v_ref_4411_);
v_suppressElabErrors_4412_ = lean_ctor_get_uint8(v_cctx_4318_, sizeof(void*)*3 + 2);
v_checkDeprecated_4413_ = lean_ctor_get_uint8(v_cctx_4318_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4414_ = lean_ctor_get_uint8(v_cctx_4318_, sizeof(void*)*3 + 4);
lean_dec_ref(v_cctx_4318_);
v_fileName_4415_ = lean_ctor_get(v_toCold_4409_, 0);
lean_inc_ref(v_fileName_4415_);
v_fileMap_4416_ = lean_ctor_get(v_toCold_4409_, 1);
lean_inc_ref(v_fileMap_4416_);
v_options_4417_ = lean_ctor_get(v_toCold_4409_, 2);
lean_inc_ref(v_options_4417_);
v_currNamespace_4418_ = lean_ctor_get(v_toCold_4409_, 4);
lean_inc(v_currNamespace_4418_);
v_openDecls_4419_ = lean_ctor_get(v_toCold_4409_, 5);
lean_inc(v_openDecls_4419_);
v_initHeartbeats_4420_ = lean_ctor_get(v_toCold_4409_, 6);
lean_inc(v_initHeartbeats_4420_);
v_maxHeartbeats_4421_ = lean_ctor_get(v_toCold_4409_, 7);
lean_inc(v_maxHeartbeats_4421_);
v_quotContext_4422_ = lean_ctor_get(v_toCold_4409_, 8);
lean_inc(v_quotContext_4422_);
v_currMacroScope_4423_ = lean_ctor_get(v_toCold_4409_, 9);
lean_inc(v_currMacroScope_4423_);
v_cancelTk_x3f_4424_ = lean_ctor_get(v_toCold_4409_, 10);
lean_inc(v_cancelTk_x3f_4424_);
lean_dec_ref(v_toCold_4409_);
if (v_isRecordingDeps_4414_ == 0)
{
v___y_4451_ = v_options_4417_;
goto v___jp_4450_;
}
else
{
lean_object* v___x_4460_; 
v___x_4460_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_4417_);
v___y_4451_ = v___x_4460_;
goto v___jp_4450_;
}
v___jp_4363_:
{
lean_object* v___x_4381_; lean_object* v___x_4382_; lean_object* v___x_4383_; lean_object* v___x_4384_; lean_object* v___x_4385_; lean_object* v___x_4386_; 
v___x_4381_ = l_Lean_maxRecDepth;
v___x_4382_ = l_Lean_Option_get___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__0(v___y_4364_, v___x_4381_);
v___x_4383_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_4383_, 0, v_fileName_4366_);
lean_ctor_set(v___x_4383_, 1, v_fileMap_4367_);
lean_ctor_set(v___x_4383_, 2, v___y_4364_);
lean_ctor_set(v___x_4383_, 3, v___x_4382_);
lean_ctor_set(v___x_4383_, 4, v_currNamespace_4368_);
lean_ctor_set(v___x_4383_, 5, v_openDecls_4369_);
lean_ctor_set(v___x_4383_, 6, v_initHeartbeats_4370_);
lean_ctor_set(v___x_4383_, 7, v_maxHeartbeats_4371_);
lean_ctor_set(v___x_4383_, 8, v_quotContext_4372_);
lean_ctor_set(v___x_4383_, 9, v_currMacroScope_4373_);
lean_ctor_set(v___x_4383_, 10, v_cancelTk_x3f_4374_);
lean_ctor_set(v___x_4383_, 11, v_inheritedTraceOptions_4375_);
v___x_4384_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4384_, 0, v___x_4383_);
lean_ctor_set(v___x_4384_, 1, v_currRecDepth_4376_);
lean_ctor_set(v___x_4384_, 2, v_ref_4377_);
lean_ctor_set_uint16(v___x_4384_, sizeof(void*)*3, v___y_4365_);
lean_ctor_set_uint8(v___x_4384_, sizeof(void*)*3 + 2, v_suppressElabErrors_4378_);
lean_ctor_set_uint8(v___x_4384_, sizeof(void*)*3 + 3, v_checkDeprecated_4379_);
lean_ctor_set_uint8(v___x_4384_, sizeof(void*)*3 + 4, v_isRecordingDeps_4380_);
v___x_4385_ = lean_st_mk_ref(v___x_4343_);
lean_inc(v___x_4362_);
lean_inc(v___x_4385_);
lean_inc(v_name_4328_);
v___x_4386_ = lean_apply_7(v_act_4324_, v_name_4328_, v_c_4325_, v___x_4354_, v___x_4385_, v___x_4384_, v___x_4362_, lean_box(0));
if (lean_ptr_tag(v___x_4386_) == 0)
{
lean_object* v_a_4387_; lean_object* v___x_4388_; lean_object* v___x_4389_; lean_object* v_ngen_4390_; lean_object* v_cache_4391_; lean_object* v_cache_4392_; lean_object* v___x_4394_; 
lean_dec(v_name_4328_);
lean_dec(v_modName_4320_);
v_a_4387_ = lean_ctor_get(v___x_4386_, 0);
lean_inc(v_a_4387_);
lean_dec_ref_known(v___x_4386_, 1);
v___x_4388_ = lean_st_ref_get(v___x_4385_);
lean_dec(v___x_4385_);
v___x_4389_ = lean_st_ref_get(v___x_4362_);
lean_dec(v___x_4362_);
v_ngen_4390_ = lean_ctor_get(v___x_4389_, 2);
lean_inc_ref(v_ngen_4390_);
v_cache_4391_ = lean_ctor_get(v___x_4389_, 5);
lean_inc_ref(v_cache_4391_);
lean_dec(v___x_4389_);
v_cache_4392_ = lean_ctor_get(v___x_4388_, 1);
lean_inc_ref(v_cache_4392_);
lean_dec(v___x_4388_);
if (v_isShared_4338_ == 0)
{
lean_ctor_set(v___x_4337_, 2, v_cache_4392_);
lean_ctor_set(v___x_4337_, 1, v_cache_4391_);
lean_ctor_set(v___x_4337_, 0, v_ngen_4390_);
v___x_4394_ = v___x_4337_;
goto v_reusejp_4393_;
}
else
{
lean_object* v_reuseFailAlloc_4401_; 
v_reuseFailAlloc_4401_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4401_, 0, v_ngen_4390_);
lean_ctor_set(v_reuseFailAlloc_4401_, 1, v_cache_4391_);
lean_ctor_set(v_reuseFailAlloc_4401_, 2, v_cache_4392_);
v___x_4394_ = v_reuseFailAlloc_4401_;
goto v_reusejp_4393_;
}
v_reusejp_4393_:
{
lean_object* v___x_4395_; lean_object* v___x_4396_; uint8_t v___x_4397_; 
v___x_4395_ = lean_st_ref_swap(v_cacheRef_4322_, v___x_4394_);
lean_dec(v___x_4395_);
v___x_4396_ = lean_array_get_size(v_a_4387_);
v___x_4397_ = lean_nat_dec_lt(v___x_4339_, v___x_4396_);
if (v___x_4397_ == 0)
{
lean_dec(v_a_4387_);
return v_tree_4323_;
}
else
{
size_t v___x_4398_; size_t v___x_4399_; lean_object* v___x_4400_; 
v___x_4398_ = ((size_t)0ULL);
v___x_4399_ = lean_usize_of_nat(v___x_4396_);
v___x_4400_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg(v_a_4387_, v___x_4398_, v___x_4399_, v_tree_4323_);
lean_dec(v_a_4387_);
return v___x_4400_;
}
}
}
else
{
lean_object* v_a_4402_; lean_object* v___x_4403_; lean_object* v___x_4404_; lean_object* v___x_4405_; lean_object* v___x_4406_; 
lean_dec(v___x_4385_);
lean_dec(v___x_4362_);
lean_del_object(v___x_4337_);
v_a_4402_ = lean_ctor_get(v___x_4386_, 0);
lean_inc(v_a_4402_);
lean_dec_ref_known(v___x_4386_, 1);
v___x_4403_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4403_, 0, v_modName_4320_);
lean_ctor_set(v___x_4403_, 1, v_name_4328_);
lean_ctor_set(v___x_4403_, 2, v_a_4402_);
v___x_4404_ = lean_st_ref_take(v_d_4321_);
v___x_4405_ = lean_array_push(v___x_4404_, v___x_4403_);
v___x_4406_ = lean_st_ref_put(v_d_4321_, v___x_4405_);
return v_tree_4323_;
}
}
v___jp_4425_:
{
lean_object* v___x_4429_; lean_object* v_env_4430_; lean_object* v_nextMacroScope_4431_; lean_object* v_ngen_4432_; lean_object* v_auxDeclNGen_4433_; lean_object* v_traceState_4434_; lean_object* v_recordedDeps_4435_; lean_object* v_messages_4436_; lean_object* v_infoState_4437_; lean_object* v_snapshotTasks_4438_; lean_object* v___x_4440_; uint8_t v_isShared_4441_; uint8_t v_isSharedCheck_4448_; 
v___x_4429_ = lean_st_ref_take(v___x_4362_);
v_env_4430_ = lean_ctor_get(v___x_4429_, 0);
v_nextMacroScope_4431_ = lean_ctor_get(v___x_4429_, 1);
v_ngen_4432_ = lean_ctor_get(v___x_4429_, 2);
v_auxDeclNGen_4433_ = lean_ctor_get(v___x_4429_, 3);
v_traceState_4434_ = lean_ctor_get(v___x_4429_, 4);
v_recordedDeps_4435_ = lean_ctor_get(v___x_4429_, 6);
v_messages_4436_ = lean_ctor_get(v___x_4429_, 7);
v_infoState_4437_ = lean_ctor_get(v___x_4429_, 8);
v_snapshotTasks_4438_ = lean_ctor_get(v___x_4429_, 9);
v_isSharedCheck_4448_ = !lean_is_exclusive(v___x_4429_);
if (v_isSharedCheck_4448_ == 0)
{
lean_object* v_unused_4449_; 
v_unused_4449_ = lean_ctor_get(v___x_4429_, 5);
lean_dec(v_unused_4449_);
v___x_4440_ = v___x_4429_;
v_isShared_4441_ = v_isSharedCheck_4448_;
goto v_resetjp_4439_;
}
else
{
lean_inc(v_snapshotTasks_4438_);
lean_inc(v_infoState_4437_);
lean_inc(v_messages_4436_);
lean_inc(v_recordedDeps_4435_);
lean_inc(v_traceState_4434_);
lean_inc(v_auxDeclNGen_4433_);
lean_inc(v_ngen_4432_);
lean_inc(v_nextMacroScope_4431_);
lean_inc(v_env_4430_);
lean_dec(v___x_4429_);
v___x_4440_ = lean_box(0);
v_isShared_4441_ = v_isSharedCheck_4448_;
goto v_resetjp_4439_;
}
v_resetjp_4439_:
{
lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4445_; 
v___x_4442_ = l_Lean_Kernel_enableDiag(v_env_4430_, v___y_4428_);
v___x_4443_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__13, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__13_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__13);
if (v_isShared_4441_ == 0)
{
lean_ctor_set(v___x_4440_, 5, v___x_4443_);
lean_ctor_set(v___x_4440_, 0, v___x_4442_);
v___x_4445_ = v___x_4440_;
goto v_reusejp_4444_;
}
else
{
lean_object* v_reuseFailAlloc_4447_; 
v_reuseFailAlloc_4447_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4447_, 0, v___x_4442_);
lean_ctor_set(v_reuseFailAlloc_4447_, 1, v_nextMacroScope_4431_);
lean_ctor_set(v_reuseFailAlloc_4447_, 2, v_ngen_4432_);
lean_ctor_set(v_reuseFailAlloc_4447_, 3, v_auxDeclNGen_4433_);
lean_ctor_set(v_reuseFailAlloc_4447_, 4, v_traceState_4434_);
lean_ctor_set(v_reuseFailAlloc_4447_, 5, v___x_4443_);
lean_ctor_set(v_reuseFailAlloc_4447_, 6, v_recordedDeps_4435_);
lean_ctor_set(v_reuseFailAlloc_4447_, 7, v_messages_4436_);
lean_ctor_set(v_reuseFailAlloc_4447_, 8, v_infoState_4437_);
lean_ctor_set(v_reuseFailAlloc_4447_, 9, v_snapshotTasks_4438_);
v___x_4445_ = v_reuseFailAlloc_4447_;
goto v_reusejp_4444_;
}
v_reusejp_4444_:
{
lean_object* v___x_4446_; 
v___x_4446_ = lean_st_ref_put(v___x_4362_, v___x_4445_);
v___y_4364_ = v___y_4426_;
v___y_4365_ = v___y_4427_;
v_fileName_4366_ = v_fileName_4415_;
v_fileMap_4367_ = v_fileMap_4416_;
v_currNamespace_4368_ = v_currNamespace_4418_;
v_openDecls_4369_ = v_openDecls_4419_;
v_initHeartbeats_4370_ = v_initHeartbeats_4420_;
v_maxHeartbeats_4371_ = v_maxHeartbeats_4421_;
v_quotContext_4372_ = v_quotContext_4422_;
v_currMacroScope_4373_ = v_currMacroScope_4423_;
v_cancelTk_x3f_4374_ = v_cancelTk_x3f_4424_;
v_inheritedTraceOptions_4375_ = v___x_4408_;
v_currRecDepth_4376_ = v_currRecDepth_4410_;
v_ref_4377_ = v_ref_4411_;
v_suppressElabErrors_4378_ = v_suppressElabErrors_4412_;
v_checkDeprecated_4379_ = v_checkDeprecated_4413_;
v_isRecordingDeps_4380_ = v_isRecordingDeps_4414_;
goto v___jp_4363_;
}
}
}
v___jp_4450_:
{
uint16_t v___x_4452_; lean_object* v___x_4453_; lean_object* v_env_4454_; uint8_t v___x_4455_; uint16_t v___x_4456_; uint16_t v___x_4457_; uint16_t v___x_4458_; uint8_t v___x_4459_; 
v___x_4452_ = l_Lean_OptionFlags_ofOptions(v___y_4451_);
v___x_4453_ = lean_st_ref_get(v___x_4362_);
v_env_4454_ = lean_ctor_get(v___x_4453_, 0);
lean_inc_ref(v_env_4454_);
lean_dec(v___x_4453_);
v___x_4455_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_4454_);
lean_dec_ref(v_env_4454_);
v___x_4456_ = 512;
v___x_4457_ = lean_uint16_land(v___x_4452_, v___x_4456_);
v___x_4458_ = 0;
v___x_4459_ = lean_uint16_dec_eq(v___x_4457_, v___x_4458_);
if (v___x_4459_ == 0)
{
if (v___x_4455_ == 0)
{
v___y_4426_ = v___y_4451_;
v___y_4427_ = v___x_4452_;
v___y_4428_ = v___x_4331_;
goto v___jp_4425_;
}
else
{
v___y_4364_ = v___y_4451_;
v___y_4365_ = v___x_4452_;
v_fileName_4366_ = v_fileName_4415_;
v_fileMap_4367_ = v_fileMap_4416_;
v_currNamespace_4368_ = v_currNamespace_4418_;
v_openDecls_4369_ = v_openDecls_4419_;
v_initHeartbeats_4370_ = v_initHeartbeats_4420_;
v_maxHeartbeats_4371_ = v_maxHeartbeats_4421_;
v_quotContext_4372_ = v_quotContext_4422_;
v_currMacroScope_4373_ = v_currMacroScope_4423_;
v_cancelTk_x3f_4374_ = v_cancelTk_x3f_4424_;
v_inheritedTraceOptions_4375_ = v___x_4408_;
v_currRecDepth_4376_ = v_currRecDepth_4410_;
v_ref_4377_ = v_ref_4411_;
v_suppressElabErrors_4378_ = v_suppressElabErrors_4412_;
v_checkDeprecated_4379_ = v_checkDeprecated_4413_;
v_isRecordingDeps_4380_ = v_isRecordingDeps_4414_;
goto v___jp_4363_;
}
}
else
{
if (v___x_4455_ == 0)
{
v___y_4364_ = v___y_4451_;
v___y_4365_ = v___x_4452_;
v_fileName_4366_ = v_fileName_4415_;
v_fileMap_4367_ = v_fileMap_4416_;
v_currNamespace_4368_ = v_currNamespace_4418_;
v_openDecls_4369_ = v_openDecls_4419_;
v_initHeartbeats_4370_ = v_initHeartbeats_4420_;
v_maxHeartbeats_4371_ = v_maxHeartbeats_4421_;
v_quotContext_4372_ = v_quotContext_4422_;
v_currMacroScope_4373_ = v_currMacroScope_4423_;
v_cancelTk_x3f_4374_ = v_cancelTk_x3f_4424_;
v_inheritedTraceOptions_4375_ = v___x_4408_;
v_currRecDepth_4376_ = v_currRecDepth_4410_;
v_ref_4377_ = v_ref_4411_;
v_suppressElabErrors_4378_ = v_suppressElabErrors_4412_;
v_checkDeprecated_4379_ = v_checkDeprecated_4413_;
v_isRecordingDeps_4380_ = v_isRecordingDeps_4414_;
goto v___jp_4363_;
}
else
{
v___y_4426_ = v___y_4451_;
v___y_4427_ = v___x_4452_;
v___y_4428_ = v___x_4329_;
goto v___jp_4425_;
}
}
}
}
}
else
{
lean_dec(v_name_4328_);
lean_dec_ref(v_c_4325_);
lean_dec_ref(v_act_4324_);
lean_dec(v_modName_4320_);
lean_dec_ref(v_env_4319_);
lean_dec_ref(v_cctx_4318_);
return v_tree_4323_;
}
}
else
{
lean_dec_ref(v_c_4325_);
lean_dec_ref(v_act_4324_);
lean_dec(v_modName_4320_);
lean_dec_ref(v_env_4319_);
lean_dec_ref(v_cctx_4318_);
return v_tree_4323_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___boxed(lean_object* v_cctx_4462_, lean_object* v_env_4463_, lean_object* v_modName_4464_, lean_object* v_d_4465_, lean_object* v_cacheRef_4466_, lean_object* v_tree_4467_, lean_object* v_act_4468_, lean_object* v_c_4469_, lean_object* v_a_4470_){
_start:
{
lean_object* v_res_4471_; 
v_res_4471_ = l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg(v_cctx_4462_, v_env_4463_, v_modName_4464_, v_d_4465_, v_cacheRef_4466_, v_tree_4467_, v_act_4468_, v_c_4469_);
lean_dec(v_cacheRef_4466_);
lean_dec(v_d_4465_);
return v_res_4471_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData(lean_object* v_00_u03b1_4472_, lean_object* v_cctx_4473_, lean_object* v_env_4474_, lean_object* v_modName_4475_, lean_object* v_d_4476_, lean_object* v_cacheRef_4477_, lean_object* v_tree_4478_, lean_object* v_act_4479_, lean_object* v_c_4480_){
_start:
{
lean_object* v___x_4482_; 
v___x_4482_ = l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg(v_cctx_4473_, v_env_4474_, v_modName_4475_, v_d_4476_, v_cacheRef_4477_, v_tree_4478_, v_act_4479_, v_c_4480_);
return v___x_4482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___boxed(lean_object* v_00_u03b1_4483_, lean_object* v_cctx_4484_, lean_object* v_env_4485_, lean_object* v_modName_4486_, lean_object* v_d_4487_, lean_object* v_cacheRef_4488_, lean_object* v_tree_4489_, lean_object* v_act_4490_, lean_object* v_c_4491_, lean_object* v_a_4492_){
_start:
{
lean_object* v_res_4493_; 
v_res_4493_ = l_Lean_Meta_LazyDiscrTree_addConstImportData(v_00_u03b1_4483_, v_cctx_4484_, v_env_4485_, v_modName_4486_, v_d_4487_, v_cacheRef_4488_, v_tree_4489_, v_act_4490_, v_c_4491_);
lean_dec(v_cacheRef_4488_);
lean_dec(v_d_4487_);
return v_res_4493_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1(lean_object* v_00_u03b1_4494_, lean_object* v_as_4495_, size_t v_i_4496_, size_t v_stop_4497_, lean_object* v_b_4498_){
_start:
{
lean_object* v___x_4499_; 
v___x_4499_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg(v_as_4495_, v_i_4496_, v_stop_4497_, v_b_4498_);
return v___x_4499_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___boxed(lean_object* v_00_u03b1_4500_, lean_object* v_as_4501_, lean_object* v_i_4502_, lean_object* v_stop_4503_, lean_object* v_b_4504_){
_start:
{
size_t v_i_boxed_4505_; size_t v_stop_boxed_4506_; lean_object* v_res_4507_; 
v_i_boxed_4505_ = lean_unbox_usize(v_i_4502_);
lean_dec(v_i_4502_);
v_stop_boxed_4506_ = lean_unbox_usize(v_stop_4503_);
lean_dec(v_stop_4503_);
v_res_4507_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1(v_00_u03b1_4500_, v_as_4501_, v_i_boxed_4505_, v_stop_boxed_4506_, v_b_4504_);
lean_dec_ref(v_as_4501_);
return v_res_4507_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___closed__0(void){
_start:
{
lean_object* v___x_4508_; lean_object* v___x_4509_; lean_object* v___x_4510_; 
v___x_4508_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__0));
v___x_4509_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1);
v___x_4510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4510_, 0, v___x_4509_);
lean_ctor_set(v___x_4510_, 1, v___x_4508_);
return v___x_4510_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg(){
_start:
{
lean_object* v___x_4512_; 
v___x_4512_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___closed__0);
return v___x_4512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___boxed(lean_object* v___dummy_4513_){
_start:
{
lean_object* v_res_4514_; 
v_res_4514_ = l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg();
return v_res_4514_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___closed__0(void){
_start:
{
lean_object* v___x_4515_; 
v___x_4515_ = l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg();
return v___x_4515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults(lean_object* v_00_u03b1_4516_){
_start:
{
lean_object* v___x_4517_; 
v___x_4517_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___closed__0);
return v___x_4517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_append___redArg(lean_object* v_x_4518_, lean_object* v_y_4519_){
_start:
{
lean_object* v_tree_4520_; lean_object* v_errors_4521_; lean_object* v_tree_4522_; lean_object* v_errors_4523_; lean_object* v___x_4525_; uint8_t v_isShared_4526_; uint8_t v_isSharedCheck_4532_; 
v_tree_4520_ = lean_ctor_get(v_x_4518_, 0);
lean_inc_ref(v_tree_4520_);
v_errors_4521_ = lean_ctor_get(v_x_4518_, 1);
lean_inc_ref(v_errors_4521_);
lean_dec_ref(v_x_4518_);
v_tree_4522_ = lean_ctor_get(v_y_4519_, 0);
v_errors_4523_ = lean_ctor_get(v_y_4519_, 1);
v_isSharedCheck_4532_ = !lean_is_exclusive(v_y_4519_);
if (v_isSharedCheck_4532_ == 0)
{
v___x_4525_ = v_y_4519_;
v_isShared_4526_ = v_isSharedCheck_4532_;
goto v_resetjp_4524_;
}
else
{
lean_inc(v_errors_4523_);
lean_inc(v_tree_4522_);
lean_dec(v_y_4519_);
v___x_4525_ = lean_box(0);
v_isShared_4526_ = v_isSharedCheck_4532_;
goto v_resetjp_4524_;
}
v_resetjp_4524_:
{
lean_object* v___x_4527_; lean_object* v___x_4528_; lean_object* v___x_4530_; 
v___x_4527_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg(v_tree_4520_, v_tree_4522_);
v___x_4528_ = l_Array_append___redArg(v_errors_4521_, v_errors_4523_);
lean_dec_ref(v_errors_4523_);
if (v_isShared_4526_ == 0)
{
lean_ctor_set(v___x_4525_, 1, v___x_4528_);
lean_ctor_set(v___x_4525_, 0, v___x_4527_);
v___x_4530_ = v___x_4525_;
goto v_reusejp_4529_;
}
else
{
lean_object* v_reuseFailAlloc_4531_; 
v_reuseFailAlloc_4531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4531_, 0, v___x_4527_);
lean_ctor_set(v_reuseFailAlloc_4531_, 1, v___x_4528_);
v___x_4530_ = v_reuseFailAlloc_4531_;
goto v_reusejp_4529_;
}
v_reusejp_4529_:
{
return v___x_4530_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_append(lean_object* v_00_u03b1_4533_, lean_object* v_x_4534_, lean_object* v_y_4535_){
_start:
{
lean_object* v___x_4536_; 
v___x_4536_ = l_Lean_Meta_LazyDiscrTree_InitResults_append___redArg(v_x_4534_, v_y_4535_);
return v___x_4536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg(){
_start:
{
lean_object* v___x_4539_; 
v___x_4539_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg___closed__0));
return v___x_4539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg___boxed(lean_object* v___dummy_4540_){
_start:
{
lean_object* v_res_4541_; 
v_res_4541_ = l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg();
return v_res_4541_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_instAppend(lean_object* v_00_u03b1_4542_){
_start:
{
lean_object* v___x_4543_; 
v___x_4543_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg___closed__0));
return v___x_4543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_toFlat___redArg(lean_object* v_d_4544_, lean_object* v_tree_4545_){
_start:
{
lean_object* v___x_4547_; lean_object* v___x_4548_; lean_object* v___x_4549_; 
v___x_4547_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_ImportData_new___closed__0));
v___x_4548_ = lean_st_ref_swap(v_d_4544_, v___x_4547_);
v___x_4549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4549_, 0, v_tree_4545_);
lean_ctor_set(v___x_4549_, 1, v___x_4548_);
return v___x_4549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_toFlat___redArg___boxed(lean_object* v_d_4550_, lean_object* v_tree_4551_, lean_object* v_a_4552_){
_start:
{
lean_object* v_res_4553_; 
v_res_4553_ = l_Lean_Meta_LazyDiscrTree_toFlat___redArg(v_d_4550_, v_tree_4551_);
lean_dec(v_d_4550_);
return v_res_4553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_toFlat(lean_object* v_00_u03b1_4554_, lean_object* v_d_4555_, lean_object* v_tree_4556_){
_start:
{
lean_object* v___x_4558_; 
v___x_4558_ = l_Lean_Meta_LazyDiscrTree_toFlat___redArg(v_d_4555_, v_tree_4556_);
return v___x_4558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_toFlat___boxed(lean_object* v_00_u03b1_4559_, lean_object* v_d_4560_, lean_object* v_tree_4561_, lean_object* v_a_4562_){
_start:
{
lean_object* v_res_4563_; 
v_res_4563_ = l_Lean_Meta_LazyDiscrTree_toFlat(v_00_u03b1_4559_, v_d_4560_, v_tree_4561_);
lean_dec(v_d_4560_);
return v_res_4563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg(lean_object* v_cctx_4564_, lean_object* v_env_4565_, lean_object* v_act_4566_, lean_object* v_d_4567_, lean_object* v_cacheRef_4568_, lean_object* v_tree_4569_, lean_object* v_mname_4570_, lean_object* v_mdata_4571_, lean_object* v_i_4572_){
_start:
{
lean_object* v_constants_4574_; lean_object* v___x_4575_; uint8_t v___x_4576_; 
v_constants_4574_ = lean_ctor_get(v_mdata_4571_, 2);
v___x_4575_ = lean_array_get_size(v_constants_4574_);
v___x_4576_ = lean_nat_dec_lt(v_i_4572_, v___x_4575_);
if (v___x_4576_ == 0)
{
lean_dec(v_i_4572_);
lean_dec(v_mname_4570_);
lean_dec_ref(v_act_4566_);
lean_dec_ref(v_env_4565_);
lean_dec_ref(v_cctx_4564_);
return v_tree_4569_;
}
else
{
lean_object* v___x_4577_; lean_object* v___x_4578_; lean_object* v___x_4579_; lean_object* v___x_4580_; lean_object* v___x_4581_; 
v___x_4577_ = lean_array_fget_borrowed(v_constants_4574_, v_i_4572_);
lean_inc(v___x_4577_);
v___x_4578_ = l_Lean_AsyncConstantInfo_ofConstantInfo(v___x_4577_);
lean_inc_ref(v_act_4566_);
lean_inc(v_mname_4570_);
lean_inc_ref(v_env_4565_);
lean_inc_ref(v_cctx_4564_);
v___x_4579_ = l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg(v_cctx_4564_, v_env_4565_, v_mname_4570_, v_d_4567_, v_cacheRef_4568_, v_tree_4569_, v_act_4566_, v___x_4578_);
v___x_4580_ = lean_unsigned_to_nat(1u);
v___x_4581_ = lean_nat_add(v_i_4572_, v___x_4580_);
lean_dec(v_i_4572_);
v_tree_4569_ = v___x_4579_;
v_i_4572_ = v___x_4581_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg___boxed(lean_object* v_cctx_4583_, lean_object* v_env_4584_, lean_object* v_act_4585_, lean_object* v_d_4586_, lean_object* v_cacheRef_4587_, lean_object* v_tree_4588_, lean_object* v_mname_4589_, lean_object* v_mdata_4590_, lean_object* v_i_4591_, lean_object* v_a_4592_){
_start:
{
lean_object* v_res_4593_; 
v_res_4593_ = l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg(v_cctx_4583_, v_env_4584_, v_act_4585_, v_d_4586_, v_cacheRef_4587_, v_tree_4588_, v_mname_4589_, v_mdata_4590_, v_i_4591_);
lean_dec_ref(v_mdata_4590_);
lean_dec(v_cacheRef_4587_);
lean_dec(v_d_4586_);
return v_res_4593_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_loadImportedModule(lean_object* v_00_u03b1_4594_, lean_object* v_cctx_4595_, lean_object* v_env_4596_, lean_object* v_act_4597_, lean_object* v_d_4598_, lean_object* v_cacheRef_4599_, lean_object* v_tree_4600_, lean_object* v_mname_4601_, lean_object* v_mdata_4602_, lean_object* v_i_4603_){
_start:
{
lean_object* v___x_4605_; 
v___x_4605_ = l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg(v_cctx_4595_, v_env_4596_, v_act_4597_, v_d_4598_, v_cacheRef_4599_, v_tree_4600_, v_mname_4601_, v_mdata_4602_, v_i_4603_);
return v___x_4605_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_loadImportedModule___boxed(lean_object* v_00_u03b1_4606_, lean_object* v_cctx_4607_, lean_object* v_env_4608_, lean_object* v_act_4609_, lean_object* v_d_4610_, lean_object* v_cacheRef_4611_, lean_object* v_tree_4612_, lean_object* v_mname_4613_, lean_object* v_mdata_4614_, lean_object* v_i_4615_, lean_object* v_a_4616_){
_start:
{
lean_object* v_res_4617_; 
v_res_4617_ = l_Lean_Meta_LazyDiscrTree_loadImportedModule(v_00_u03b1_4606_, v_cctx_4607_, v_env_4608_, v_act_4609_, v_d_4610_, v_cacheRef_4611_, v_tree_4612_, v_mname_4613_, v_mdata_4614_, v_i_4615_);
lean_dec_ref(v_mdata_4614_);
lean_dec(v_cacheRef_4611_);
lean_dec(v_d_4610_);
return v_res_4617_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg(lean_object* v_cctx_4618_, lean_object* v_env_4619_, lean_object* v_act_4620_, lean_object* v_d_4621_, lean_object* v_cacheRef_4622_, lean_object* v_tree_4623_, lean_object* v_start_4624_, lean_object* v_stop_4625_){
_start:
{
uint8_t v___x_4627_; 
v___x_4627_ = lean_nat_dec_lt(v_start_4624_, v_stop_4625_);
if (v___x_4627_ == 0)
{
lean_object* v___x_4628_; 
lean_dec(v_start_4624_);
lean_dec_ref(v_act_4620_);
lean_dec_ref(v_env_4619_);
lean_dec_ref(v_cctx_4618_);
v___x_4628_ = l_Lean_Meta_LazyDiscrTree_toFlat___redArg(v_d_4621_, v_tree_4623_);
return v___x_4628_;
}
else
{
lean_object* v___x_4629_; lean_object* v_moduleNames_4630_; lean_object* v_moduleData_4631_; lean_object* v___x_4632_; lean_object* v___x_4633_; lean_object* v_mname_4634_; lean_object* v_mdata_4635_; lean_object* v___x_4636_; lean_object* v___x_4637_; lean_object* v___x_4638_; lean_object* v___x_4639_; 
v___x_4629_ = l_Lean_Environment_header(v_env_4619_);
v_moduleNames_4630_ = lean_ctor_get(v___x_4629_, 4);
lean_inc_ref(v_moduleNames_4630_);
v_moduleData_4631_ = lean_ctor_get(v___x_4629_, 7);
lean_inc_ref(v_moduleData_4631_);
lean_dec_ref(v___x_4629_);
v___x_4632_ = lean_box(0);
v___x_4633_ = l_Lean_instInhabitedModuleData_default;
v_mname_4634_ = lean_array_get(v___x_4632_, v_moduleNames_4630_, v_start_4624_);
lean_dec_ref(v_moduleNames_4630_);
v_mdata_4635_ = lean_array_get(v___x_4633_, v_moduleData_4631_, v_start_4624_);
lean_dec_ref(v_moduleData_4631_);
v___x_4636_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_act_4620_);
lean_inc_ref(v_env_4619_);
lean_inc_ref(v_cctx_4618_);
v___x_4637_ = l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg(v_cctx_4618_, v_env_4619_, v_act_4620_, v_d_4621_, v_cacheRef_4622_, v_tree_4623_, v_mname_4634_, v_mdata_4635_, v___x_4636_);
lean_dec(v_mdata_4635_);
v___x_4638_ = lean_unsigned_to_nat(1u);
v___x_4639_ = lean_nat_add(v_start_4624_, v___x_4638_);
lean_dec(v_start_4624_);
v_tree_4623_ = v___x_4637_;
v_start_4624_ = v___x_4639_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg___boxed(lean_object* v_cctx_4641_, lean_object* v_env_4642_, lean_object* v_act_4643_, lean_object* v_d_4644_, lean_object* v_cacheRef_4645_, lean_object* v_tree_4646_, lean_object* v_start_4647_, lean_object* v_stop_4648_, lean_object* v_a_4649_){
_start:
{
lean_object* v_res_4650_; 
v_res_4650_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg(v_cctx_4641_, v_env_4642_, v_act_4643_, v_d_4644_, v_cacheRef_4645_, v_tree_4646_, v_start_4647_, v_stop_4648_);
lean_dec(v_stop_4648_);
lean_dec(v_cacheRef_4645_);
lean_dec(v_d_4644_);
return v_res_4650_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go(lean_object* v_00_u03b1_4651_, lean_object* v_cctx_4652_, lean_object* v_env_4653_, lean_object* v_act_4654_, lean_object* v_d_4655_, lean_object* v_cacheRef_4656_, lean_object* v_tree_4657_, lean_object* v_start_4658_, lean_object* v_stop_4659_){
_start:
{
lean_object* v___x_4661_; 
v___x_4661_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg(v_cctx_4652_, v_env_4653_, v_act_4654_, v_d_4655_, v_cacheRef_4656_, v_tree_4657_, v_start_4658_, v_stop_4659_);
return v___x_4661_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___boxed(lean_object* v_00_u03b1_4662_, lean_object* v_cctx_4663_, lean_object* v_env_4664_, lean_object* v_act_4665_, lean_object* v_d_4666_, lean_object* v_cacheRef_4667_, lean_object* v_tree_4668_, lean_object* v_start_4669_, lean_object* v_stop_4670_, lean_object* v_a_4671_){
_start:
{
lean_object* v_res_4672_; 
v_res_4672_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go(v_00_u03b1_4662_, v_cctx_4663_, v_env_4664_, v_act_4665_, v_d_4666_, v_cacheRef_4667_, v_tree_4668_, v_start_4669_, v_stop_4670_);
lean_dec(v_stop_4670_);
lean_dec(v_cacheRef_4667_);
lean_dec(v_d_4666_);
return v_res_4672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___redArg(lean_object* v_cctx_4673_, lean_object* v_ngen_4674_, lean_object* v_env_4675_, lean_object* v_act_4676_, lean_object* v_start_4677_, lean_object* v_stop_4678_){
_start:
{
lean_object* v___x_4680_; lean_object* v___x_4681_; lean_object* v___x_4682_; lean_object* v___x_4683_; lean_object* v___x_4684_; 
v___x_4680_ = l_Lean_Meta_LazyDiscrTree_Cache_empty(v_ngen_4674_);
v___x_4681_ = lean_st_mk_ref(v___x_4680_);
v___x_4682_ = l_Lean_Meta_LazyDiscrTree_ImportData_new();
v___x_4683_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1);
v___x_4684_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg(v_cctx_4673_, v_env_4675_, v_act_4676_, v___x_4682_, v___x_4681_, v___x_4683_, v_start_4677_, v_stop_4678_);
lean_dec(v___x_4681_);
lean_dec(v___x_4682_);
return v___x_4684_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___redArg___boxed(lean_object* v_cctx_4685_, lean_object* v_ngen_4686_, lean_object* v_env_4687_, lean_object* v_act_4688_, lean_object* v_start_4689_, lean_object* v_stop_4690_, lean_object* v_a_4691_){
_start:
{
lean_object* v_res_4692_; 
v_res_4692_ = l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___redArg(v_cctx_4685_, v_ngen_4686_, v_env_4687_, v_act_4688_, v_start_4689_, v_stop_4690_);
lean_dec(v_stop_4690_);
return v_res_4692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq(lean_object* v_00_u03b1_4693_, lean_object* v_cctx_4694_, lean_object* v_ngen_4695_, lean_object* v_env_4696_, lean_object* v_act_4697_, lean_object* v_start_4698_, lean_object* v_stop_4699_){
_start:
{
lean_object* v___x_4701_; 
v___x_4701_ = l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___redArg(v_cctx_4694_, v_ngen_4695_, v_env_4696_, v_act_4697_, v_start_4698_, v_stop_4699_);
return v___x_4701_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___boxed(lean_object* v_00_u03b1_4702_, lean_object* v_cctx_4703_, lean_object* v_ngen_4704_, lean_object* v_env_4705_, lean_object* v_act_4706_, lean_object* v_start_4707_, lean_object* v_stop_4708_, lean_object* v_a_4709_){
_start:
{
lean_object* v_res_4710_; 
v_res_4710_ = l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq(v_00_u03b1_4702_, v_cctx_4703_, v_ngen_4704_, v_env_4705_, v_act_4706_, v_start_4707_, v_stop_4708_);
lean_dec(v_stop_4708_);
return v_res_4710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___redArg___lam__0(lean_object* v_inst_4711_, lean_object* v_x1_4712_, lean_object* v_x2_4713_){
_start:
{
lean_object* v___x_4714_; lean_object* v___x_4715_; 
v___x_4714_ = lean_task_get_own(v_x2_4713_);
v___x_4715_ = lean_apply_2(v_inst_4711_, v_x1_4712_, v___x_4714_);
return v___x_4715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___redArg(lean_object* v_inst_4716_, lean_object* v_z_4717_, lean_object* v_tasks_4718_){
_start:
{
lean_object* v___x_4719_; lean_object* v___x_4720_; lean_object* v___x_4721_; uint8_t v___x_4722_; 
v___x_4719_ = lean_unsigned_to_nat(0u);
v___x_4720_ = lean_array_get_size(v_tasks_4718_);
v___x_4721_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__9));
v___x_4722_ = lean_nat_dec_lt(v___x_4719_, v___x_4720_);
if (v___x_4722_ == 0)
{
lean_dec_ref(v_tasks_4718_);
lean_dec(v_inst_4716_);
return v_z_4717_;
}
else
{
lean_object* v___f_4723_; size_t v___x_4724_; size_t v___x_4725_; lean_object* v___x_4726_; 
v___f_4723_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_combineGet___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4723_, 0, v_inst_4716_);
v___x_4724_ = ((size_t)0ULL);
v___x_4725_ = lean_usize_of_nat(v___x_4720_);
v___x_4726_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_4721_, v___f_4723_, v_tasks_4718_, v___x_4724_, v___x_4725_, v_z_4717_);
return v___x_4726_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet(lean_object* v_00_u03b1_4727_, lean_object* v_inst_4728_, lean_object* v_z_4729_, lean_object* v_tasks_4730_){
_start:
{
lean_object* v___x_4731_; 
v___x_4731_ = l_Lean_Meta_LazyDiscrTree_combineGet___redArg(v_inst_4728_, v_z_4729_, v_tasks_4730_);
return v___x_4731_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg___lam__0(lean_object* v_toPure_4732_, lean_object* v___x_4733_, lean_object* v_____r_4734_){
_start:
{
lean_object* v___x_4735_; 
v___x_4735_ = lean_apply_2(v_toPure_4732_, lean_box(0), v___x_4733_);
return v___x_4735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg___lam__1(lean_object* v_toPure_4736_, lean_object* v_setNGen_4737_, lean_object* v_toBind_4738_, lean_object* v_ngen_4739_){
_start:
{
lean_object* v_namePrefix_4740_; lean_object* v_idx_4741_; lean_object* v___x_4743_; uint8_t v_isShared_4744_; uint8_t v_isSharedCheck_4755_; 
v_namePrefix_4740_ = lean_ctor_get(v_ngen_4739_, 0);
v_idx_4741_ = lean_ctor_get(v_ngen_4739_, 1);
v_isSharedCheck_4755_ = !lean_is_exclusive(v_ngen_4739_);
if (v_isSharedCheck_4755_ == 0)
{
v___x_4743_ = v_ngen_4739_;
v_isShared_4744_ = v_isSharedCheck_4755_;
goto v_resetjp_4742_;
}
else
{
lean_inc(v_idx_4741_);
lean_inc(v_namePrefix_4740_);
lean_dec(v_ngen_4739_);
v___x_4743_ = lean_box(0);
v_isShared_4744_ = v_isSharedCheck_4755_;
goto v_resetjp_4742_;
}
v_resetjp_4742_:
{
lean_object* v___x_4745_; lean_object* v___x_4746_; lean_object* v___x_4748_; 
lean_inc(v_idx_4741_);
lean_inc(v_namePrefix_4740_);
v___x_4745_ = l_Lean_Name_num___override(v_namePrefix_4740_, v_idx_4741_);
v___x_4746_ = lean_unsigned_to_nat(1u);
if (v_isShared_4744_ == 0)
{
lean_ctor_set(v___x_4743_, 1, v___x_4746_);
lean_ctor_set(v___x_4743_, 0, v___x_4745_);
v___x_4748_ = v___x_4743_;
goto v_reusejp_4747_;
}
else
{
lean_object* v_reuseFailAlloc_4754_; 
v_reuseFailAlloc_4754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4754_, 0, v___x_4745_);
lean_ctor_set(v_reuseFailAlloc_4754_, 1, v___x_4746_);
v___x_4748_ = v_reuseFailAlloc_4754_;
goto v_reusejp_4747_;
}
v_reusejp_4747_:
{
lean_object* v___f_4749_; lean_object* v___x_4750_; lean_object* v___x_4751_; lean_object* v___x_4752_; lean_object* v___x_4753_; 
v___f_4749_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg___lam__0), 3, 2);
lean_closure_set(v___f_4749_, 0, v_toPure_4736_);
lean_closure_set(v___f_4749_, 1, v___x_4748_);
v___x_4750_ = lean_nat_add(v_idx_4741_, v___x_4746_);
lean_dec(v_idx_4741_);
v___x_4751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4751_, 0, v_namePrefix_4740_);
lean_ctor_set(v___x_4751_, 1, v___x_4750_);
v___x_4752_ = lean_apply_1(v_setNGen_4737_, v___x_4751_);
v___x_4753_ = lean_apply_4(v_toBind_4738_, lean_box(0), lean_box(0), v___x_4752_, v___f_4749_);
return v___x_4753_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg(lean_object* v_inst_4756_, lean_object* v_inst_4757_){
_start:
{
lean_object* v_toApplicative_4758_; lean_object* v_toBind_4759_; lean_object* v_getNGen_4760_; lean_object* v_setNGen_4761_; lean_object* v_toPure_4762_; lean_object* v___f_4763_; lean_object* v___x_4764_; 
v_toApplicative_4758_ = lean_ctor_get(v_inst_4756_, 0);
lean_inc_ref(v_toApplicative_4758_);
v_toBind_4759_ = lean_ctor_get(v_inst_4756_, 1);
lean_inc_n(v_toBind_4759_, 2);
lean_dec_ref(v_inst_4756_);
v_getNGen_4760_ = lean_ctor_get(v_inst_4757_, 0);
lean_inc(v_getNGen_4760_);
v_setNGen_4761_ = lean_ctor_get(v_inst_4757_, 1);
lean_inc(v_setNGen_4761_);
lean_dec_ref(v_inst_4757_);
v_toPure_4762_ = lean_ctor_get(v_toApplicative_4758_, 1);
lean_inc(v_toPure_4762_);
lean_dec_ref(v_toApplicative_4758_);
v___f_4763_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg___lam__1), 4, 3);
lean_closure_set(v___f_4763_, 0, v_toPure_4762_);
lean_closure_set(v___f_4763_, 1, v_setNGen_4761_);
lean_closure_set(v___f_4763_, 2, v_toBind_4759_);
v___x_4764_ = lean_apply_4(v_toBind_4759_, lean_box(0), lean_box(0), v_getNGen_4760_, v___f_4763_);
return v___x_4764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen(lean_object* v_M_4765_, lean_object* v_inst_4766_, lean_object* v_inst_4767_){
_start:
{
lean_object* v___x_4768_; 
v___x_4768_ = l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg(v_inst_4766_, v_inst_4767_);
return v___x_4768_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg(lean_object* v_cctx_4769_, lean_object* v_env_4770_, lean_object* v_modName_4771_, lean_object* v_d_4772_, lean_object* v_val_4773_, lean_object* v_act_4774_, lean_object* v_as_4775_, size_t v_sz_4776_, size_t v_i_4777_, lean_object* v_b_4778_){
_start:
{
uint8_t v___x_4780_; 
v___x_4780_ = lean_usize_dec_lt(v_i_4777_, v_sz_4776_);
if (v___x_4780_ == 0)
{
lean_dec_ref(v_act_4774_);
lean_dec(v_modName_4771_);
lean_dec_ref(v_env_4770_);
lean_dec_ref(v_cctx_4769_);
return v_b_4778_;
}
else
{
lean_object* v_a_4781_; lean_object* v___x_4782_; size_t v___x_4783_; size_t v___x_4784_; 
v_a_4781_ = lean_array_uget_borrowed(v_as_4775_, v_i_4777_);
lean_inc(v_a_4781_);
lean_inc_ref(v_act_4774_);
lean_inc(v_modName_4771_);
lean_inc_ref(v_env_4770_);
lean_inc_ref(v_cctx_4769_);
v___x_4782_ = l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg(v_cctx_4769_, v_env_4770_, v_modName_4771_, v_d_4772_, v_val_4773_, v_b_4778_, v_act_4774_, v_a_4781_);
v___x_4783_ = ((size_t)1ULL);
v___x_4784_ = lean_usize_add(v_i_4777_, v___x_4783_);
v_i_4777_ = v___x_4784_;
v_b_4778_ = v___x_4782_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg___boxed(lean_object* v_cctx_4786_, lean_object* v_env_4787_, lean_object* v_modName_4788_, lean_object* v_d_4789_, lean_object* v_val_4790_, lean_object* v_act_4791_, lean_object* v_as_4792_, lean_object* v_sz_4793_, lean_object* v_i_4794_, lean_object* v_b_4795_, lean_object* v___y_4796_){
_start:
{
size_t v_sz_boxed_4797_; size_t v_i_boxed_4798_; lean_object* v_res_4799_; 
v_sz_boxed_4797_ = lean_unbox_usize(v_sz_4793_);
lean_dec(v_sz_4793_);
v_i_boxed_4798_ = lean_unbox_usize(v_i_4794_);
lean_dec(v_i_4794_);
v_res_4799_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg(v_cctx_4786_, v_env_4787_, v_modName_4788_, v_d_4789_, v_val_4790_, v_act_4791_, v_as_4792_, v_sz_boxed_4797_, v_i_boxed_4798_, v_b_4795_);
lean_dec_ref(v_as_4792_);
lean_dec(v_val_4790_);
lean_dec(v_d_4789_);
return v_res_4799_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg(lean_object* v_cctx_4800_, lean_object* v_ngen_4801_, lean_object* v_env_4802_, lean_object* v_d_4803_, lean_object* v_act_4804_){
_start:
{
lean_object* v___x_4806_; lean_object* v_mainModule_4807_; lean_object* v___x_4808_; lean_object* v___x_4809_; lean_object* v___x_4810_; uint8_t v___x_4811_; lean_object* v___x_4812_; size_t v_sz_4813_; size_t v___x_4814_; lean_object* v___x_4815_; 
v___x_4806_ = l_Lean_Environment_header(v_env_4802_);
v_mainModule_4807_ = lean_ctor_get(v___x_4806_, 0);
lean_inc(v_mainModule_4807_);
lean_dec_ref(v___x_4806_);
v___x_4808_ = l_Lean_Meta_LazyDiscrTree_Cache_empty(v_ngen_4801_);
v___x_4809_ = lean_st_mk_ref(v___x_4808_);
v___x_4810_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1);
v___x_4811_ = 1;
v___x_4812_ = l_Lean_Environment_getLocalConstantInfos(v_env_4802_, v___x_4811_);
v_sz_4813_ = lean_array_size(v___x_4812_);
v___x_4814_ = ((size_t)0ULL);
v___x_4815_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg(v_cctx_4800_, v_env_4802_, v_mainModule_4807_, v_d_4803_, v___x_4809_, v_act_4804_, v___x_4812_, v_sz_4813_, v___x_4814_, v___x_4810_);
lean_dec_ref(v___x_4812_);
lean_dec(v___x_4809_);
return v___x_4815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg___boxed(lean_object* v_cctx_4816_, lean_object* v_ngen_4817_, lean_object* v_env_4818_, lean_object* v_d_4819_, lean_object* v_act_4820_, lean_object* v_a_4821_){
_start:
{
lean_object* v_res_4822_; 
v_res_4822_ = l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg(v_cctx_4816_, v_ngen_4817_, v_env_4818_, v_d_4819_, v_act_4820_);
lean_dec(v_d_4819_);
return v_res_4822_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree(lean_object* v_00_u03b1_4823_, lean_object* v_cctx_4824_, lean_object* v_ngen_4825_, lean_object* v_env_4826_, lean_object* v_d_4827_, lean_object* v_act_4828_){
_start:
{
lean_object* v___x_4830_; 
v___x_4830_ = l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg(v_cctx_4824_, v_ngen_4825_, v_env_4826_, v_d_4827_, v_act_4828_);
return v___x_4830_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___boxed(lean_object* v_00_u03b1_4831_, lean_object* v_cctx_4832_, lean_object* v_ngen_4833_, lean_object* v_env_4834_, lean_object* v_d_4835_, lean_object* v_act_4836_, lean_object* v_a_4837_){
_start:
{
lean_object* v_res_4838_; 
v_res_4838_ = l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree(v_00_u03b1_4831_, v_cctx_4832_, v_ngen_4833_, v_env_4834_, v_d_4835_, v_act_4836_);
lean_dec(v_d_4835_);
return v_res_4838_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0(lean_object* v_00_u03b1_4839_, lean_object* v_cctx_4840_, lean_object* v_env_4841_, lean_object* v_modName_4842_, lean_object* v_d_4843_, lean_object* v_val_4844_, lean_object* v_act_4845_, lean_object* v_as_4846_, size_t v_sz_4847_, size_t v_i_4848_, lean_object* v_b_4849_){
_start:
{
lean_object* v___x_4851_; 
v___x_4851_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg(v_cctx_4840_, v_env_4841_, v_modName_4842_, v_d_4843_, v_val_4844_, v_act_4845_, v_as_4846_, v_sz_4847_, v_i_4848_, v_b_4849_);
return v___x_4851_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___boxed(lean_object* v_00_u03b1_4852_, lean_object* v_cctx_4853_, lean_object* v_env_4854_, lean_object* v_modName_4855_, lean_object* v_d_4856_, lean_object* v_val_4857_, lean_object* v_act_4858_, lean_object* v_as_4859_, lean_object* v_sz_4860_, lean_object* v_i_4861_, lean_object* v_b_4862_, lean_object* v___y_4863_){
_start:
{
size_t v_sz_boxed_4864_; size_t v_i_boxed_4865_; lean_object* v_res_4866_; 
v_sz_boxed_4864_ = lean_unbox_usize(v_sz_4860_);
lean_dec(v_sz_4860_);
v_i_boxed_4865_ = lean_unbox_usize(v_i_4861_);
lean_dec(v_i_4861_);
v_res_4866_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0(v_00_u03b1_4852_, v_cctx_4853_, v_env_4854_, v_modName_4855_, v_d_4856_, v_val_4857_, v_act_4858_, v_as_4859_, v_sz_boxed_4864_, v_i_boxed_4865_, v_b_4862_);
lean_dec_ref(v_as_4859_);
lean_dec(v_val_4857_);
lean_dec(v_d_4856_);
return v_res_4866_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(lean_object* v_x_4867_, lean_object* v_x_4868_, lean_object* v___y_4869_, lean_object* v___y_4870_, lean_object* v___y_4871_, lean_object* v___y_4872_){
_start:
{
if (!lean_is_scalar(v_x_4868_))
{
lean_object* v_head_4875_; lean_object* v_tail_4876_; lean_object* v___y_4877_; uint8_t v___y_4878_; 
v_head_4875_ = lean_ctor_get(v_x_4868_, 0);
lean_inc(v_head_4875_);
v_tail_4876_ = lean_ctor_get(v_x_4868_, 1);
lean_inc(v_tail_4876_);
lean_dec_ref_known(v_x_4868_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_dropKey___redArg(v_x_4867_, v_head_4875_, v___y_4869_, v___y_4870_, v___y_4871_, v___y_4872_);
v___y_4877_ = _res.v0;
v___y_4878_ = _res.v1;
}
if (v___y_4878_ == 0)
{
v_x_4867_ = v___y_4877_;
v_x_4868_ = v_tail_4876_;
goto _start;
}
else
{
lean_dec(v_tail_4876_);
struct lean_results_1 _res = {v___y_4877_, v___y_4878_};
return _res;
}
}
else
{
uint8_t v_tag_4874_; 
v_tag_4874_ = 0;
struct lean_results_1 _res = {v_x_4867_, v_tag_4874_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg___boxed(lean_object* v_x_4881_, lean_object* v_x_4882_, lean_object* v___y_4883_, lean_object* v___y_4884_, lean_object* v___y_4885_, lean_object* v___y_4886_, lean_object* v___y_4887_){
_start:
{
lean_object* v_res_4888_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v_x_4881_, v_x_4882_, v___y_4883_, v___y_4884_, v___y_4885_, v___y_4886_);
v_res_4888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4888_, 0, _res.v0);
}
lean_dec(v___y_4886_);
lean_dec_ref(v___y_4885_);
lean_dec(v___y_4884_);
lean_dec_ref(v___y_4883_);
return v_res_4888_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_dropKeys___redArg(lean_object* v_t_4889_, lean_object* v_keys_4890_, lean_object* v_a_4891_, lean_object* v_a_4892_, lean_object* v_a_4893_, lean_object* v_a_4894_){
_start:
{
return l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v_t_4889_, v_keys_4890_, v_a_4891_, v_a_4892_, v_a_4893_, v_a_4894_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeys___redArg___boxed(lean_object* v_t_4898_, lean_object* v_keys_4899_, lean_object* v_a_4900_, lean_object* v_a_4901_, lean_object* v_a_4902_, lean_object* v_a_4903_, lean_object* v_a_4904_){
_start:
{
lean_object* v_res_4905_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_dropKeys___redArg(v_t_4898_, v_keys_4899_, v_a_4900_, v_a_4901_, v_a_4902_, v_a_4903_);
v_res_4905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4905_, 0, _res.v0);
}
lean_dec(v_a_4903_);
lean_dec_ref(v_a_4902_);
lean_dec(v_a_4901_);
lean_dec_ref(v_a_4900_);
return v_res_4905_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_dropKeys(lean_object* v_00_u03b1_4906_, lean_object* v_t_4907_, lean_object* v_keys_4908_, lean_object* v_a_4909_, lean_object* v_a_4910_, lean_object* v_a_4911_, lean_object* v_a_4912_){
_start:
{
return l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v_t_4907_, v_keys_4908_, v_a_4909_, v_a_4910_, v_a_4911_, v_a_4912_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeys___boxed(lean_object* v_00_u03b1_4916_, lean_object* v_t_4917_, lean_object* v_keys_4918_, lean_object* v_a_4919_, lean_object* v_a_4920_, lean_object* v_a_4921_, lean_object* v_a_4922_, lean_object* v_a_4923_){
_start:
{
lean_object* v_res_4924_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_dropKeys(v_00_u03b1_4916_, v_t_4917_, v_keys_4918_, v_a_4919_, v_a_4920_, v_a_4921_, v_a_4922_);
v_res_4924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4924_, 0, _res.v0);
}
lean_dec(v_a_4922_);
lean_dec_ref(v_a_4921_);
lean_dec(v_a_4920_);
lean_dec_ref(v_a_4919_);
return v_res_4924_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0(lean_object* v_00_u03b1_4925_, lean_object* v_x_4926_, lean_object* v_x_4927_, lean_object* v___y_4928_, lean_object* v___y_4929_, lean_object* v___y_4930_, lean_object* v___y_4931_){
_start:
{
return l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v_x_4926_, v_x_4927_, v___y_4928_, v___y_4929_, v___y_4930_, v___y_4931_);
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___boxed(lean_object* v_00_u03b1_4935_, lean_object* v_x_4936_, lean_object* v_x_4937_, lean_object* v___y_4938_, lean_object* v___y_4939_, lean_object* v___y_4940_, lean_object* v___y_4941_, lean_object* v___y_4942_){
_start:
{
lean_object* v_res_4943_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0(v_00_u03b1_4935_, v_x_4936_, v_x_4937_, v___y_4938_, v___y_4939_, v___y_4940_, v___y_4941_);
v_res_4943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4943_, 0, _res.v0);
}
lean_dec(v___y_4941_);
lean_dec_ref(v___y_4940_);
lean_dec(v___y_4939_);
lean_dec_ref(v___y_4938_);
return v_res_4943_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg(lean_object* v_as_4944_, size_t v_sz_4945_, size_t v_i_4946_, lean_object* v_b_4947_, lean_object* v___y_4948_, lean_object* v___y_4949_, lean_object* v___y_4950_, lean_object* v___y_4951_, lean_object* v___y_4952_){
_start:
{
uint8_t v___x_4954_; 
v___x_4954_ = lean_usize_dec_lt(v_i_4946_, v_sz_4945_);
if (v___x_4954_ == 0)
{
uint8_t v_tag_4955_; 
v_tag_4955_ = 0;
struct lean_results_1 _res = {v_b_4947_, v_tag_4955_};
return _res;
}
else
{
lean_object* v_a_4956_; lean_object* v___y_4957_; uint8_t v___y_4958_; 
v_a_4956_ = lean_array_uget_borrowed(v_as_4944_, v_i_4946_);
{
struct lean_results_1 _res = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg(v_a_4956_, v_b_4947_, v___y_4948_, v___y_4949_, v___y_4950_, v___y_4951_, v___y_4952_);
v___y_4957_ = _res.v0;
v___y_4958_ = _res.v1;
}
if (v___y_4958_ == 0)
{
if (lean_obj_tag(v___y_4957_) == 0)
{
lean_object* v_a_4959_; uint8_t v_tag_4960_; 
v_a_4959_ = lean_ctor_get(v___y_4957_, 0);
lean_inc(v_a_4959_);
lean_dec_ref_known(v___y_4957_, 1);
v_tag_4960_ = 0;
struct lean_results_1 _res = {v_a_4959_, v_tag_4960_};
return _res;
}
else
{
lean_object* v_a_4961_; size_t v___x_4962_; size_t v___x_4963_; 
v_a_4961_ = lean_ctor_get(v___y_4957_, 0);
lean_inc(v_a_4961_);
lean_dec_ref_known(v___y_4957_, 1);
v___x_4962_ = ((size_t)1ULL);
v___x_4963_ = lean_usize_add(v_i_4946_, v___x_4962_);
v_i_4946_ = v___x_4963_;
v_b_4947_ = v_a_4961_;
goto _start;
}
}
else
{
uint8_t v_tag_4966_; 
v_tag_4966_ = 1;
struct lean_results_1 _res = {v___y_4957_, v_tag_4966_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(lean_object* v_next_4967_, lean_object* v_a_4968_, lean_object* v_a_4969_, lean_object* v_a_4970_, lean_object* v_a_4971_, lean_object* v_a_4972_){
_start:
{
lean_object* v___x_4974_; uint8_t v___x_4975_; 
v___x_4974_ = lean_unsigned_to_nat(0u);
v___x_4975_ = lean_nat_dec_eq(v_next_4967_, v___x_4974_);
if (v___x_4975_ == 0)
{
lean_object* v___y_4976_; uint8_t v___y_4977_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_next_4967_, v_a_4968_, v_a_4969_, v_a_4970_, v_a_4971_, v_a_4972_);
v___y_4976_ = _res.v0;
v___y_4977_ = _res.v1;
}
if (v___y_4977_ == 0)
{
lean_object* v_snd_4978_; lean_object* v_fst_4979_; lean_object* v_fst_4980_; lean_object* v_snd_4981_; lean_object* v___y_4982_; uint8_t v___y_4983_; 
v_snd_4978_ = lean_ctor_get(v___y_4976_, 1);
lean_inc(v_snd_4978_);
v_fst_4979_ = lean_ctor_get(v___y_4976_, 0);
lean_inc(v_fst_4979_);
lean_dec(v___y_4976_);
v_fst_4980_ = lean_ctor_get(v_snd_4978_, 0);
lean_inc(v_fst_4980_);
v_snd_4981_ = lean_ctor_get(v_snd_4978_, 1);
lean_inc(v_snd_4981_);
lean_dec(v_snd_4978_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(v_fst_4980_, v_a_4968_, v_a_4969_, v_a_4970_, v_a_4971_, v_a_4972_);
v___y_4982_ = _res.v0;
v___y_4983_ = _res.v1;
}
if (v___y_4983_ == 0)
{
lean_object* v_buckets_4984_; lean_object* v___x_4985_; size_t v_sz_4986_; size_t v___x_4987_; lean_object* v___y_4988_; uint8_t v___y_4989_; 
v_buckets_4984_ = lean_ctor_get(v_snd_4981_, 1);
v___x_4985_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v_sz_4986_ = lean_array_size(v_buckets_4984_);
v___x_4987_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg(v_buckets_4984_, v_sz_4986_, v___x_4987_, v___x_4985_, v_a_4968_, v_a_4969_, v_a_4970_, v_a_4971_, v_a_4972_);
v___y_4988_ = _res.v0;
v___y_4989_ = _res.v1;
}
if (v___y_4989_ == 0)
{
lean_object* v___x_4990_; lean_object* v___x_4991_; lean_object* v___x_4992_; lean_object* v___x_4993_; lean_object* v___x_4994_; lean_object* v___x_4995_; uint8_t v_tag_4996_; 
v___x_4990_ = lean_st_ref_take(v_a_4968_);
v___x_4991_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4991_, 0, v___x_4985_);
lean_ctor_set(v___x_4991_, 1, v_fst_4980_);
lean_ctor_set(v___x_4991_, 2, v_snd_4981_);
lean_ctor_set(v___x_4991_, 3, v___x_4985_);
v___x_4992_ = lean_array_set(v___x_4990_, v_next_4967_, v___x_4991_);
v___x_4993_ = lean_st_ref_put(v_a_4968_, v___x_4992_);
v___x_4994_ = l_Array_append___redArg(v_fst_4979_, v___y_4982_);
lean_dec(v___y_4982_);
v___x_4995_ = l_Array_append___redArg(v___x_4994_, v___y_4988_);
lean_dec(v___y_4988_);
v_tag_4996_ = 0;
struct lean_results_1 _res = {v___x_4995_, v_tag_4996_};
return _res;
}
else
{
lean_dec(v___y_4982_);
lean_dec(v_snd_4981_);
lean_dec(v_fst_4980_);
lean_dec(v_fst_4979_);
struct lean_results_1 _res = {v___y_4988_, v___y_4989_};
return _res;
}
}
else
{
lean_dec(v_snd_4981_);
lean_dec(v_fst_4980_);
lean_dec(v_fst_4979_);
struct lean_results_1 _res = {v___y_4982_, v___y_4983_};
return _res;
}
}
else
{
uint8_t v_tag_4997_; 
v_tag_4997_ = 1;
struct lean_results_1 _res = {v___y_4976_, v_tag_4997_};
return _res;
}
}
else
{
lean_object* v___x_4998_; uint8_t v_tag_4999_; 
v___x_4998_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v_tag_4999_ = 0;
struct lean_results_1 _res = {v___x_4998_, v_tag_4999_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg(lean_object* v_a_5000_, lean_object* v_a_5001_, lean_object* v___y_5002_, lean_object* v___y_5003_, lean_object* v___y_5004_, lean_object* v___y_5005_, lean_object* v___y_5006_){
_start:
{
if (!lean_is_scalar(v_a_5000_))
{
lean_object* v_value_5010_; lean_object* v_tail_5011_; lean_object* v___y_5012_; uint8_t v___y_5013_; 
v_value_5010_ = lean_ctor_get(v_a_5000_, 1);
v_tail_5011_ = lean_ctor_get(v_a_5000_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(v_value_5010_, v___y_5002_, v___y_5003_, v___y_5004_, v___y_5005_, v___y_5006_);
v___y_5012_ = _res.v0;
v___y_5013_ = _res.v1;
}
if (v___y_5013_ == 0)
{
lean_object* v___x_5014_; 
v___x_5014_ = l_Array_append___redArg(v_a_5001_, v___y_5012_);
lean_dec(v___y_5012_);
v_a_5000_ = v_tail_5011_;
v_a_5001_ = v___x_5014_;
goto _start;
}
else
{
uint8_t v_tag_5017_; 
lean_dec_ref(v_a_5001_);
v_tag_5017_ = 1;
struct lean_results_1 _res = {v___y_5012_, v_tag_5017_};
return _res;
}
}
else
{
lean_object* v___x_5008_; uint8_t v_tag_5009_; 
v___x_5008_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5008_, 0, v_a_5001_);
v_tag_5009_ = 0;
struct lean_results_1 _res = {v___x_5008_, v_tag_5009_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg___boxed(lean_object* v_a_5018_, lean_object* v_a_5019_, lean_object* v___y_5020_, lean_object* v___y_5021_, lean_object* v___y_5022_, lean_object* v___y_5023_, lean_object* v___y_5024_, lean_object* v___y_5025_){
_start:
{
lean_object* v_res_5026_; 
{
struct lean_results_1 _res = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg(v_a_5018_, v_a_5019_, v___y_5020_, v___y_5021_, v___y_5022_, v___y_5023_, v___y_5024_);
v_res_5026_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5026_, 0, _res.v0);
}
lean_dec(v___y_5024_);
lean_dec_ref(v___y_5023_);
lean_dec(v___y_5022_);
lean_dec_ref(v___y_5021_);
lean_dec(v___y_5020_);
lean_dec(v_a_5018_);
return v_res_5026_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg___boxed(lean_object* v_as_5027_, lean_object* v_sz_5028_, lean_object* v_i_5029_, lean_object* v_b_5030_, lean_object* v___y_5031_, lean_object* v___y_5032_, lean_object* v___y_5033_, lean_object* v___y_5034_, lean_object* v___y_5035_, lean_object* v___y_5036_){
_start:
{
size_t v_sz_boxed_5037_; size_t v_i_boxed_5038_; lean_object* v_res_5039_; 
v_sz_boxed_5037_ = lean_unbox_usize(v_sz_5028_);
lean_dec(v_sz_5028_);
v_i_boxed_5038_ = lean_unbox_usize(v_i_5029_);
lean_dec(v_i_5029_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg(v_as_5027_, v_sz_boxed_5037_, v_i_boxed_5038_, v_b_5030_, v___y_5031_, v___y_5032_, v___y_5033_, v___y_5034_, v___y_5035_);
v_res_5039_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5039_, 0, _res.v0);
}
lean_dec(v___y_5035_);
lean_dec_ref(v___y_5034_);
lean_dec(v___y_5033_);
lean_dec_ref(v___y_5032_);
lean_dec(v___y_5031_);
lean_dec_ref(v_as_5027_);
return v_res_5039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg___boxed(lean_object* v_next_5040_, lean_object* v_a_5041_, lean_object* v_a_5042_, lean_object* v_a_5043_, lean_object* v_a_5044_, lean_object* v_a_5045_, lean_object* v_a_5046_){
_start:
{
lean_object* v_res_5047_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(v_next_5040_, v_a_5041_, v_a_5042_, v_a_5043_, v_a_5044_, v_a_5045_);
v_res_5047_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5047_, 0, _res.v0);
}
lean_dec(v_a_5045_);
lean_dec_ref(v_a_5044_);
lean_dec(v_a_5043_);
lean_dec_ref(v_a_5042_);
lean_dec(v_a_5041_);
lean_dec(v_next_5040_);
return v_res_5047_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_collectSubtreeAux(lean_object* v_00_u03b1_5048_, lean_object* v_next_5049_, lean_object* v_a_5050_, lean_object* v_a_5051_, lean_object* v_a_5052_, lean_object* v_a_5053_, lean_object* v_a_5054_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(v_next_5049_, v_a_5050_, v_a_5051_, v_a_5052_, v_a_5053_, v_a_5054_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___boxed(lean_object* v_00_u03b1_5058_, lean_object* v_next_5059_, lean_object* v_a_5060_, lean_object* v_a_5061_, lean_object* v_a_5062_, lean_object* v_a_5063_, lean_object* v_a_5064_, lean_object* v_a_5065_){
_start:
{
lean_object* v_res_5066_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux(v_00_u03b1_5058_, v_next_5059_, v_a_5060_, v_a_5061_, v_a_5062_, v_a_5063_, v_a_5064_);
v_res_5066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5066_, 0, _res.v0);
}
lean_dec(v_a_5064_);
lean_dec_ref(v_a_5063_);
lean_dec(v_a_5062_);
lean_dec_ref(v_a_5061_);
lean_dec(v_a_5060_);
lean_dec(v_next_5059_);
return v_res_5066_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0(lean_object* v_00_u03b1_5067_, lean_object* v_a_5068_, lean_object* v_a_5069_, lean_object* v___y_5070_, lean_object* v___y_5071_, lean_object* v___y_5072_, lean_object* v___y_5073_, lean_object* v___y_5074_){
_start:
{
return l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg(v_a_5068_, v_a_5069_, v___y_5070_, v___y_5071_, v___y_5072_, v___y_5073_, v___y_5074_);
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___boxed(lean_object* v_00_u03b1_5078_, lean_object* v_a_5079_, lean_object* v_a_5080_, lean_object* v___y_5081_, lean_object* v___y_5082_, lean_object* v___y_5083_, lean_object* v___y_5084_, lean_object* v___y_5085_, lean_object* v___y_5086_){
_start:
{
lean_object* v_res_5087_; 
{
struct lean_results_1 _res = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0(v_00_u03b1_5078_, v_a_5079_, v_a_5080_, v___y_5081_, v___y_5082_, v___y_5083_, v___y_5084_, v___y_5085_);
v_res_5087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5087_, 0, _res.v0);
}
lean_dec(v___y_5085_);
lean_dec_ref(v___y_5084_);
lean_dec(v___y_5083_);
lean_dec_ref(v___y_5082_);
lean_dec(v___y_5081_);
lean_dec(v_a_5079_);
return v_res_5087_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1(lean_object* v_00_u03b1_5088_, lean_object* v_as_5089_, size_t v_sz_5090_, size_t v_i_5091_, lean_object* v_b_5092_, lean_object* v___y_5093_, lean_object* v___y_5094_, lean_object* v___y_5095_, lean_object* v___y_5096_, lean_object* v___y_5097_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg(v_as_5089_, v_sz_5090_, v_i_5091_, v_b_5092_, v___y_5093_, v___y_5094_, v___y_5095_, v___y_5096_, v___y_5097_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___boxed(lean_object* v_00_u03b1_5101_, lean_object* v_as_5102_, lean_object* v_sz_5103_, lean_object* v_i_5104_, lean_object* v_b_5105_, lean_object* v___y_5106_, lean_object* v___y_5107_, lean_object* v___y_5108_, lean_object* v___y_5109_, lean_object* v___y_5110_, lean_object* v___y_5111_){
_start:
{
size_t v_sz_boxed_5112_; size_t v_i_boxed_5113_; lean_object* v_res_5114_; 
v_sz_boxed_5112_ = lean_unbox_usize(v_sz_5103_);
lean_dec(v_sz_5103_);
v_i_boxed_5113_ = lean_unbox_usize(v_i_5104_);
lean_dec(v_i_5104_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1(v_00_u03b1_5101_, v_as_5102_, v_sz_boxed_5112_, v_i_boxed_5113_, v_b_5105_, v___y_5106_, v___y_5107_, v___y_5108_, v___y_5109_, v___y_5110_);
v_res_5114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5114_, 0, _res.v0);
}
lean_dec(v___y_5110_);
lean_dec_ref(v___y_5109_);
lean_dec(v___y_5108_);
lean_dec_ref(v___y_5107_);
lean_dec(v___y_5106_);
lean_dec_ref(v_as_5102_);
return v_res_5114_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_extractKeyAux___redArg(lean_object* v_next_5115_, lean_object* v_rest_5116_, lean_object* v_a_5117_, lean_object* v_a_5118_, lean_object* v_a_5119_, lean_object* v_a_5120_, lean_object* v_a_5121_){
_start:
{
lean_object* v___x_5123_; uint8_t v___x_5124_; 
v___x_5123_ = lean_unsigned_to_nat(0u);
v___x_5124_ = lean_nat_dec_eq(v_next_5115_, v___x_5123_);
if (v___x_5124_ == 0)
{
lean_object* v___y_5125_; uint8_t v___y_5126_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_next_5115_, v_a_5117_, v_a_5118_, v_a_5119_, v_a_5120_, v_a_5121_);
v___y_5125_ = _res.v0;
v___y_5126_ = _res.v1;
}
if (v___y_5126_ == 0)
{
lean_object* v_snd_5127_; 
v_snd_5127_ = lean_ctor_get(v___y_5125_, 1);
lean_inc(v_snd_5127_);
lean_dec(v___y_5125_);
if (!lean_is_scalar(v_rest_5116_))
{
lean_object* v_fst_5130_; lean_object* v_snd_5131_; lean_object* v_head_5132_; lean_object* v_tail_5133_; lean_object* v___x_5134_; uint8_t v___x_5135_; 
lean_dec(v_next_5115_);
v_fst_5130_ = lean_ctor_get(v_snd_5127_, 0);
lean_inc(v_fst_5130_);
v_snd_5131_ = lean_ctor_get(v_snd_5127_, 1);
lean_inc(v_snd_5131_);
lean_dec(v_snd_5127_);
v_head_5132_ = lean_ctor_get(v_rest_5116_, 0);
v_tail_5133_ = lean_ctor_get(v_rest_5116_, 1);
v___x_5134_ = lean_box(3);
v___x_5135_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_head_5132_, v___x_5134_);
if (v___x_5135_ == 0)
{
lean_object* v___x_5136_; 
lean_dec(v_fst_5130_);
v___x_5136_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_snd_5131_, v_head_5132_, v___x_5123_);
lean_dec(v_snd_5131_);
v_next_5115_ = v___x_5136_;
v_rest_5116_ = v_tail_5133_;
goto _start;
}
else
{
lean_dec(v_snd_5131_);
v_next_5115_ = v_fst_5130_;
v_rest_5116_ = v_tail_5133_;
goto _start;
}
}
else
{
lean_object* v___y_5128_; uint8_t v___y_5129_; 
lean_dec(v_snd_5127_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(v_next_5115_, v_a_5117_, v_a_5118_, v_a_5119_, v_a_5120_, v_a_5121_);
v___y_5128_ = _res.v0;
v___y_5129_ = _res.v1;
}
lean_dec(v_next_5115_);
struct lean_results_1 _res = {v___y_5128_, v___y_5129_};
return _res;
}
}
else
{
uint8_t v_tag_5141_; 
lean_dec(v_next_5115_);
v_tag_5141_ = 1;
struct lean_results_1 _res = {v___y_5125_, v_tag_5141_};
return _res;
}
}
else
{
lean_object* v___x_5142_; uint8_t v_tag_5143_; 
lean_dec(v_next_5115_);
v___x_5142_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v_tag_5143_ = 0;
struct lean_results_1 _res = {v___x_5142_, v_tag_5143_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeyAux___redArg___boxed(lean_object* v_next_5144_, lean_object* v_rest_5145_, lean_object* v_a_5146_, lean_object* v_a_5147_, lean_object* v_a_5148_, lean_object* v_a_5149_, lean_object* v_a_5150_, lean_object* v_a_5151_){
_start:
{
lean_object* v_res_5152_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_extractKeyAux___redArg(v_next_5144_, v_rest_5145_, v_a_5146_, v_a_5147_, v_a_5148_, v_a_5149_, v_a_5150_);
v_res_5152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5152_, 0, _res.v0);
}
lean_dec(v_a_5150_);
lean_dec_ref(v_a_5149_);
lean_dec(v_a_5148_);
lean_dec_ref(v_a_5147_);
lean_dec(v_a_5146_);
lean_dec(v_rest_5145_);
return v_res_5152_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_extractKeyAux(lean_object* v_00_u03b1_5153_, lean_object* v_next_5154_, lean_object* v_rest_5155_, lean_object* v_a_5156_, lean_object* v_a_5157_, lean_object* v_a_5158_, lean_object* v_a_5159_, lean_object* v_a_5160_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_extractKeyAux___redArg(v_next_5154_, v_rest_5155_, v_a_5156_, v_a_5157_, v_a_5158_, v_a_5159_, v_a_5160_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeyAux___boxed(lean_object* v_00_u03b1_5164_, lean_object* v_next_5165_, lean_object* v_rest_5166_, lean_object* v_a_5167_, lean_object* v_a_5168_, lean_object* v_a_5169_, lean_object* v_a_5170_, lean_object* v_a_5171_, lean_object* v_a_5172_){
_start:
{
lean_object* v_res_5173_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_extractKeyAux(v_00_u03b1_5164_, v_next_5165_, v_rest_5166_, v_a_5167_, v_a_5168_, v_a_5169_, v_a_5170_, v_a_5171_);
v_res_5173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5173_, 0, _res.v0);
}
lean_dec(v_a_5171_);
lean_dec_ref(v_a_5170_);
lean_dec(v_a_5169_);
lean_dec_ref(v_a_5168_);
lean_dec(v_a_5167_);
lean_dec(v_rest_5166_);
return v_res_5173_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_extractKey___redArg(lean_object* v_t_5174_, lean_object* v_path_5175_, lean_object* v_a_5176_, lean_object* v_a_5177_, lean_object* v_a_5178_, lean_object* v_a_5179_){
_start:
{
if (!lean_is_scalar(v_path_5175_))
{
lean_object* v_head_5184_; lean_object* v_tail_5185_; lean_object* v_roots_5186_; lean_object* v___x_5187_; lean_object* v_idx_5188_; lean_object* v___x_5189_; 
v_head_5184_ = lean_ctor_get(v_path_5175_, 0);
lean_inc(v_head_5184_);
v_tail_5185_ = lean_ctor_get(v_path_5175_, 1);
lean_inc(v_tail_5185_);
lean_dec_ref_known(v_path_5175_, 2);
v_roots_5186_ = lean_ctor_get(v_t_5174_, 1);
v___x_5187_ = lean_unsigned_to_nat(0u);
v_idx_5188_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_roots_5186_, v_head_5184_, v___x_5187_);
lean_dec(v_head_5184_);
v___x_5189_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_extractKeyAux___boxed), 9, 3);
lean_closure_set(v___x_5189_, 0, lean_box(0));
lean_closure_set(v___x_5189_, 1, v_idx_5188_);
lean_closure_set(v___x_5189_, 2, v_tail_5185_);
return l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_t_5174_, v___x_5189_, v_a_5176_, v_a_5177_, v_a_5178_, v_a_5179_);
}
else
{
lean_object* v___x_5181_; lean_object* v___x_5182_; uint8_t v_tag_5183_; 
v___x_5181_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_5182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5182_, 0, v___x_5181_);
lean_ctor_set(v___x_5182_, 1, v_t_5174_);
v_tag_5183_ = 0;
struct lean_results_1 _res = {v___x_5182_, v_tag_5183_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKey___redArg___boxed(lean_object* v_t_5192_, lean_object* v_path_5193_, lean_object* v_a_5194_, lean_object* v_a_5195_, lean_object* v_a_5196_, lean_object* v_a_5197_, lean_object* v_a_5198_){
_start:
{
lean_object* v_res_5199_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_extractKey___redArg(v_t_5192_, v_path_5193_, v_a_5194_, v_a_5195_, v_a_5196_, v_a_5197_);
v_res_5199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5199_, 0, _res.v0);
}
lean_dec(v_a_5197_);
lean_dec_ref(v_a_5196_);
lean_dec(v_a_5195_);
lean_dec_ref(v_a_5194_);
return v_res_5199_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_extractKey(lean_object* v_00_u03b1_5200_, lean_object* v_t_5201_, lean_object* v_path_5202_, lean_object* v_a_5203_, lean_object* v_a_5204_, lean_object* v_a_5205_, lean_object* v_a_5206_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_extractKey___redArg(v_t_5201_, v_path_5202_, v_a_5203_, v_a_5204_, v_a_5205_, v_a_5206_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKey___boxed(lean_object* v_00_u03b1_5210_, lean_object* v_t_5211_, lean_object* v_path_5212_, lean_object* v_a_5213_, lean_object* v_a_5214_, lean_object* v_a_5215_, lean_object* v_a_5216_, lean_object* v_a_5217_){
_start:
{
lean_object* v_res_5218_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_extractKey(v_00_u03b1_5210_, v_t_5211_, v_path_5212_, v_a_5213_, v_a_5214_, v_a_5215_, v_a_5216_);
v_res_5218_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5218_, 0, _res.v0);
}
lean_dec(v_a_5216_);
lean_dec_ref(v_a_5215_);
lean_dec(v_a_5214_);
lean_dec_ref(v_a_5213_);
return v_res_5218_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg(lean_object* v_as_x27_5219_, lean_object* v_b_5220_, lean_object* v___y_5221_, lean_object* v___y_5222_, lean_object* v___y_5223_, lean_object* v___y_5224_){
_start:
{
if (!lean_is_scalar(v_as_x27_5219_))
{
lean_object* v_head_5227_; lean_object* v_tail_5228_; lean_object* v_fst_5229_; lean_object* v_snd_5230_; lean_object* v___y_5231_; uint8_t v___y_5232_; 
v_head_5227_ = lean_ctor_get(v_as_x27_5219_, 0);
v_tail_5228_ = lean_ctor_get(v_as_x27_5219_, 1);
v_fst_5229_ = lean_ctor_get(v_b_5220_, 0);
lean_inc(v_fst_5229_);
v_snd_5230_ = lean_ctor_get(v_b_5220_, 1);
lean_inc(v_snd_5230_);
lean_dec_ref(v_b_5220_);
lean_inc(v_head_5227_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_extractKey___redArg(v_snd_5230_, v_head_5227_, v___y_5221_, v___y_5222_, v___y_5223_, v___y_5224_);
v___y_5231_ = _res.v0;
v___y_5232_ = _res.v1;
}
if (v___y_5232_ == 0)
{
lean_object* v_fst_5233_; lean_object* v_snd_5234_; lean_object* v___x_5236_; uint8_t v_isShared_5237_; uint8_t v_isSharedCheck_5244_; 
v_fst_5233_ = lean_ctor_get(v___y_5231_, 0);
v_snd_5234_ = lean_ctor_get(v___y_5231_, 1);
v_isSharedCheck_5244_ = !lean_is_exclusive(v___y_5231_);
if (v_isSharedCheck_5244_ == 0)
{
v___x_5236_ = v___y_5231_;
v_isShared_5237_ = v_isSharedCheck_5244_;
goto v_resetjp_5235_;
}
else
{
lean_inc(v_snd_5234_);
lean_inc(v_fst_5233_);
lean_dec(v___y_5231_);
v___x_5236_ = lean_box(0);
v_isShared_5237_ = v_isSharedCheck_5244_;
goto v_resetjp_5235_;
}
v_resetjp_5235_:
{
lean_object* v___x_5238_; lean_object* v___x_5240_; 
v___x_5238_ = l_Array_append___redArg(v_fst_5229_, v_fst_5233_);
lean_dec(v_fst_5233_);
if (v_isShared_5237_ == 0)
{
lean_ctor_set(v___x_5236_, 0, v___x_5238_);
v___x_5240_ = v___x_5236_;
goto v_reusejp_5239_;
}
else
{
lean_object* v_reuseFailAlloc_5243_; 
v_reuseFailAlloc_5243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5243_, 0, v___x_5238_);
lean_ctor_set(v_reuseFailAlloc_5243_, 1, v_snd_5234_);
v___x_5240_ = v_reuseFailAlloc_5243_;
goto v_reusejp_5239_;
}
v_reusejp_5239_:
{
v_as_x27_5219_ = v_tail_5228_;
v_b_5220_ = v___x_5240_;
goto _start;
}
}
}
else
{
lean_dec(v_fst_5229_);
struct lean_results_1 _res = {v___y_5231_, v___y_5232_};
return _res;
}
}
else
{
uint8_t v_tag_5226_; 
v_tag_5226_ = 0;
struct lean_results_1 _res = {v_b_5220_, v_tag_5226_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg___boxed(lean_object* v_as_x27_5245_, lean_object* v_b_5246_, lean_object* v___y_5247_, lean_object* v___y_5248_, lean_object* v___y_5249_, lean_object* v___y_5250_, lean_object* v___y_5251_){
_start:
{
lean_object* v_res_5252_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg(v_as_x27_5245_, v_b_5246_, v___y_5247_, v___y_5248_, v___y_5249_, v___y_5250_);
v_res_5252_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5252_, 0, _res.v0);
}
lean_dec(v___y_5250_);
lean_dec_ref(v___y_5249_);
lean_dec(v___y_5248_);
lean_dec_ref(v___y_5247_);
lean_dec(v_as_x27_5245_);
return v_res_5252_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(lean_object* v_t_5253_, lean_object* v_keys_5254_, lean_object* v_a_5255_, lean_object* v_a_5256_, lean_object* v_a_5257_, lean_object* v_a_5258_){
_start:
{
lean_object* v_allExtracted_5260_; lean_object* v___x_5261_; lean_object* v___y_5262_; uint8_t v___y_5263_; 
v_allExtracted_5260_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_5261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5261_, 0, v_allExtracted_5260_);
lean_ctor_set(v___x_5261_, 1, v_t_5253_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg(v_keys_5254_, v___x_5261_, v_a_5255_, v_a_5256_, v_a_5257_, v_a_5258_);
v___y_5262_ = _res.v0;
v___y_5263_ = _res.v1;
}
if (v___y_5263_ == 0)
{
lean_object* v_fst_5264_; lean_object* v_snd_5265_; lean_object* v___x_5267_; uint8_t v_isShared_5268_; uint8_t v_isSharedCheck_5273_; 
v_fst_5264_ = lean_ctor_get(v___y_5262_, 0);
v_snd_5265_ = lean_ctor_get(v___y_5262_, 1);
v_isSharedCheck_5273_ = !lean_is_exclusive(v___y_5262_);
if (v_isSharedCheck_5273_ == 0)
{
v___x_5267_ = v___y_5262_;
v_isShared_5268_ = v_isSharedCheck_5273_;
goto v_resetjp_5266_;
}
else
{
lean_inc(v_snd_5265_);
lean_inc(v_fst_5264_);
lean_dec(v___y_5262_);
v___x_5267_ = lean_box(0);
v_isShared_5268_ = v_isSharedCheck_5273_;
goto v_resetjp_5266_;
}
v_resetjp_5266_:
{
lean_object* v___x_5270_; 
if (v_isShared_5268_ == 0)
{
v___x_5270_ = v___x_5267_;
goto v_reusejp_5269_;
}
else
{
lean_object* v_reuseFailAlloc_5272_; 
v_reuseFailAlloc_5272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5272_, 0, v_fst_5264_);
lean_ctor_set(v_reuseFailAlloc_5272_, 1, v_snd_5265_);
v___x_5270_ = v_reuseFailAlloc_5272_;
goto v_reusejp_5269_;
}
v_reusejp_5269_:
{
uint8_t v_tag_5271_; 
v_tag_5271_ = 0;
struct lean_results_1 _res = {v___x_5270_, v_tag_5271_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_5262_, v___y_5263_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeys___redArg___boxed(lean_object* v_t_5274_, lean_object* v_keys_5275_, lean_object* v_a_5276_, lean_object* v_a_5277_, lean_object* v_a_5278_, lean_object* v_a_5279_, lean_object* v_a_5280_){
_start:
{
lean_object* v_res_5281_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(v_t_5274_, v_keys_5275_, v_a_5276_, v_a_5277_, v_a_5278_, v_a_5279_);
v_res_5281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5281_, 0, _res.v0);
}
lean_dec(v_a_5279_);
lean_dec_ref(v_a_5278_);
lean_dec(v_a_5277_);
lean_dec_ref(v_a_5276_);
lean_dec(v_keys_5275_);
return v_res_5281_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_extractKeys(lean_object* v_00_u03b1_5282_, lean_object* v_t_5283_, lean_object* v_keys_5284_, lean_object* v_a_5285_, lean_object* v_a_5286_, lean_object* v_a_5287_, lean_object* v_a_5288_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(v_t_5283_, v_keys_5284_, v_a_5285_, v_a_5286_, v_a_5287_, v_a_5288_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeys___boxed(lean_object* v_00_u03b1_5292_, lean_object* v_t_5293_, lean_object* v_keys_5294_, lean_object* v_a_5295_, lean_object* v_a_5296_, lean_object* v_a_5297_, lean_object* v_a_5298_, lean_object* v_a_5299_){
_start:
{
lean_object* v_res_5300_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_extractKeys(v_00_u03b1_5292_, v_t_5293_, v_keys_5294_, v_a_5295_, v_a_5296_, v_a_5297_, v_a_5298_);
v_res_5300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5300_, 0, _res.v0);
}
lean_dec(v_a_5298_);
lean_dec_ref(v_a_5297_);
lean_dec(v_a_5296_);
lean_dec_ref(v_a_5295_);
lean_dec(v_keys_5294_);
return v_res_5300_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0(lean_object* v_00_u03b1_5301_, lean_object* v_as_5302_, lean_object* v_as_x27_5303_, lean_object* v_b_5304_, lean_object* v_a_5305_, lean_object* v___y_5306_, lean_object* v___y_5307_, lean_object* v___y_5308_, lean_object* v___y_5309_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg(v_as_x27_5303_, v_b_5304_, v___y_5306_, v___y_5307_, v___y_5308_, v___y_5309_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___boxed(lean_object* v_00_u03b1_5313_, lean_object* v_as_5314_, lean_object* v_as_x27_5315_, lean_object* v_b_5316_, lean_object* v_a_5317_, lean_object* v___y_5318_, lean_object* v___y_5319_, lean_object* v___y_5320_, lean_object* v___y_5321_, lean_object* v___y_5322_){
_start:
{
lean_object* v_res_5323_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0(v_00_u03b1_5313_, v_as_5314_, v_as_x27_5315_, v_b_5316_, v_a_5317_, v___y_5318_, v___y_5319_, v___y_5320_, v___y_5321_);
v_res_5323_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5323_, 0, _res.v0);
}
lean_dec(v___y_5321_);
lean_dec_ref(v___y_5320_);
lean_dec(v___y_5319_);
lean_dec_ref(v___y_5318_);
lean_dec(v_as_x27_5315_);
lean_dec(v_as_5314_);
return v_res_5323_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1(void){
_start:
{
lean_object* v___x_5325_; lean_object* v___x_5326_; 
v___x_5325_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__0));
v___x_5326_ = l_Lean_stringToMessageData(v___x_5325_);
return v___x_5326_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3(void){
_start:
{
lean_object* v___x_5328_; lean_object* v___x_5329_; 
v___x_5328_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__2));
v___x_5329_ = l_Lean_stringToMessageData(v___x_5328_);
return v___x_5329_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5(void){
_start:
{
lean_object* v___x_5331_; lean_object* v___x_5332_; 
v___x_5331_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__4));
v___x_5332_ = l_Lean_stringToMessageData(v___x_5331_);
return v___x_5332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg(lean_object* v_inst_5333_, lean_object* v_inst_5334_, lean_object* v_inst_5335_, lean_object* v_inst_5336_, lean_object* v_f_5337_){
_start:
{
lean_object* v_module_5338_; lean_object* v_const_5339_; lean_object* v_exception_5340_; lean_object* v___x_5341_; lean_object* v___x_5342_; lean_object* v___x_5343_; lean_object* v___x_5344_; lean_object* v___x_5345_; lean_object* v___x_5346_; lean_object* v___x_5347_; lean_object* v___x_5348_; lean_object* v___x_5349_; lean_object* v___x_5350_; lean_object* v___x_5351_; lean_object* v___x_5352_; 
v_module_5338_ = lean_ctor_get(v_f_5337_, 0);
lean_inc(v_module_5338_);
v_const_5339_ = lean_ctor_get(v_f_5337_, 1);
lean_inc(v_const_5339_);
v_exception_5340_ = lean_ctor_get(v_f_5337_, 2);
lean_inc_ref(v_exception_5340_);
lean_dec_ref(v_f_5337_);
v___x_5341_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1);
v___x_5342_ = l_Lean_MessageData_ofName(v_const_5339_);
v___x_5343_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5343_, 0, v___x_5341_);
lean_ctor_set(v___x_5343_, 1, v___x_5342_);
v___x_5344_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3);
v___x_5345_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5345_, 0, v___x_5343_);
lean_ctor_set(v___x_5345_, 1, v___x_5344_);
v___x_5346_ = l_Lean_MessageData_ofName(v_module_5338_);
v___x_5347_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5347_, 0, v___x_5345_);
lean_ctor_set(v___x_5347_, 1, v___x_5346_);
v___x_5348_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5);
v___x_5349_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5349_, 0, v___x_5347_);
lean_ctor_set(v___x_5349_, 1, v___x_5348_);
v___x_5350_ = l_Lean_Exception_toMessageData(v_exception_5340_);
lean_dec_ref(v_exception_5340_);
v___x_5351_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5351_, 0, v___x_5349_);
lean_ctor_set(v___x_5351_, 1, v___x_5350_);
v___x_5352_ = l_Lean_logError___redArg(v_inst_5333_, v_inst_5334_, v_inst_5335_, v_inst_5336_, v___x_5351_);
return v___x_5352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure(lean_object* v_m_5353_, lean_object* v_inst_5354_, lean_object* v_inst_5355_, lean_object* v_inst_5356_, lean_object* v_inst_5357_, lean_object* v_f_5358_){
_start:
{
lean_object* v___x_5359_; 
v___x_5359_ = l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg(v_inst_5354_, v_inst_5355_, v_inst_5356_, v_inst_5357_, v_f_5358_);
return v___x_5359_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg___lam__0(lean_object* v_tasks_5360_, lean_object* v_toPure_5361_, lean_object* v_t_5362_){
_start:
{
lean_object* v___x_5363_; lean_object* v___x_5364_; 
v___x_5363_ = lean_array_push(v_tasks_5360_, v_t_5362_);
v___x_5364_ = lean_apply_2(v_toPure_5361_, lean_box(0), v___x_5363_);
return v___x_5364_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg(lean_object* v_inst_5365_, lean_object* v_inst_5366_, lean_object* v_cctx_5367_, lean_object* v_env_5368_, lean_object* v_act_5369_, lean_object* v_constantsPerTask_5370_, lean_object* v_n_5371_, lean_object* v_ngen_5372_, lean_object* v_tasks_5373_, lean_object* v_start_5374_, lean_object* v_cnt_5375_, lean_object* v_idx_5376_){
_start:
{
lean_object* v___x_5377_; lean_object* v_toApplicative_5378_; lean_object* v_moduleData_5379_; lean_object* v_toBind_5380_; lean_object* v_toPure_5381_; lean_object* v___x_5382_; uint8_t v___x_5383_; 
v___x_5377_ = l_Lean_Environment_header(v_env_5368_);
v_toApplicative_5378_ = lean_ctor_get(v_inst_5365_, 0);
v_moduleData_5379_ = lean_ctor_get(v___x_5377_, 7);
lean_inc_ref(v_moduleData_5379_);
lean_dec_ref(v___x_5377_);
v_toBind_5380_ = lean_ctor_get(v_inst_5365_, 1);
v_toPure_5381_ = lean_ctor_get(v_toApplicative_5378_, 1);
v___x_5382_ = lean_array_get_size(v_moduleData_5379_);
v___x_5383_ = lean_nat_dec_lt(v_idx_5376_, v___x_5382_);
if (v___x_5383_ == 0)
{
uint8_t v___x_5384_; 
lean_inc(v_toPure_5381_);
lean_inc(v_toBind_5380_);
lean_dec_ref(v_moduleData_5379_);
lean_dec(v_idx_5376_);
lean_dec(v_cnt_5375_);
lean_dec(v_constantsPerTask_5370_);
lean_dec_ref(v_inst_5365_);
v___x_5384_ = lean_nat_dec_lt(v_start_5374_, v_n_5371_);
if (v___x_5384_ == 0)
{
lean_object* v___x_5385_; 
lean_dec(v_toBind_5380_);
lean_dec(v_start_5374_);
lean_dec_ref(v_ngen_5372_);
lean_dec(v_n_5371_);
lean_dec_ref(v_act_5369_);
lean_dec_ref(v_env_5368_);
lean_dec_ref(v_cctx_5367_);
lean_dec(v_inst_5366_);
v___x_5385_ = lean_apply_2(v_toPure_5381_, lean_box(0), v_tasks_5373_);
return v___x_5385_;
}
else
{
lean_object* v_namePrefix_5386_; lean_object* v_idx_5387_; lean_object* v___x_5389_; uint8_t v_isShared_5390_; uint8_t v_isSharedCheck_5402_; 
v_namePrefix_5386_ = lean_ctor_get(v_ngen_5372_, 0);
v_idx_5387_ = lean_ctor_get(v_ngen_5372_, 1);
v_isSharedCheck_5402_ = !lean_is_exclusive(v_ngen_5372_);
if (v_isSharedCheck_5402_ == 0)
{
v___x_5389_ = v_ngen_5372_;
v_isShared_5390_ = v_isSharedCheck_5402_;
goto v_resetjp_5388_;
}
else
{
lean_inc(v_idx_5387_);
lean_inc(v_namePrefix_5386_);
lean_dec(v_ngen_5372_);
v___x_5389_ = lean_box(0);
v_isShared_5390_ = v_isSharedCheck_5402_;
goto v_resetjp_5388_;
}
v_resetjp_5388_:
{
lean_object* v___f_5391_; lean_object* v___x_5392_; lean_object* v___x_5393_; lean_object* v___x_5395_; 
v___f_5391_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg___lam__0), 3, 2);
lean_closure_set(v___f_5391_, 0, v_tasks_5373_);
lean_closure_set(v___f_5391_, 1, v_toPure_5381_);
v___x_5392_ = l_Lean_Name_num___override(v_namePrefix_5386_, v_idx_5387_);
v___x_5393_ = lean_unsigned_to_nat(1u);
if (v_isShared_5390_ == 0)
{
lean_ctor_set(v___x_5389_, 1, v___x_5393_);
lean_ctor_set(v___x_5389_, 0, v___x_5392_);
v___x_5395_ = v___x_5389_;
goto v_reusejp_5394_;
}
else
{
lean_object* v_reuseFailAlloc_5401_; 
v_reuseFailAlloc_5401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5401_, 0, v___x_5392_);
lean_ctor_set(v_reuseFailAlloc_5401_, 1, v___x_5393_);
v___x_5395_ = v_reuseFailAlloc_5401_;
goto v_reusejp_5394_;
}
v_reusejp_5394_:
{
lean_object* v___x_5396_; lean_object* v___x_5397_; lean_object* v___x_5398_; lean_object* v___x_5399_; lean_object* v___x_5400_; 
v___x_5396_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___boxed), 8, 7);
lean_closure_set(v___x_5396_, 0, lean_box(0));
lean_closure_set(v___x_5396_, 1, v_cctx_5367_);
lean_closure_set(v___x_5396_, 2, v___x_5395_);
lean_closure_set(v___x_5396_, 3, v_env_5368_);
lean_closure_set(v___x_5396_, 4, v_act_5369_);
lean_closure_set(v___x_5396_, 5, v_start_5374_);
lean_closure_set(v___x_5396_, 6, v_n_5371_);
v___x_5397_ = lean_unsigned_to_nat(0u);
v___x_5398_ = lean_alloc_closure((void*)(l_BaseIO_asTask___boxed), 4, 3);
lean_closure_set(v___x_5398_, 0, lean_box(0));
lean_closure_set(v___x_5398_, 1, v___x_5396_);
lean_closure_set(v___x_5398_, 2, v___x_5397_);
v___x_5399_ = lean_apply_2(v_inst_5366_, lean_box(0), v___x_5398_);
v___x_5400_ = lean_apply_4(v_toBind_5380_, lean_box(0), lean_box(0), v___x_5399_, v___f_5391_);
return v___x_5400_;
}
}
}
}
else
{
lean_object* v_mdata_5403_; lean_object* v_constants_5404_; lean_object* v___x_5405_; lean_object* v_cnt_5406_; uint8_t v___x_5407_; 
v_mdata_5403_ = lean_array_fget(v_moduleData_5379_, v_idx_5376_);
lean_dec_ref(v_moduleData_5379_);
v_constants_5404_ = lean_ctor_get(v_mdata_5403_, 2);
lean_inc_ref(v_constants_5404_);
lean_dec(v_mdata_5403_);
v___x_5405_ = lean_array_get_size(v_constants_5404_);
lean_dec_ref(v_constants_5404_);
v_cnt_5406_ = lean_nat_add(v_cnt_5375_, v___x_5405_);
lean_dec(v_cnt_5375_);
v___x_5407_ = lean_nat_dec_lt(v_constantsPerTask_5370_, v_cnt_5406_);
if (v___x_5407_ == 0)
{
lean_object* v___x_5408_; lean_object* v___x_5409_; 
v___x_5408_ = lean_unsigned_to_nat(1u);
v___x_5409_ = lean_nat_add(v_idx_5376_, v___x_5408_);
lean_dec(v_idx_5376_);
v_cnt_5375_ = v_cnt_5406_;
v_idx_5376_ = v___x_5409_;
goto _start;
}
else
{
lean_object* v_namePrefix_5411_; lean_object* v_idx_5412_; lean_object* v___x_5414_; uint8_t v_isShared_5415_; uint8_t v_isSharedCheck_5430_; 
lean_inc(v_toBind_5380_);
lean_dec(v_cnt_5406_);
v_namePrefix_5411_ = lean_ctor_get(v_ngen_5372_, 0);
v_idx_5412_ = lean_ctor_get(v_ngen_5372_, 1);
v_isSharedCheck_5430_ = !lean_is_exclusive(v_ngen_5372_);
if (v_isSharedCheck_5430_ == 0)
{
v___x_5414_ = v_ngen_5372_;
v_isShared_5415_ = v_isSharedCheck_5430_;
goto v_resetjp_5413_;
}
else
{
lean_inc(v_idx_5412_);
lean_inc(v_namePrefix_5411_);
lean_dec(v_ngen_5372_);
v___x_5414_ = lean_box(0);
v_isShared_5415_ = v_isSharedCheck_5430_;
goto v_resetjp_5413_;
}
v_resetjp_5413_:
{
lean_object* v___x_5416_; lean_object* v___x_5417_; lean_object* v___x_5419_; 
lean_inc(v_idx_5412_);
lean_inc(v_namePrefix_5411_);
v___x_5416_ = l_Lean_Name_num___override(v_namePrefix_5411_, v_idx_5412_);
v___x_5417_ = lean_unsigned_to_nat(1u);
if (v_isShared_5415_ == 0)
{
lean_ctor_set(v___x_5414_, 1, v___x_5417_);
lean_ctor_set(v___x_5414_, 0, v___x_5416_);
v___x_5419_ = v___x_5414_;
goto v_reusejp_5418_;
}
else
{
lean_object* v_reuseFailAlloc_5429_; 
v_reuseFailAlloc_5429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5429_, 0, v___x_5416_);
lean_ctor_set(v_reuseFailAlloc_5429_, 1, v___x_5417_);
v___x_5419_ = v_reuseFailAlloc_5429_;
goto v_reusejp_5418_;
}
v_reusejp_5418_:
{
lean_object* v___x_5420_; lean_object* v___x_5421_; lean_object* v___x_5422_; lean_object* v___f_5423_; lean_object* v___x_5424_; lean_object* v___x_5425_; lean_object* v___x_5426_; lean_object* v___x_5427_; lean_object* v___x_5428_; 
v___x_5420_ = lean_nat_add(v_idx_5412_, v___x_5417_);
lean_dec(v_idx_5412_);
v___x_5421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5421_, 0, v_namePrefix_5411_);
lean_ctor_set(v___x_5421_, 1, v___x_5420_);
v___x_5422_ = lean_nat_add(v_idx_5376_, v___x_5417_);
lean_dec(v_idx_5376_);
lean_inc(v___x_5422_);
lean_inc_ref(v_act_5369_);
lean_inc_ref(v_env_5368_);
lean_inc_ref(v_cctx_5367_);
lean_inc(v_inst_5366_);
v___f_5423_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg___lam__1), 11, 10);
lean_closure_set(v___f_5423_, 0, v_tasks_5373_);
lean_closure_set(v___f_5423_, 1, v_inst_5365_);
lean_closure_set(v___f_5423_, 2, v_inst_5366_);
lean_closure_set(v___f_5423_, 3, v_cctx_5367_);
lean_closure_set(v___f_5423_, 4, v_env_5368_);
lean_closure_set(v___f_5423_, 5, v_act_5369_);
lean_closure_set(v___f_5423_, 6, v_constantsPerTask_5370_);
lean_closure_set(v___f_5423_, 7, v_n_5371_);
lean_closure_set(v___f_5423_, 8, v___x_5421_);
lean_closure_set(v___f_5423_, 9, v___x_5422_);
v___x_5424_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___boxed), 8, 7);
lean_closure_set(v___x_5424_, 0, lean_box(0));
lean_closure_set(v___x_5424_, 1, v_cctx_5367_);
lean_closure_set(v___x_5424_, 2, v___x_5419_);
lean_closure_set(v___x_5424_, 3, v_env_5368_);
lean_closure_set(v___x_5424_, 4, v_act_5369_);
lean_closure_set(v___x_5424_, 5, v_start_5374_);
lean_closure_set(v___x_5424_, 6, v___x_5422_);
v___x_5425_ = lean_unsigned_to_nat(0u);
v___x_5426_ = lean_alloc_closure((void*)(l_BaseIO_asTask___boxed), 4, 3);
lean_closure_set(v___x_5426_, 0, lean_box(0));
lean_closure_set(v___x_5426_, 1, v___x_5424_);
lean_closure_set(v___x_5426_, 2, v___x_5425_);
v___x_5427_ = lean_apply_2(v_inst_5366_, lean_box(0), v___x_5426_);
v___x_5428_ = lean_apply_4(v_toBind_5380_, lean_box(0), lean_box(0), v___x_5427_, v___f_5423_);
return v___x_5428_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg___lam__1(lean_object* v_tasks_5431_, lean_object* v_inst_5432_, lean_object* v_inst_5433_, lean_object* v_cctx_5434_, lean_object* v_env_5435_, lean_object* v_act_5436_, lean_object* v_constantsPerTask_5437_, lean_object* v_n_5438_, lean_object* v___x_5439_, lean_object* v___x_5440_, lean_object* v_t_5441_){
_start:
{
lean_object* v___x_5442_; lean_object* v___x_5443_; lean_object* v___x_5444_; 
v___x_5442_ = lean_array_push(v_tasks_5431_, v_t_5441_);
v___x_5443_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_5440_);
v___x_5444_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg(v_inst_5432_, v_inst_5433_, v_cctx_5434_, v_env_5435_, v_act_5436_, v_constantsPerTask_5437_, v_n_5438_, v___x_5439_, v___x_5442_, v___x_5440_, v___x_5443_, v___x_5440_);
return v___x_5444_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go(lean_object* v_m_5445_, lean_object* v_00_u03b1_5446_, lean_object* v_inst_5447_, lean_object* v_inst_5448_, lean_object* v_cctx_5449_, lean_object* v_env_5450_, lean_object* v_act_5451_, lean_object* v_constantsPerTask_5452_, lean_object* v_n_5453_, lean_object* v_ngen_5454_, lean_object* v_tasks_5455_, lean_object* v_start_5456_, lean_object* v_cnt_5457_, lean_object* v_idx_5458_){
_start:
{
lean_object* v___x_5459_; 
v___x_5459_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg(v_inst_5447_, v_inst_5448_, v_cctx_5449_, v_env_5450_, v_act_5451_, v_constantsPerTask_5452_, v_n_5453_, v_ngen_5454_, v_tasks_5455_, v_start_5456_, v_cnt_5457_, v_idx_5458_);
return v___x_5459_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__0(lean_object* v_inst_5460_, lean_object* v_inst_5461_, lean_object* v_inst_5462_, lean_object* v_inst_5463_, lean_object* v_x_5464_, lean_object* v___y_5465_){
_start:
{
lean_object* v___x_5466_; 
v___x_5466_ = l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg(v_inst_5460_, v_inst_5461_, v_inst_5462_, v_inst_5463_, v___y_5465_);
return v___x_5466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__1(lean_object* v_tree_5467_, lean_object* v_toPure_5468_, lean_object* v_____r_5469_){
_start:
{
lean_object* v___x_5470_; lean_object* v___x_5471_; 
v___x_5470_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(v_tree_5467_);
v___x_5471_ = lean_apply_2(v_toPure_5468_, lean_box(0), v___x_5470_);
return v___x_5471_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__2(lean_object* v___x_5472_, lean_object* v___x_5473_, lean_object* v_toPure_5474_, lean_object* v_toBind_5475_, lean_object* v_inst_5476_, lean_object* v___f_5477_, lean_object* v_tasks_5478_){
_start:
{
lean_object* v___x_5479_; lean_object* v___x_5480_; lean_object* v___x_5481_; lean_object* v___x_5482_; lean_object* v___x_5483_; lean_object* v_r_5484_; lean_object* v_tree_5485_; lean_object* v_errors_5486_; lean_object* v___f_5487_; lean_object* v___x_5488_; lean_object* v___x_5489_; uint8_t v___x_5490_; 
v___x_5479_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1);
lean_inc(v___x_5472_);
v___x_5480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5480_, 0, v___x_5472_);
lean_ctor_set(v___x_5480_, 1, v___x_5479_);
v___x_5481_ = lean_mk_empty_array_with_capacity(v___x_5472_);
lean_inc_ref(v___x_5481_);
v___x_5482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5482_, 0, v___x_5480_);
lean_ctor_set(v___x_5482_, 1, v___x_5481_);
v___x_5483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5483_, 0, v___x_5482_);
lean_ctor_set(v___x_5483_, 1, v___x_5481_);
v_r_5484_ = l_Lean_Meta_LazyDiscrTree_combineGet___redArg(v___x_5473_, v___x_5483_, v_tasks_5478_);
v_tree_5485_ = lean_ctor_get(v_r_5484_, 0);
lean_inc_ref(v_tree_5485_);
v_errors_5486_ = lean_ctor_get(v_r_5484_, 1);
lean_inc_ref(v_errors_5486_);
lean_dec(v_r_5484_);
lean_inc(v_toPure_5474_);
v___f_5487_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__1), 3, 2);
lean_closure_set(v___f_5487_, 0, v_tree_5485_);
lean_closure_set(v___f_5487_, 1, v_toPure_5474_);
v___x_5488_ = lean_array_get_size(v_errors_5486_);
v___x_5489_ = lean_box(0);
v___x_5490_ = lean_nat_dec_lt(v___x_5472_, v___x_5488_);
lean_dec(v___x_5472_);
if (v___x_5490_ == 0)
{
lean_object* v___x_5491_; lean_object* v___x_5492_; 
lean_dec_ref(v_errors_5486_);
lean_dec(v___f_5477_);
lean_dec_ref(v_inst_5476_);
v___x_5491_ = lean_apply_2(v_toPure_5474_, lean_box(0), v___x_5489_);
v___x_5492_ = lean_apply_4(v_toBind_5475_, lean_box(0), lean_box(0), v___x_5491_, v___f_5487_);
return v___x_5492_;
}
else
{
size_t v___x_5493_; size_t v___x_5494_; lean_object* v___x_5495_; lean_object* v___x_5496_; 
lean_dec(v_toPure_5474_);
v___x_5493_ = ((size_t)0ULL);
v___x_5494_ = lean_usize_of_nat(v___x_5488_);
v___x_5495_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_5476_, v___f_5477_, v_errors_5486_, v___x_5493_, v___x_5494_, v___x_5489_);
v___x_5496_ = lean_apply_4(v_toBind_5475_, lean_box(0), lean_box(0), v___x_5495_, v___f_5487_);
return v___x_5496_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg(lean_object* v_inst_5499_, lean_object* v_inst_5500_, lean_object* v_inst_5501_, lean_object* v_inst_5502_, lean_object* v_inst_5503_, lean_object* v_cctx_5504_, lean_object* v_ngen_5505_, lean_object* v_env_5506_, lean_object* v_act_5507_, lean_object* v_constantsPerTask_5508_){
_start:
{
lean_object* v___x_5509_; lean_object* v_moduleData_5510_; lean_object* v_toApplicative_5511_; lean_object* v_toBind_5512_; lean_object* v_n_5513_; lean_object* v___x_5514_; lean_object* v___x_5515_; lean_object* v___x_5516_; lean_object* v_toPure_5517_; lean_object* v___f_5518_; lean_object* v___x_5519_; lean_object* v___f_5520_; lean_object* v___x_5521_; 
v___x_5509_ = l_Lean_Environment_header(v_env_5506_);
v_moduleData_5510_ = lean_ctor_get(v___x_5509_, 7);
lean_inc_ref(v_moduleData_5510_);
lean_dec_ref(v___x_5509_);
v_toApplicative_5511_ = lean_ctor_get(v_inst_5499_, 0);
v_toBind_5512_ = lean_ctor_get(v_inst_5499_, 1);
lean_inc_n(v_toBind_5512_, 2);
v_n_5513_ = lean_array_get_size(v_moduleData_5510_);
lean_dec_ref(v_moduleData_5510_);
v___x_5514_ = lean_unsigned_to_nat(0u);
v___x_5515_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___closed__0));
lean_inc_ref_n(v_inst_5499_, 2);
v___x_5516_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg(v_inst_5499_, v_inst_5503_, v_cctx_5504_, v_env_5506_, v_act_5507_, v_constantsPerTask_5508_, v_n_5513_, v_ngen_5505_, v___x_5515_, v___x_5514_, v___x_5514_, v___x_5514_);
v_toPure_5517_ = lean_ctor_get(v_toApplicative_5511_, 1);
lean_inc(v_toPure_5517_);
v___f_5518_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__0), 6, 4);
lean_closure_set(v___f_5518_, 0, v_inst_5499_);
lean_closure_set(v___f_5518_, 1, v_inst_5500_);
lean_closure_set(v___f_5518_, 2, v_inst_5501_);
lean_closure_set(v___f_5518_, 3, v_inst_5502_);
v___x_5519_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg___closed__0));
v___f_5520_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__2), 7, 6);
lean_closure_set(v___f_5520_, 0, v___x_5514_);
lean_closure_set(v___f_5520_, 1, v___x_5519_);
lean_closure_set(v___f_5520_, 2, v_toPure_5517_);
lean_closure_set(v___f_5520_, 3, v_toBind_5512_);
lean_closure_set(v___f_5520_, 4, v_inst_5499_);
lean_closure_set(v___f_5520_, 5, v___f_5518_);
v___x_5521_ = lean_apply_4(v_toBind_5512_, lean_box(0), lean_box(0), v___x_5516_, v___f_5520_);
return v___x_5521_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree(lean_object* v_m_5522_, lean_object* v_00_u03b1_5523_, lean_object* v_inst_5524_, lean_object* v_inst_5525_, lean_object* v_inst_5526_, lean_object* v_inst_5527_, lean_object* v_inst_5528_, lean_object* v_cctx_5529_, lean_object* v_ngen_5530_, lean_object* v_env_5531_, lean_object* v_act_5532_, lean_object* v_constantsPerTask_5533_){
_start:
{
lean_object* v___x_5534_; 
v___x_5534_ = l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg(v_inst_5524_, v_inst_5525_, v_inst_5526_, v_inst_5527_, v_inst_5528_, v_cctx_5529_, v_ngen_5530_, v_env_5531_, v_act_5532_, v_constantsPerTask_5533_);
return v___x_5534_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__0(void){
_start:
{
lean_object* v___x_5535_; lean_object* v___x_5536_; lean_object* v___x_5537_; 
v___x_5535_ = lean_box(0);
v___x_5536_ = lean_unsigned_to_nat(16u);
v___x_5537_ = lean_mk_array(v___x_5536_, v___x_5535_);
return v___x_5537_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__1(void){
_start:
{
lean_object* v___x_5538_; lean_object* v___x_5539_; lean_object* v___x_5540_; 
v___x_5538_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__0, &l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__0);
v___x_5539_ = lean_unsigned_to_nat(0u);
v___x_5540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5540_, 0, v___x_5539_);
lean_ctor_set(v___x_5540_, 1, v___x_5538_);
return v___x_5540_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createTreeCtx(lean_object* v_ctx_5541_){
_start:
{
lean_object* v_toCold_5542_; lean_object* v_ref_5543_; lean_object* v___x_5545_; uint8_t v_isShared_5546_; uint8_t v_isSharedCheck_5578_; 
v_toCold_5542_ = lean_ctor_get(v_ctx_5541_, 0);
v_ref_5543_ = lean_ctor_get(v_ctx_5541_, 2);
v_isSharedCheck_5578_ = !lean_is_exclusive(v_ctx_5541_);
if (v_isSharedCheck_5578_ == 0)
{
lean_object* v_unused_5579_; 
v_unused_5579_ = lean_ctor_get(v_ctx_5541_, 1);
lean_dec(v_unused_5579_);
v___x_5545_ = v_ctx_5541_;
v_isShared_5546_ = v_isSharedCheck_5578_;
goto v_resetjp_5544_;
}
else
{
lean_inc(v_ref_5543_);
lean_inc(v_toCold_5542_);
lean_dec(v_ctx_5541_);
v___x_5545_ = lean_box(0);
v_isShared_5546_ = v_isSharedCheck_5578_;
goto v_resetjp_5544_;
}
v_resetjp_5544_:
{
lean_object* v_fileName_5547_; lean_object* v_fileMap_5548_; lean_object* v_options_5549_; lean_object* v_maxRecDepth_5550_; lean_object* v___x_5552_; uint8_t v_isShared_5553_; uint8_t v_isSharedCheck_5569_; 
v_fileName_5547_ = lean_ctor_get(v_toCold_5542_, 0);
v_fileMap_5548_ = lean_ctor_get(v_toCold_5542_, 1);
v_options_5549_ = lean_ctor_get(v_toCold_5542_, 2);
v_maxRecDepth_5550_ = lean_ctor_get(v_toCold_5542_, 3);
v_isSharedCheck_5569_ = !lean_is_exclusive(v_toCold_5542_);
if (v_isSharedCheck_5569_ == 0)
{
lean_object* v_unused_5570_; lean_object* v_unused_5571_; lean_object* v_unused_5572_; lean_object* v_unused_5573_; lean_object* v_unused_5574_; lean_object* v_unused_5575_; lean_object* v_unused_5576_; lean_object* v_unused_5577_; 
v_unused_5570_ = lean_ctor_get(v_toCold_5542_, 11);
lean_dec(v_unused_5570_);
v_unused_5571_ = lean_ctor_get(v_toCold_5542_, 10);
lean_dec(v_unused_5571_);
v_unused_5572_ = lean_ctor_get(v_toCold_5542_, 9);
lean_dec(v_unused_5572_);
v_unused_5573_ = lean_ctor_get(v_toCold_5542_, 8);
lean_dec(v_unused_5573_);
v_unused_5574_ = lean_ctor_get(v_toCold_5542_, 7);
lean_dec(v_unused_5574_);
v_unused_5575_ = lean_ctor_get(v_toCold_5542_, 6);
lean_dec(v_unused_5575_);
v_unused_5576_ = lean_ctor_get(v_toCold_5542_, 5);
lean_dec(v_unused_5576_);
v_unused_5577_ = lean_ctor_get(v_toCold_5542_, 4);
lean_dec(v_unused_5577_);
v___x_5552_ = v_toCold_5542_;
v_isShared_5553_ = v_isSharedCheck_5569_;
goto v_resetjp_5551_;
}
else
{
lean_inc(v_maxRecDepth_5550_);
lean_inc(v_options_5549_);
lean_inc(v_fileMap_5548_);
lean_inc(v_fileName_5547_);
lean_dec(v_toCold_5542_);
v___x_5552_ = lean_box(0);
v_isShared_5553_ = v_isSharedCheck_5569_;
goto v_resetjp_5551_;
}
v_resetjp_5551_:
{
lean_object* v___x_5554_; lean_object* v___x_5555_; lean_object* v___x_5556_; lean_object* v___x_5557_; lean_object* v___x_5558_; lean_object* v___x_5559_; lean_object* v___x_5561_; 
v___x_5554_ = lean_box(0);
v___x_5555_ = lean_box(0);
v___x_5556_ = lean_unsigned_to_nat(0u);
v___x_5557_ = l_Lean_firstFrontendMacroScope;
v___x_5558_ = lean_box(0);
v___x_5559_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__1, &l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__1);
lean_inc_ref(v_options_5549_);
if (v_isShared_5553_ == 0)
{
lean_ctor_set(v___x_5552_, 11, v___x_5559_);
lean_ctor_set(v___x_5552_, 10, v___x_5558_);
lean_ctor_set(v___x_5552_, 9, v___x_5557_);
lean_ctor_set(v___x_5552_, 8, v___x_5554_);
lean_ctor_set(v___x_5552_, 7, v___x_5556_);
lean_ctor_set(v___x_5552_, 6, v___x_5556_);
lean_ctor_set(v___x_5552_, 5, v___x_5555_);
lean_ctor_set(v___x_5552_, 4, v___x_5554_);
v___x_5561_ = v___x_5552_;
goto v_reusejp_5560_;
}
else
{
lean_object* v_reuseFailAlloc_5568_; 
v_reuseFailAlloc_5568_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_5568_, 0, v_fileName_5547_);
lean_ctor_set(v_reuseFailAlloc_5568_, 1, v_fileMap_5548_);
lean_ctor_set(v_reuseFailAlloc_5568_, 2, v_options_5549_);
lean_ctor_set(v_reuseFailAlloc_5568_, 3, v_maxRecDepth_5550_);
lean_ctor_set(v_reuseFailAlloc_5568_, 4, v___x_5554_);
lean_ctor_set(v_reuseFailAlloc_5568_, 5, v___x_5555_);
lean_ctor_set(v_reuseFailAlloc_5568_, 6, v___x_5556_);
lean_ctor_set(v_reuseFailAlloc_5568_, 7, v___x_5556_);
lean_ctor_set(v_reuseFailAlloc_5568_, 8, v___x_5554_);
lean_ctor_set(v_reuseFailAlloc_5568_, 9, v___x_5557_);
lean_ctor_set(v_reuseFailAlloc_5568_, 10, v___x_5558_);
lean_ctor_set(v_reuseFailAlloc_5568_, 11, v___x_5559_);
v___x_5561_ = v_reuseFailAlloc_5568_;
goto v_reusejp_5560_;
}
v_reusejp_5560_:
{
uint16_t v___x_5562_; uint8_t v___x_5563_; uint8_t v___x_5564_; lean_object* v___x_5566_; 
v___x_5562_ = l_Lean_OptionFlags_ofOptions(v_options_5549_);
lean_dec_ref(v_options_5549_);
v___x_5563_ = 0;
v___x_5564_ = 0;
if (v_isShared_5546_ == 0)
{
lean_ctor_set(v___x_5545_, 1, v___x_5556_);
lean_ctor_set(v___x_5545_, 0, v___x_5561_);
v___x_5566_ = v___x_5545_;
goto v_reusejp_5565_;
}
else
{
lean_object* v_reuseFailAlloc_5567_; 
v_reuseFailAlloc_5567_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_5567_, 0, v___x_5561_);
lean_ctor_set(v_reuseFailAlloc_5567_, 1, v___x_5556_);
lean_ctor_set(v_reuseFailAlloc_5567_, 2, v_ref_5543_);
v___x_5566_ = v_reuseFailAlloc_5567_;
goto v_reusejp_5565_;
}
v_reusejp_5565_:
{
lean_ctor_set_uint16(v___x_5566_, sizeof(void*)*3, v___x_5562_);
lean_ctor_set_uint8(v___x_5566_, sizeof(void*)*3 + 2, v___x_5563_);
lean_ctor_set_uint8(v___x_5566_, sizeof(void*)*3 + 3, v___x_5564_);
lean_ctor_set_uint8(v___x_5566_, sizeof(void*)*3 + 4, v___x_5563_);
return v___x_5566_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(lean_object* v_category_5580_, lean_object* v_opts_5581_, lean_object* v_act_5582_, lean_object* v_decl_5583_, lean_object* v___y_5584_, lean_object* v___y_5585_, lean_object* v___y_5586_, lean_object* v___y_5587_){
_start:
{
lean_object* v___x_5589_; 
lean_inc(v___y_5587_);
lean_inc_ref(v___y_5586_);
lean_inc(v___y_5585_);
lean_inc_ref(v___y_5584_);
v___x_5589_ = lean_apply_4(v_act_5582_, v___y_5584_, v___y_5585_, v___y_5586_, v___y_5587_);
return l_Lean_profileitIOUnsafe___redArg(v_category_5580_, v_opts_5581_, v___x_5589_, v_decl_5583_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg___boxed(lean_object* v_category_5592_, lean_object* v_opts_5593_, lean_object* v_act_5594_, lean_object* v_decl_5595_, lean_object* v___y_5596_, lean_object* v___y_5597_, lean_object* v___y_5598_, lean_object* v___y_5599_, lean_object* v___y_5600_){
_start:
{
lean_object* v_res_5601_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(v_category_5592_, v_opts_5593_, v_act_5594_, v_decl_5595_, v___y_5596_, v___y_5597_, v___y_5598_, v___y_5599_);
v_res_5601_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5601_, 0, _res.v0);
}
lean_dec(v___y_5599_);
lean_dec_ref(v___y_5598_);
lean_dec(v___y_5597_);
lean_dec_ref(v___y_5596_);
lean_dec_ref(v_opts_5593_);
lean_dec_ref(v_category_5592_);
return v_res_5601_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1(lean_object* v_00_u03b1_5602_, lean_object* v_category_5603_, lean_object* v_opts_5604_, lean_object* v_act_5605_, lean_object* v_decl_5606_, lean_object* v___y_5607_, lean_object* v___y_5608_, lean_object* v___y_5609_, lean_object* v___y_5610_){
_start:
{
return l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(v_category_5603_, v_opts_5604_, v_act_5605_, v_decl_5606_, v___y_5607_, v___y_5608_, v___y_5609_, v___y_5610_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___boxed(lean_object* v_00_u03b1_5614_, lean_object* v_category_5615_, lean_object* v_opts_5616_, lean_object* v_act_5617_, lean_object* v_decl_5618_, lean_object* v___y_5619_, lean_object* v___y_5620_, lean_object* v___y_5621_, lean_object* v___y_5622_, lean_object* v___y_5623_){
_start:
{
lean_object* v_res_5624_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1(v_00_u03b1_5614_, v_category_5615_, v_opts_5616_, v_act_5617_, v_decl_5618_, v___y_5619_, v___y_5620_, v___y_5621_, v___y_5622_);
v_res_5624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5624_, 0, _res.v0);
}
lean_dec(v___y_5622_);
lean_dec_ref(v___y_5621_);
lean_dec(v___y_5620_);
lean_dec_ref(v___y_5619_);
lean_dec_ref(v_opts_5616_);
lean_dec_ref(v_category_5615_);
return v_res_5624_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg(lean_object* v_cctx_5625_, lean_object* v_env_5626_, lean_object* v_act_5627_, lean_object* v_constantsPerTask_5628_, lean_object* v_n_5629_, lean_object* v_ngen_5630_, lean_object* v_tasks_5631_, lean_object* v_start_5632_, lean_object* v_cnt_5633_, lean_object* v_idx_5634_){
_start:
{
lean_object* v___x_5636_; lean_object* v_moduleData_5637_; lean_object* v___x_5638_; uint8_t v___x_5639_; 
v___x_5636_ = l_Lean_Environment_header(v_env_5626_);
v_moduleData_5637_ = lean_ctor_get(v___x_5636_, 7);
lean_inc_ref(v_moduleData_5637_);
lean_dec_ref(v___x_5636_);
v___x_5638_ = lean_array_get_size(v_moduleData_5637_);
v___x_5639_ = lean_nat_dec_lt(v_idx_5634_, v___x_5638_);
if (v___x_5639_ == 0)
{
uint8_t v___x_5640_; 
lean_dec_ref(v_moduleData_5637_);
lean_dec(v_idx_5634_);
lean_dec(v_cnt_5633_);
v___x_5640_ = lean_nat_dec_lt(v_start_5632_, v_n_5629_);
if (v___x_5640_ == 0)
{
uint8_t v_tag_5641_; 
lean_dec(v_start_5632_);
lean_dec_ref(v_ngen_5630_);
lean_dec(v_n_5629_);
lean_dec_ref(v_act_5627_);
lean_dec_ref(v_env_5626_);
lean_dec_ref(v_cctx_5625_);
v_tag_5641_ = 0;
struct lean_results_1 _res = {v_tasks_5631_, v_tag_5641_};
return _res;
}
else
{
lean_object* v_namePrefix_5642_; lean_object* v_idx_5643_; lean_object* v___x_5645_; uint8_t v_isShared_5646_; uint8_t v_isSharedCheck_5657_; 
v_namePrefix_5642_ = lean_ctor_get(v_ngen_5630_, 0);
v_idx_5643_ = lean_ctor_get(v_ngen_5630_, 1);
v_isSharedCheck_5657_ = !lean_is_exclusive(v_ngen_5630_);
if (v_isSharedCheck_5657_ == 0)
{
v___x_5645_ = v_ngen_5630_;
v_isShared_5646_ = v_isSharedCheck_5657_;
goto v_resetjp_5644_;
}
else
{
lean_inc(v_idx_5643_);
lean_inc(v_namePrefix_5642_);
lean_dec(v_ngen_5630_);
v___x_5645_ = lean_box(0);
v_isShared_5646_ = v_isSharedCheck_5657_;
goto v_resetjp_5644_;
}
v_resetjp_5644_:
{
lean_object* v___x_5647_; lean_object* v___x_5648_; lean_object* v___x_5650_; 
v___x_5647_ = l_Lean_Name_num___override(v_namePrefix_5642_, v_idx_5643_);
v___x_5648_ = lean_unsigned_to_nat(1u);
if (v_isShared_5646_ == 0)
{
lean_ctor_set(v___x_5645_, 1, v___x_5648_);
lean_ctor_set(v___x_5645_, 0, v___x_5647_);
v___x_5650_ = v___x_5645_;
goto v_reusejp_5649_;
}
else
{
lean_object* v_reuseFailAlloc_5656_; 
v_reuseFailAlloc_5656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5656_, 0, v___x_5647_);
lean_ctor_set(v_reuseFailAlloc_5656_, 1, v___x_5648_);
v___x_5650_ = v_reuseFailAlloc_5656_;
goto v_reusejp_5649_;
}
v_reusejp_5649_:
{
lean_object* v___x_5651_; lean_object* v___x_5652_; lean_object* v___x_5653_; lean_object* v___x_5654_; uint8_t v_tag_5655_; 
v___x_5651_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___boxed), 8, 7);
lean_closure_set(v___x_5651_, 0, lean_box(0));
lean_closure_set(v___x_5651_, 1, v_cctx_5625_);
lean_closure_set(v___x_5651_, 2, v___x_5650_);
lean_closure_set(v___x_5651_, 3, v_env_5626_);
lean_closure_set(v___x_5651_, 4, v_act_5627_);
lean_closure_set(v___x_5651_, 5, v_start_5632_);
lean_closure_set(v___x_5651_, 6, v_n_5629_);
v___x_5652_ = lean_unsigned_to_nat(0u);
v___x_5653_ = lean_io_as_task(v___x_5651_, v___x_5652_);
v___x_5654_ = lean_array_push(v_tasks_5631_, v___x_5653_);
v_tag_5655_ = 0;
struct lean_results_1 _res = {v___x_5654_, v_tag_5655_};
return _res;
}
}
}
}
else
{
lean_object* v_mdata_5658_; lean_object* v_constants_5659_; lean_object* v___x_5660_; lean_object* v_cnt_5661_; uint8_t v___x_5662_; 
v_mdata_5658_ = lean_array_fget(v_moduleData_5637_, v_idx_5634_);
lean_dec_ref(v_moduleData_5637_);
v_constants_5659_ = lean_ctor_get(v_mdata_5658_, 2);
lean_inc_ref(v_constants_5659_);
lean_dec(v_mdata_5658_);
v___x_5660_ = lean_array_get_size(v_constants_5659_);
lean_dec_ref(v_constants_5659_);
v_cnt_5661_ = lean_nat_add(v_cnt_5633_, v___x_5660_);
lean_dec(v_cnt_5633_);
v___x_5662_ = lean_nat_dec_lt(v_constantsPerTask_5628_, v_cnt_5661_);
if (v___x_5662_ == 0)
{
lean_object* v___x_5663_; lean_object* v___x_5664_; 
v___x_5663_ = lean_unsigned_to_nat(1u);
v___x_5664_ = lean_nat_add(v_idx_5634_, v___x_5663_);
lean_dec(v_idx_5634_);
v_cnt_5633_ = v_cnt_5661_;
v_idx_5634_ = v___x_5664_;
goto _start;
}
else
{
lean_object* v_namePrefix_5667_; lean_object* v_idx_5668_; lean_object* v___x_5670_; uint8_t v_isShared_5671_; uint8_t v_isSharedCheck_5686_; 
lean_dec(v_cnt_5661_);
v_namePrefix_5667_ = lean_ctor_get(v_ngen_5630_, 0);
v_idx_5668_ = lean_ctor_get(v_ngen_5630_, 1);
v_isSharedCheck_5686_ = !lean_is_exclusive(v_ngen_5630_);
if (v_isSharedCheck_5686_ == 0)
{
v___x_5670_ = v_ngen_5630_;
v_isShared_5671_ = v_isSharedCheck_5686_;
goto v_resetjp_5669_;
}
else
{
lean_inc(v_idx_5668_);
lean_inc(v_namePrefix_5667_);
lean_dec(v_ngen_5630_);
v___x_5670_ = lean_box(0);
v_isShared_5671_ = v_isSharedCheck_5686_;
goto v_resetjp_5669_;
}
v_resetjp_5669_:
{
lean_object* v___x_5672_; lean_object* v___x_5673_; lean_object* v___x_5675_; 
lean_inc(v_idx_5668_);
lean_inc(v_namePrefix_5667_);
v___x_5672_ = l_Lean_Name_num___override(v_namePrefix_5667_, v_idx_5668_);
v___x_5673_ = lean_unsigned_to_nat(1u);
if (v_isShared_5671_ == 0)
{
lean_ctor_set(v___x_5670_, 1, v___x_5673_);
lean_ctor_set(v___x_5670_, 0, v___x_5672_);
v___x_5675_ = v___x_5670_;
goto v_reusejp_5674_;
}
else
{
lean_object* v_reuseFailAlloc_5685_; 
v_reuseFailAlloc_5685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5685_, 0, v___x_5672_);
lean_ctor_set(v_reuseFailAlloc_5685_, 1, v___x_5673_);
v___x_5675_ = v_reuseFailAlloc_5685_;
goto v_reusejp_5674_;
}
v_reusejp_5674_:
{
lean_object* v___x_5676_; lean_object* v___x_5677_; lean_object* v___x_5678_; lean_object* v___x_5679_; lean_object* v___x_5680_; lean_object* v___x_5681_; lean_object* v___x_5682_; 
v___x_5676_ = lean_nat_add(v_idx_5668_, v___x_5673_);
lean_dec(v_idx_5668_);
v___x_5677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5677_, 0, v_namePrefix_5667_);
lean_ctor_set(v___x_5677_, 1, v___x_5676_);
v___x_5678_ = lean_nat_add(v_idx_5634_, v___x_5673_);
lean_dec(v_idx_5634_);
lean_inc_n(v___x_5678_, 2);
lean_inc_ref(v_act_5627_);
lean_inc_ref(v_env_5626_);
lean_inc_ref(v_cctx_5625_);
v___x_5679_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___boxed), 8, 7);
lean_closure_set(v___x_5679_, 0, lean_box(0));
lean_closure_set(v___x_5679_, 1, v_cctx_5625_);
lean_closure_set(v___x_5679_, 2, v___x_5675_);
lean_closure_set(v___x_5679_, 3, v_env_5626_);
lean_closure_set(v___x_5679_, 4, v_act_5627_);
lean_closure_set(v___x_5679_, 5, v_start_5632_);
lean_closure_set(v___x_5679_, 6, v___x_5678_);
v___x_5680_ = lean_unsigned_to_nat(0u);
v___x_5681_ = lean_io_as_task(v___x_5679_, v___x_5680_);
v___x_5682_ = lean_array_push(v_tasks_5631_, v___x_5681_);
v_ngen_5630_ = v___x_5677_;
v_tasks_5631_ = v___x_5682_;
v_start_5632_ = v___x_5678_;
v_cnt_5633_ = v___x_5680_;
v_idx_5634_ = v___x_5678_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg___boxed(lean_object* v_cctx_5687_, lean_object* v_env_5688_, lean_object* v_act_5689_, lean_object* v_constantsPerTask_5690_, lean_object* v_n_5691_, lean_object* v_ngen_5692_, lean_object* v_tasks_5693_, lean_object* v_start_5694_, lean_object* v_cnt_5695_, lean_object* v_idx_5696_, lean_object* v___y_5697_){
_start:
{
lean_object* v_res_5698_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg(v_cctx_5687_, v_env_5688_, v_act_5689_, v_constantsPerTask_5690_, v_n_5691_, v_ngen_5692_, v_tasks_5693_, v_start_5694_, v_cnt_5695_, v_idx_5696_);
v_res_5698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5698_, 0, _res.v0);
}
lean_dec(v_constantsPerTask_5690_);
return v_res_5698_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0(uint8_t v_suppressElabErrors_5707_, lean_object* v_x_5708_){
_start:
{
if (lean_obj_tag(v_x_5708_) == 1)
{
lean_object* v_pre_5709_; 
v_pre_5709_ = lean_ctor_get(v_x_5708_, 0);
switch(lean_obj_tag(v_pre_5709_))
{
case 1:
{
lean_object* v_pre_5710_; 
v_pre_5710_ = lean_ctor_get(v_pre_5709_, 0);
switch(lean_obj_tag(v_pre_5710_))
{
case 0:
{
lean_object* v_str_5711_; lean_object* v_str_5712_; lean_object* v___x_5713_; uint8_t v___x_5714_; 
v_str_5711_ = lean_ctor_get(v_x_5708_, 1);
v_str_5712_ = lean_ctor_get(v_pre_5709_, 1);
v___x_5713_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__0));
v___x_5714_ = lean_string_dec_eq(v_str_5712_, v___x_5713_);
if (v___x_5714_ == 0)
{
lean_object* v___x_5715_; uint8_t v___x_5716_; 
v___x_5715_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__1));
v___x_5716_ = lean_string_dec_eq(v_str_5712_, v___x_5715_);
if (v___x_5716_ == 0)
{
return v___x_5716_;
}
else
{
lean_object* v___x_5717_; uint8_t v___x_5718_; 
v___x_5717_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__2));
v___x_5718_ = lean_string_dec_eq(v_str_5711_, v___x_5717_);
if (v___x_5718_ == 0)
{
return v___x_5718_;
}
else
{
return v_suppressElabErrors_5707_;
}
}
}
else
{
lean_object* v___x_5719_; uint8_t v___x_5720_; 
v___x_5719_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__3));
v___x_5720_ = lean_string_dec_eq(v_str_5711_, v___x_5719_);
if (v___x_5720_ == 0)
{
return v___x_5720_;
}
else
{
return v_suppressElabErrors_5707_;
}
}
}
case 1:
{
lean_object* v_pre_5721_; 
v_pre_5721_ = lean_ctor_get(v_pre_5710_, 0);
if (lean_obj_tag(v_pre_5721_) == 0)
{
lean_object* v_str_5722_; lean_object* v_str_5723_; lean_object* v_str_5724_; lean_object* v___x_5725_; uint8_t v___x_5726_; 
v_str_5722_ = lean_ctor_get(v_x_5708_, 1);
v_str_5723_ = lean_ctor_get(v_pre_5709_, 1);
v_str_5724_ = lean_ctor_get(v_pre_5710_, 1);
v___x_5725_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__4));
v___x_5726_ = lean_string_dec_eq(v_str_5724_, v___x_5725_);
if (v___x_5726_ == 0)
{
return v___x_5726_;
}
else
{
lean_object* v___x_5727_; uint8_t v___x_5728_; 
v___x_5727_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__5));
v___x_5728_ = lean_string_dec_eq(v_str_5723_, v___x_5727_);
if (v___x_5728_ == 0)
{
return v___x_5728_;
}
else
{
lean_object* v___x_5729_; uint8_t v___x_5730_; 
v___x_5729_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__6));
v___x_5730_ = lean_string_dec_eq(v_str_5722_, v___x_5729_);
if (v___x_5730_ == 0)
{
return v___x_5730_;
}
else
{
return v_suppressElabErrors_5707_;
}
}
}
}
else
{
uint8_t v___x_5731_; 
v___x_5731_ = 0;
return v___x_5731_;
}
}
default: 
{
uint8_t v___x_5732_; 
v___x_5732_ = 0;
return v___x_5732_;
}
}
}
case 0:
{
lean_object* v_str_5733_; lean_object* v___x_5734_; uint8_t v___x_5735_; 
v_str_5733_ = lean_ctor_get(v_x_5708_, 1);
v___x_5734_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__7));
v___x_5735_ = lean_string_dec_eq(v_str_5733_, v___x_5734_);
if (v___x_5735_ == 0)
{
return v___x_5735_;
}
else
{
return v_suppressElabErrors_5707_;
}
}
default: 
{
uint8_t v___x_5736_; 
v___x_5736_ = 0;
return v___x_5736_;
}
}
}
else
{
uint8_t v___x_5737_; 
v___x_5737_ = 0;
return v___x_5737_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___boxed(lean_object* v_suppressElabErrors_5738_, lean_object* v_x_5739_){
_start:
{
uint8_t v_suppressElabErrors_boxed_5740_; uint8_t v_res_5741_; lean_object* v_r_5742_; 
v_suppressElabErrors_boxed_5740_ = lean_unbox(v_suppressElabErrors_5738_);
v_res_5741_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0(v_suppressElabErrors_boxed_5740_, v_x_5739_);
lean_dec(v_x_5739_);
v_r_5742_ = lean_box(v_res_5741_);
return v_r_5742_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9(lean_object* v_opts_5743_, lean_object* v_opt_5744_){
_start:
{
lean_object* v_name_5745_; lean_object* v_defValue_5746_; lean_object* v_map_5747_; lean_object* v___x_5748_; 
v_name_5745_ = lean_ctor_get(v_opt_5744_, 0);
v_defValue_5746_ = lean_ctor_get(v_opt_5744_, 1);
v_map_5747_ = lean_ctor_get(v_opts_5743_, 0);
v___x_5748_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_5747_, v_name_5745_);
if (!lean_is_scalar(v___x_5748_))
{
lean_object* v_val_5750_; 
v_val_5750_ = lean_ctor_get(v___x_5748_, 0);
lean_inc(v_val_5750_);
lean_dec_ref_known(v___x_5748_, 1);
if (lean_obj_tag(v_val_5750_) == 1)
{
uint8_t v_v_5751_; 
v_v_5751_ = lean_ctor_get_uint8(v_val_5750_, 0);
lean_dec_ref_known(v_val_5750_, 0);
return v_v_5751_;
}
else
{
uint8_t v___x_5752_; 
lean_dec(v_val_5750_);
v___x_5752_ = lean_unbox(v_defValue_5746_);
return v___x_5752_;
}
}
else
{
uint8_t v___x_5749_; 
v___x_5749_ = lean_unbox(v_defValue_5746_);
return v___x_5749_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9___boxed(lean_object* v_opts_5753_, lean_object* v_opt_5754_){
_start:
{
uint8_t v_res_5755_; lean_object* v_r_5756_; 
v_res_5755_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9(v_opts_5753_, v_opt_5754_);
lean_dec_ref(v_opt_5754_);
lean_dec_ref(v_opts_5753_);
v_r_5756_ = lean_box(v_res_5755_);
return v_r_5756_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7(lean_object* v_ref_5758_, lean_object* v_msgData_5759_, uint8_t v_severity_5760_, uint8_t v_isSilent_5761_, lean_object* v___y_5762_, lean_object* v___y_5763_, lean_object* v___y_5764_, lean_object* v___y_5765_){
_start:
{
lean_object* v___y_5768_; uint8_t v___y_5769_; lean_object* v___y_5770_; lean_object* v___y_5771_; lean_object* v___y_5772_; lean_object* v___y_5773_; uint8_t v___y_5774_; lean_object* v_toCold_5775_; lean_object* v___y_5776_; lean_object* v___y_5805_; lean_object* v___y_5806_; uint8_t v___y_5807_; uint8_t v___y_5808_; lean_object* v___y_5809_; lean_object* v___y_5810_; uint8_t v___y_5811_; lean_object* v___y_5812_; uint8_t v___y_5826_; lean_object* v___y_5827_; lean_object* v___y_5828_; uint8_t v___y_5829_; lean_object* v___y_5830_; uint8_t v___y_5831_; lean_object* v___y_5832_; uint8_t v___y_5836_; uint8_t v___y_5837_; uint8_t v___x_5847_; uint8_t v___y_5849_; uint8_t v___x_5855_; 
v___x_5847_ = 2;
v___x_5855_ = l_Lean_instBEqMessageSeverity_beq(v_severity_5760_, v___x_5847_);
if (v___x_5855_ == 0)
{
v___y_5849_ = v___x_5855_;
goto v___jp_5848_;
}
else
{
uint8_t v___x_5856_; 
lean_inc_ref(v_msgData_5759_);
v___x_5856_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_5759_);
if (v___x_5856_ == 0)
{
v___y_5849_ = v___x_5856_;
goto v___jp_5848_;
}
else
{
lean_object* v___x_5857_; uint8_t v_tag_5858_; 
lean_dec_ref(v_msgData_5759_);
v___x_5857_ = lean_box(0);
v_tag_5858_ = 0;
struct lean_results_1 _res = {v___x_5857_, v_tag_5858_};
return _res;
}
}
v___jp_5767_:
{
lean_object* v_currNamespace_5777_; lean_object* v_openDecls_5778_; lean_object* v___x_5779_; lean_object* v___x_5780_; lean_object* v___x_5781_; lean_object* v___x_5782_; lean_object* v_env_5783_; lean_object* v_nextMacroScope_5784_; lean_object* v_ngen_5785_; lean_object* v_auxDeclNGen_5786_; lean_object* v_traceState_5787_; lean_object* v_cache_5788_; lean_object* v_recordedDeps_5789_; lean_object* v_messages_5790_; lean_object* v_infoState_5791_; lean_object* v_snapshotTasks_5792_; lean_object* v___x_5794_; uint8_t v_isShared_5795_; uint8_t v_isSharedCheck_5803_; 
v_currNamespace_5777_ = lean_ctor_get(v_toCold_5775_, 4);
v_openDecls_5778_ = lean_ctor_get(v_toCold_5775_, 5);
lean_inc(v_openDecls_5778_);
lean_inc(v_currNamespace_5777_);
v___x_5779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5779_, 0, v_currNamespace_5777_);
lean_ctor_set(v___x_5779_, 1, v_openDecls_5778_);
v___x_5780_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5780_, 0, v___x_5779_);
lean_ctor_set(v___x_5780_, 1, v___y_5770_);
lean_inc_ref(v___y_5771_);
lean_inc_ref(v___y_5773_);
v___x_5781_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_5781_, 0, v___y_5773_);
lean_ctor_set(v___x_5781_, 1, v___y_5768_);
lean_ctor_set(v___x_5781_, 2, v___y_5772_);
lean_ctor_set(v___x_5781_, 3, v___y_5771_);
lean_ctor_set(v___x_5781_, 4, v___x_5780_);
lean_ctor_set_uint8(v___x_5781_, sizeof(void*)*5, v___y_5774_);
lean_ctor_set_uint8(v___x_5781_, sizeof(void*)*5 + 1, v___y_5769_);
lean_ctor_set_uint8(v___x_5781_, sizeof(void*)*5 + 2, v_isSilent_5761_);
v___x_5782_ = lean_st_ref_take(v___y_5776_);
v_env_5783_ = lean_ctor_get(v___x_5782_, 0);
v_nextMacroScope_5784_ = lean_ctor_get(v___x_5782_, 1);
v_ngen_5785_ = lean_ctor_get(v___x_5782_, 2);
v_auxDeclNGen_5786_ = lean_ctor_get(v___x_5782_, 3);
v_traceState_5787_ = lean_ctor_get(v___x_5782_, 4);
v_cache_5788_ = lean_ctor_get(v___x_5782_, 5);
v_recordedDeps_5789_ = lean_ctor_get(v___x_5782_, 6);
v_messages_5790_ = lean_ctor_get(v___x_5782_, 7);
v_infoState_5791_ = lean_ctor_get(v___x_5782_, 8);
v_snapshotTasks_5792_ = lean_ctor_get(v___x_5782_, 9);
v_isSharedCheck_5803_ = !lean_is_exclusive(v___x_5782_);
if (v_isSharedCheck_5803_ == 0)
{
v___x_5794_ = v___x_5782_;
v_isShared_5795_ = v_isSharedCheck_5803_;
goto v_resetjp_5793_;
}
else
{
lean_inc(v_snapshotTasks_5792_);
lean_inc(v_infoState_5791_);
lean_inc(v_messages_5790_);
lean_inc(v_recordedDeps_5789_);
lean_inc(v_cache_5788_);
lean_inc(v_traceState_5787_);
lean_inc(v_auxDeclNGen_5786_);
lean_inc(v_ngen_5785_);
lean_inc(v_nextMacroScope_5784_);
lean_inc(v_env_5783_);
lean_dec(v___x_5782_);
v___x_5794_ = lean_box(0);
v_isShared_5795_ = v_isSharedCheck_5803_;
goto v_resetjp_5793_;
}
v_resetjp_5793_:
{
lean_object* v___x_5796_; lean_object* v___x_5797_; lean_object* v___x_5799_; 
v___x_5796_ = lean_box(0);
v___x_5797_ = l_Lean_MessageLog_add(v___x_5781_, v_messages_5790_);
if (v_isShared_5795_ == 0)
{
lean_ctor_set(v___x_5794_, 7, v___x_5797_);
v___x_5799_ = v___x_5794_;
goto v_reusejp_5798_;
}
else
{
lean_object* v_reuseFailAlloc_5802_; 
v_reuseFailAlloc_5802_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5802_, 0, v_env_5783_);
lean_ctor_set(v_reuseFailAlloc_5802_, 1, v_nextMacroScope_5784_);
lean_ctor_set(v_reuseFailAlloc_5802_, 2, v_ngen_5785_);
lean_ctor_set(v_reuseFailAlloc_5802_, 3, v_auxDeclNGen_5786_);
lean_ctor_set(v_reuseFailAlloc_5802_, 4, v_traceState_5787_);
lean_ctor_set(v_reuseFailAlloc_5802_, 5, v_cache_5788_);
lean_ctor_set(v_reuseFailAlloc_5802_, 6, v_recordedDeps_5789_);
lean_ctor_set(v_reuseFailAlloc_5802_, 7, v___x_5797_);
lean_ctor_set(v_reuseFailAlloc_5802_, 8, v_infoState_5791_);
lean_ctor_set(v_reuseFailAlloc_5802_, 9, v_snapshotTasks_5792_);
v___x_5799_ = v_reuseFailAlloc_5802_;
goto v_reusejp_5798_;
}
v_reusejp_5798_:
{
lean_object* v___x_5800_; uint8_t v_tag_5801_; 
v___x_5800_ = lean_st_ref_put(v___y_5776_, v___x_5799_);
v_tag_5801_ = 0;
struct lean_results_1 _res = {v___x_5796_, v_tag_5801_};
return _res;
}
}
}
v___jp_5804_:
{
lean_object* v_fileName_5813_; lean_object* v_fileMap_5814_; lean_object* v___x_5815_; lean_object* v___y_5816_; uint8_t v___y_5817_; lean_object* v___x_5818_; lean_object* v___x_5819_; lean_object* v___x_5820_; lean_object* v___x_5821_; 
v_fileName_5813_ = lean_ctor_get(v___y_5809_, 0);
v_fileMap_5814_ = lean_ctor_get(v___y_5809_, 1);
v___x_5815_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_5759_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0(v___x_5815_, v___y_5762_, v___y_5763_, v___y_5764_, v___y_5765_);
v___y_5816_ = _res.v0;
v___y_5817_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_5814_, 2);
v___x_5818_ = l_Lean_FileMap_toPosition(v_fileMap_5814_, v___y_5810_);
lean_dec(v___y_5810_);
v___x_5819_ = l_Lean_FileMap_toPosition(v_fileMap_5814_, v___y_5812_);
lean_dec(v___y_5812_);
v___x_5820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5820_, 0, v___x_5819_);
v___x_5821_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___closed__0));
if (v___y_5807_ == 0)
{
lean_dec_ref(v___y_5806_);
v___y_5768_ = v___x_5818_;
v___y_5769_ = v___y_5808_;
v___y_5770_ = v___y_5816_;
v___y_5771_ = v___x_5821_;
v___y_5772_ = v___x_5820_;
v___y_5773_ = v_fileName_5813_;
v___y_5774_ = v___y_5811_;
v_toCold_5775_ = v___y_5805_;
v___y_5776_ = v___y_5765_;
goto v___jp_5767_;
}
else
{
uint8_t v___x_5822_; 
lean_inc(v___y_5816_);
v___x_5822_ = l_Lean_MessageData_hasTag(v___y_5806_, v___y_5816_);
if (v___x_5822_ == 0)
{
lean_object* v___x_5823_; uint8_t v_tag_5824_; 
lean_dec_ref_known(v___x_5820_, 1);
lean_dec_ref(v___x_5818_);
lean_dec(v___y_5816_);
v___x_5823_ = lean_box(0);
v_tag_5824_ = 0;
struct lean_results_1 _res = {v___x_5823_, v_tag_5824_};
return _res;
}
else
{
v___y_5768_ = v___x_5818_;
v___y_5769_ = v___y_5808_;
v___y_5770_ = v___y_5816_;
v___y_5771_ = v___x_5821_;
v___y_5772_ = v___x_5820_;
v___y_5773_ = v_fileName_5813_;
v___y_5774_ = v___y_5811_;
v_toCold_5775_ = v___y_5805_;
v___y_5776_ = v___y_5765_;
goto v___jp_5767_;
}
}
}
v___jp_5825_:
{
lean_object* v___x_5833_; 
v___x_5833_ = l_Lean_Syntax_getTailPos_x3f(v___y_5830_, v___y_5831_);
lean_dec(v___y_5830_);
if (!lean_is_scalar(v___x_5833_))
{
lean_object* v_val_5834_; 
v_val_5834_ = lean_ctor_get(v___x_5833_, 0);
lean_inc(v_val_5834_);
lean_dec_ref_known(v___x_5833_, 1);
v___y_5805_ = v___y_5827_;
v___y_5806_ = v___y_5828_;
v___y_5807_ = v___y_5826_;
v___y_5808_ = v___y_5829_;
v___y_5809_ = v___y_5827_;
v___y_5810_ = v___y_5832_;
v___y_5811_ = v___y_5831_;
v___y_5812_ = v_val_5834_;
goto v___jp_5804_;
}
else
{
lean_inc(v___y_5832_);
v___y_5805_ = v___y_5827_;
v___y_5806_ = v___y_5828_;
v___y_5807_ = v___y_5826_;
v___y_5808_ = v___y_5829_;
v___y_5809_ = v___y_5827_;
v___y_5810_ = v___y_5832_;
v___y_5811_ = v___y_5831_;
v___y_5812_ = v___y_5832_;
goto v___jp_5804_;
}
}
v___jp_5835_:
{
lean_object* v_toCold_5838_; lean_object* v_ref_5839_; uint8_t v_suppressElabErrors_5840_; lean_object* v___x_5841_; lean_object* v___f_5842_; lean_object* v_ref_5843_; lean_object* v___x_5844_; 
v_toCold_5838_ = lean_ctor_get(v___y_5764_, 0);
v_ref_5839_ = lean_ctor_get(v___y_5764_, 2);
v_suppressElabErrors_5840_ = lean_ctor_get_uint8(v___y_5764_, sizeof(void*)*3 + 2);
v___x_5841_ = lean_box(v_suppressElabErrors_5840_);
v___f_5842_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5842_, 0, v___x_5841_);
v_ref_5843_ = l_Lean_replaceRef(v_ref_5758_, v_ref_5839_);
v___x_5844_ = l_Lean_Syntax_getPos_x3f(v_ref_5843_, v___y_5836_);
if (!lean_is_scalar(v___x_5844_))
{
lean_object* v_val_5846_; 
v_val_5846_ = lean_ctor_get(v___x_5844_, 0);
lean_inc(v_val_5846_);
lean_dec_ref_known(v___x_5844_, 1);
v___y_5826_ = v_suppressElabErrors_5840_;
v___y_5827_ = v_toCold_5838_;
v___y_5828_ = v___f_5842_;
v___y_5829_ = v___y_5837_;
v___y_5830_ = v_ref_5843_;
v___y_5831_ = v___y_5836_;
v___y_5832_ = v_val_5846_;
goto v___jp_5825_;
}
else
{
lean_object* v___x_5845_; 
v___x_5845_ = lean_unsigned_to_nat(0u);
v___y_5826_ = v_suppressElabErrors_5840_;
v___y_5827_ = v_toCold_5838_;
v___y_5828_ = v___f_5842_;
v___y_5829_ = v___y_5837_;
v___y_5830_ = v_ref_5843_;
v___y_5831_ = v___y_5836_;
v___y_5832_ = v___x_5845_;
goto v___jp_5825_;
}
}
v___jp_5848_:
{
uint8_t v___x_5850_; uint8_t v___x_5851_; 
v___x_5850_ = 1;
v___x_5851_ = l_Lean_instBEqMessageSeverity_beq(v_severity_5760_, v___x_5850_);
if (v___x_5851_ == 0)
{
v___y_5836_ = v___y_5849_;
v___y_5837_ = v_severity_5760_;
goto v___jp_5835_;
}
else
{
lean_object* v___x_5852_; lean_object* v___x_5853_; uint8_t v___x_5854_; 
v___x_5852_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_5764_);
v___x_5853_ = l_Lean_warningAsError;
v___x_5854_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9(v___x_5852_, v___x_5853_);
lean_dec_ref(v___x_5852_);
if (v___x_5854_ == 0)
{
v___y_5836_ = v___y_5849_;
v___y_5837_ = v_severity_5760_;
goto v___jp_5835_;
}
else
{
v___y_5836_ = v___y_5849_;
v___y_5837_ = v___x_5847_;
goto v___jp_5835_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___boxed(lean_object* v_ref_5859_, lean_object* v_msgData_5860_, lean_object* v_severity_5861_, lean_object* v_isSilent_5862_, lean_object* v___y_5863_, lean_object* v___y_5864_, lean_object* v___y_5865_, lean_object* v___y_5866_, lean_object* v___y_5867_){
_start:
{
uint8_t v_severity_boxed_5868_; uint8_t v_isSilent_boxed_5869_; lean_object* v_res_5870_; 
v_severity_boxed_5868_ = lean_unbox(v_severity_5861_);
v_isSilent_boxed_5869_ = lean_unbox(v_isSilent_5862_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7(v_ref_5859_, v_msgData_5860_, v_severity_boxed_5868_, v_isSilent_boxed_5869_, v___y_5863_, v___y_5864_, v___y_5865_, v___y_5866_);
v_res_5870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5870_, 0, _res.v0);
}
lean_dec(v___y_5866_);
lean_dec_ref(v___y_5865_);
lean_dec(v___y_5864_);
lean_dec_ref(v___y_5863_);
lean_dec(v_ref_5859_);
return v_res_5870_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3(lean_object* v_msgData_5871_, uint8_t v_severity_5872_, uint8_t v_isSilent_5873_, lean_object* v___y_5874_, lean_object* v___y_5875_, lean_object* v___y_5876_, lean_object* v___y_5877_){
_start:
{
lean_object* v_ref_5879_; 
v_ref_5879_ = lean_ctor_get(v___y_5876_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7(v_ref_5879_, v_msgData_5871_, v_severity_5872_, v_isSilent_5873_, v___y_5874_, v___y_5875_, v___y_5876_, v___y_5877_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_msgData_5882_, lean_object* v_severity_5883_, lean_object* v_isSilent_5884_, lean_object* v___y_5885_, lean_object* v___y_5886_, lean_object* v___y_5887_, lean_object* v___y_5888_, lean_object* v___y_5889_){
_start:
{
uint8_t v_severity_boxed_5890_; uint8_t v_isSilent_boxed_5891_; lean_object* v_res_5892_; 
v_severity_boxed_5890_ = lean_unbox(v_severity_5883_);
v_isSilent_boxed_5891_ = lean_unbox(v_isSilent_5884_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3(v_msgData_5882_, v_severity_boxed_5890_, v_isSilent_boxed_5891_, v___y_5885_, v___y_5886_, v___y_5887_, v___y_5888_);
v_res_5892_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5892_, 0, _res.v0);
}
lean_dec(v___y_5888_);
lean_dec_ref(v___y_5887_);
lean_dec(v___y_5886_);
lean_dec_ref(v___y_5885_);
return v_res_5892_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2(lean_object* v_msgData_5893_, lean_object* v___y_5894_, lean_object* v___y_5895_, lean_object* v___y_5896_, lean_object* v___y_5897_){
_start:
{
uint8_t v___x_5899_; uint8_t v___x_5900_; 
v___x_5899_ = 2;
v___x_5900_ = 0;
return l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3(v_msgData_5893_, v___x_5899_, v___x_5900_, v___y_5894_, v___y_5895_, v___y_5896_, v___y_5897_);
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2___boxed(lean_object* v_msgData_5903_, lean_object* v___y_5904_, lean_object* v___y_5905_, lean_object* v___y_5906_, lean_object* v___y_5907_, lean_object* v___y_5908_){
_start:
{
lean_object* v_res_5909_; 
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2(v_msgData_5903_, v___y_5904_, v___y_5905_, v___y_5906_, v___y_5907_);
v_res_5909_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5909_, 0, _res.v0);
}
lean_dec(v___y_5907_);
lean_dec_ref(v___y_5906_);
lean_dec(v___y_5905_);
lean_dec_ref(v___y_5904_);
return v_res_5909_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0(lean_object* v_f_5910_, lean_object* v___y_5911_, lean_object* v___y_5912_, lean_object* v___y_5913_, lean_object* v___y_5914_){
_start:
{
lean_object* v_module_5916_; lean_object* v_const_5917_; lean_object* v_exception_5918_; lean_object* v___x_5919_; lean_object* v___x_5920_; lean_object* v___x_5921_; lean_object* v___x_5922_; lean_object* v___x_5923_; lean_object* v___x_5924_; lean_object* v___x_5925_; lean_object* v___x_5926_; lean_object* v___x_5927_; lean_object* v___x_5928_; lean_object* v___x_5929_; 
v_module_5916_ = lean_ctor_get(v_f_5910_, 0);
lean_inc(v_module_5916_);
v_const_5917_ = lean_ctor_get(v_f_5910_, 1);
lean_inc(v_const_5917_);
v_exception_5918_ = lean_ctor_get(v_f_5910_, 2);
lean_inc_ref(v_exception_5918_);
lean_dec_ref(v_f_5910_);
v___x_5919_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1);
v___x_5920_ = l_Lean_MessageData_ofName(v_const_5917_);
v___x_5921_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5921_, 0, v___x_5919_);
lean_ctor_set(v___x_5921_, 1, v___x_5920_);
v___x_5922_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3);
v___x_5923_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5923_, 0, v___x_5921_);
lean_ctor_set(v___x_5923_, 1, v___x_5922_);
v___x_5924_ = l_Lean_MessageData_ofName(v_module_5916_);
v___x_5925_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5925_, 0, v___x_5923_);
lean_ctor_set(v___x_5925_, 1, v___x_5924_);
v___x_5926_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5);
v___x_5927_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5927_, 0, v___x_5925_);
lean_ctor_set(v___x_5927_, 1, v___x_5926_);
v___x_5928_ = l_Lean_Exception_toMessageData(v_exception_5918_);
lean_dec_ref(v_exception_5918_);
v___x_5929_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5929_, 0, v___x_5927_);
lean_ctor_set(v___x_5929_, 1, v___x_5928_);
return l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2(v___x_5929_, v___y_5911_, v___y_5912_, v___y_5913_, v___y_5914_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0___boxed(lean_object* v_f_5932_, lean_object* v___y_5933_, lean_object* v___y_5934_, lean_object* v___y_5935_, lean_object* v___y_5936_, lean_object* v___y_5937_){
_start:
{
lean_object* v_res_5938_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0(v_f_5932_, v___y_5933_, v___y_5934_, v___y_5935_, v___y_5936_);
v_res_5938_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5938_, 0, _res.v0);
}
lean_dec(v___y_5936_);
lean_dec_ref(v___y_5935_);
lean_dec(v___y_5934_);
lean_dec_ref(v___y_5933_);
return v_res_5938_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__3(lean_object* v_as_5939_, size_t v_i_5940_, size_t v_stop_5941_, lean_object* v_b_5942_, lean_object* v___y_5943_, lean_object* v___y_5944_, lean_object* v___y_5945_, lean_object* v___y_5946_){
_start:
{
uint8_t v___x_5948_; 
v___x_5948_ = lean_usize_dec_eq(v_i_5940_, v_stop_5941_);
if (v___x_5948_ == 0)
{
lean_object* v___x_5949_; lean_object* v___y_5950_; uint8_t v___y_5951_; 
v___x_5949_ = lean_array_uget_borrowed(v_as_5939_, v_i_5940_);
lean_inc(v___x_5949_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0(v___x_5949_, v___y_5943_, v___y_5944_, v___y_5945_, v___y_5946_);
v___y_5950_ = _res.v0;
v___y_5951_ = _res.v1;
}
if (v___y_5951_ == 0)
{
size_t v___x_5952_; size_t v___x_5953_; 
v___x_5952_ = ((size_t)1ULL);
v___x_5953_ = lean_usize_add(v_i_5940_, v___x_5952_);
v_i_5940_ = v___x_5953_;
v_b_5942_ = v___y_5950_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_5950_, v___y_5951_};
return _res;
}
}
else
{
uint8_t v_tag_5956_; 
v_tag_5956_ = 0;
struct lean_results_1 _res = {v_b_5942_, v_tag_5956_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__3___boxed(lean_object* v_as_5957_, lean_object* v_i_5958_, lean_object* v_stop_5959_, lean_object* v_b_5960_, lean_object* v___y_5961_, lean_object* v___y_5962_, lean_object* v___y_5963_, lean_object* v___y_5964_, lean_object* v___y_5965_){
_start:
{
size_t v_i_boxed_5966_; size_t v_stop_boxed_5967_; lean_object* v_res_5968_; 
v_i_boxed_5966_ = lean_unbox_usize(v_i_5958_);
lean_dec(v_i_5958_);
v_stop_boxed_5967_ = lean_unbox_usize(v_stop_5959_);
lean_dec(v_stop_5959_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__3(v_as_5957_, v_i_boxed_5966_, v_stop_boxed_5967_, v_b_5960_, v___y_5961_, v___y_5962_, v___y_5963_, v___y_5964_);
v_res_5968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5968_, 0, _res.v0);
}
lean_dec(v___y_5964_);
lean_dec_ref(v___y_5963_);
lean_dec(v___y_5962_);
lean_dec_ref(v___y_5961_);
lean_dec_ref(v_as_5957_);
return v_res_5968_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg(lean_object* v_as_5969_, size_t v_i_5970_, size_t v_stop_5971_, lean_object* v_b_5972_){
_start:
{
uint8_t v___x_5973_; 
v___x_5973_ = lean_usize_dec_eq(v_i_5970_, v_stop_5971_);
if (v___x_5973_ == 0)
{
lean_object* v___x_5974_; lean_object* v___x_5975_; lean_object* v___x_5976_; size_t v___x_5977_; size_t v___x_5978_; 
v___x_5974_ = lean_array_uget_borrowed(v_as_5969_, v_i_5970_);
lean_inc(v___x_5974_);
v___x_5975_ = lean_task_get_own(v___x_5974_);
v___x_5976_ = l_Lean_Meta_LazyDiscrTree_InitResults_append___redArg(v_b_5972_, v___x_5975_);
v___x_5977_ = ((size_t)1ULL);
v___x_5978_ = lean_usize_add(v_i_5970_, v___x_5977_);
v_i_5970_ = v___x_5978_;
v_b_5972_ = v___x_5976_;
goto _start;
}
else
{
return v_b_5972_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_as_5980_, lean_object* v_i_5981_, lean_object* v_stop_5982_, lean_object* v_b_5983_){
_start:
{
size_t v_i_boxed_5984_; size_t v_stop_boxed_5985_; lean_object* v_res_5986_; 
v_i_boxed_5984_ = lean_unbox_usize(v_i_5981_);
lean_dec(v_i_5981_);
v_stop_boxed_5985_ = lean_unbox_usize(v_stop_5982_);
lean_dec(v_stop_5982_);
v_res_5986_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg(v_as_5980_, v_i_boxed_5984_, v_stop_boxed_5985_, v_b_5983_);
lean_dec_ref(v_as_5980_);
return v_res_5986_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg(lean_object* v_z_5987_, lean_object* v_tasks_5988_){
_start:
{
lean_object* v___x_5989_; lean_object* v___x_5990_; uint8_t v___x_5991_; 
v___x_5989_ = lean_unsigned_to_nat(0u);
v___x_5990_ = lean_array_get_size(v_tasks_5988_);
v___x_5991_ = lean_nat_dec_lt(v___x_5989_, v___x_5990_);
if (v___x_5991_ == 0)
{
return v_z_5987_;
}
else
{
size_t v___x_5992_; size_t v___x_5993_; lean_object* v___x_5994_; 
v___x_5992_ = ((size_t)0ULL);
v___x_5993_ = lean_usize_of_nat(v___x_5990_);
v___x_5994_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg(v_tasks_5988_, v___x_5992_, v___x_5993_, v_z_5987_);
return v___x_5994_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg___boxed(lean_object* v_z_5995_, lean_object* v_tasks_5996_){
_start:
{
lean_object* v_res_5997_; 
v_res_5997_ = l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg(v_z_5995_, v_tasks_5996_);
lean_dec_ref(v_tasks_5996_);
return v_res_5997_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_5998_; lean_object* v___x_5999_; lean_object* v___x_6000_; 
v___x_5998_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___closed__0));
v___x_5999_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_6000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6000_, 0, v___x_5999_);
lean_ctor_set(v___x_6000_, 1, v___x_5998_);
return v___x_6000_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_6001_; lean_object* v___x_6002_; lean_object* v___x_6003_; 
v___x_6001_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___closed__0));
v___x_6002_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__0);
v___x_6003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6003_, 0, v___x_6002_);
lean_ctor_set(v___x_6003_, 1, v___x_6001_);
return v___x_6003_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg(lean_object* v_cctx_6004_, lean_object* v_ngen_6005_, lean_object* v_env_6006_, lean_object* v_act_6007_, lean_object* v_constantsPerTask_6008_, lean_object* v___y_6009_, lean_object* v___y_6010_, lean_object* v___y_6011_, lean_object* v___y_6012_){
_start:
{
lean_object* v___x_6014_; lean_object* v_moduleData_6015_; lean_object* v_n_6016_; lean_object* v___x_6017_; lean_object* v___x_6018_; lean_object* v___y_6019_; uint8_t v___y_6020_; lean_object* v___x_6021_; lean_object* v_r_6022_; lean_object* v_tree_6023_; lean_object* v_errors_6024_; lean_object* v___x_6025_; uint8_t v___x_6026_; 
v___x_6014_ = l_Lean_Environment_header(v_env_6006_);
v_moduleData_6015_ = lean_ctor_get(v___x_6014_, 7);
lean_inc_ref(v_moduleData_6015_);
lean_dec_ref(v___x_6014_);
v_n_6016_ = lean_array_get_size(v_moduleData_6015_);
lean_dec_ref(v_moduleData_6015_);
v___x_6017_ = lean_unsigned_to_nat(0u);
v___x_6018_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg(v_cctx_6004_, v_env_6006_, v_act_6007_, v_constantsPerTask_6008_, v_n_6016_, v_ngen_6005_, v___x_6018_, v___x_6017_, v___x_6017_, v___x_6017_);
v___y_6019_ = _res.v0;
v___y_6020_ = _res.v1;
}
v___x_6021_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__1);
v_r_6022_ = l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg(v___x_6021_, v___y_6019_);
lean_dec(v___y_6019_);
v_tree_6023_ = lean_ctor_get(v_r_6022_, 0);
lean_inc_ref(v_tree_6023_);
v_errors_6024_ = lean_ctor_get(v_r_6022_, 1);
lean_inc_ref(v_errors_6024_);
lean_dec_ref(v_r_6022_);
v___x_6025_ = lean_array_get_size(v_errors_6024_);
v___x_6026_ = lean_nat_dec_lt(v___x_6017_, v___x_6025_);
if (v___x_6026_ == 0)
{
lean_object* v___x_6027_; uint8_t v_tag_6028_; 
lean_dec_ref(v_errors_6024_);
v___x_6027_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(v_tree_6023_);
v_tag_6028_ = 0;
struct lean_results_1 _res = {v___x_6027_, v_tag_6028_};
return _res;
}
else
{
lean_object* v___x_6029_; size_t v___x_6030_; size_t v___x_6031_; lean_object* v___y_6032_; uint8_t v___y_6033_; 
v___x_6029_ = lean_box(0);
v___x_6030_ = ((size_t)0ULL);
v___x_6031_ = lean_usize_of_nat(v___x_6025_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__3(v_errors_6024_, v___x_6030_, v___x_6031_, v___x_6029_, v___y_6009_, v___y_6010_, v___y_6011_, v___y_6012_);
v___y_6032_ = _res.v0;
v___y_6033_ = _res.v1;
}
lean_dec_ref(v_errors_6024_);
if (v___y_6033_ == 0)
{
lean_object* v___x_6034_; uint8_t v_tag_6035_; 
lean_dec(v___y_6032_);
v___x_6034_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(v_tree_6023_);
v_tag_6035_ = 0;
struct lean_results_1 _res = {v___x_6034_, v_tag_6035_};
return _res;
}
else
{
uint8_t v_tag_6036_; 
lean_dec_ref(v_tree_6023_);
v_tag_6036_ = 1;
struct lean_results_1 _res = {v___y_6032_, v_tag_6036_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___boxed(lean_object* v_cctx_6037_, lean_object* v_ngen_6038_, lean_object* v_env_6039_, lean_object* v_act_6040_, lean_object* v_constantsPerTask_6041_, lean_object* v___y_6042_, lean_object* v___y_6043_, lean_object* v___y_6044_, lean_object* v___y_6045_, lean_object* v___y_6046_){
_start:
{
lean_object* v_res_6047_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg(v_cctx_6037_, v_ngen_6038_, v_env_6039_, v_act_6040_, v_constantsPerTask_6041_, v___y_6042_, v___y_6043_, v___y_6044_, v___y_6045_);
v_res_6047_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6047_, 0, _res.v0);
}
lean_dec(v___y_6045_);
lean_dec_ref(v___y_6044_);
lean_dec(v___y_6043_);
lean_dec_ref(v___y_6042_);
lean_dec(v_constantsPerTask_6041_);
return v_res_6047_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___lam__0(lean_object* v_a_6048_, lean_object* v___x_6049_, lean_object* v_addEntry_6050_, lean_object* v_constantsPerTask_6051_, lean_object* v_droppedEntriesRef_6052_, lean_object* v_droppedKeys_6053_, lean_object* v___y_6054_, lean_object* v___y_6055_, lean_object* v___y_6056_, lean_object* v___y_6057_){
_start:
{
lean_object* v___x_6059_; lean_object* v_env_6060_; lean_object* v___x_6061_; lean_object* v___y_6062_; uint8_t v___y_6063_; 
v___x_6059_ = lean_st_ref_get(v___y_6057_);
v_env_6060_ = lean_ctor_get(v___x_6059_, 0);
lean_inc_ref(v_env_6060_);
lean_dec(v___x_6059_);
lean_inc_ref(v_a_6048_);
v___x_6061_ = l_Lean_Meta_LazyDiscrTree_createTreeCtx(v_a_6048_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg(v___x_6061_, v___x_6049_, v_env_6060_, v_addEntry_6050_, v_constantsPerTask_6051_, v___y_6054_, v___y_6055_, v___y_6056_, v___y_6057_);
v___y_6062_ = _res.v0;
v___y_6063_ = _res.v1;
}
if (v___y_6063_ == 0)
{
if (lean_obj_tag(v_droppedEntriesRef_6052_) == 1)
{
lean_object* v_val_6064_; lean_object* v___x_6066_; uint8_t v_isShared_6067_; uint8_t v_isSharedCheck_6084_; 
v_val_6064_ = lean_ctor_get(v_droppedEntriesRef_6052_, 0);
v_isSharedCheck_6084_ = !lean_is_exclusive(v_droppedEntriesRef_6052_);
if (v_isSharedCheck_6084_ == 0)
{
v___x_6066_ = v_droppedEntriesRef_6052_;
v_isShared_6067_ = v_isSharedCheck_6084_;
goto v_resetjp_6065_;
}
else
{
lean_inc(v_val_6064_);
lean_dec(v_droppedEntriesRef_6052_);
v___x_6066_ = lean_box(0);
v_isShared_6067_ = v_isSharedCheck_6084_;
goto v_resetjp_6065_;
}
v_resetjp_6065_:
{
lean_object* v___y_6068_; uint8_t v___y_6069_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(v___y_6062_, v_droppedKeys_6053_, v___y_6054_, v___y_6055_, v___y_6056_, v___y_6057_);
v___y_6068_ = _res.v0;
v___y_6069_ = _res.v1;
}
lean_dec(v_droppedKeys_6053_);
if (v___y_6069_ == 0)
{
lean_object* v_fst_6070_; lean_object* v_snd_6071_; lean_object* v___x_6072_; lean_object* v___y_6074_; 
v_fst_6070_ = lean_ctor_get(v___y_6068_, 0);
lean_inc(v_fst_6070_);
v_snd_6071_ = lean_ctor_get(v___y_6068_, 1);
lean_inc(v_snd_6071_);
lean_dec(v___y_6068_);
v___x_6072_ = lean_st_ref_get(v_val_6064_);
if (!lean_is_scalar(v___x_6072_))
{
lean_object* v_val_6082_; 
v_val_6082_ = lean_ctor_get(v___x_6072_, 0);
lean_inc(v_val_6082_);
lean_dec_ref_known(v___x_6072_, 1);
v___y_6074_ = v_val_6082_;
goto v___jp_6073_;
}
else
{
lean_object* v___x_6081_; 
v___x_6081_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___y_6074_ = v___x_6081_;
goto v___jp_6073_;
}
v___jp_6073_:
{
lean_object* v___x_6075_; lean_object* v___x_6077_; 
v___x_6075_ = l_Array_append___redArg(v___y_6074_, v_fst_6070_);
lean_dec(v_fst_6070_);
if (v_isShared_6067_ == 0)
{
lean_ctor_set(v___x_6066_, 0, v___x_6075_);
v___x_6077_ = v___x_6066_;
goto v_reusejp_6076_;
}
else
{
lean_object* v_reuseFailAlloc_6080_; 
v_reuseFailAlloc_6080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6080_, 0, v___x_6075_);
v___x_6077_ = v_reuseFailAlloc_6080_;
goto v_reusejp_6076_;
}
v_reusejp_6076_:
{
lean_object* v___x_6078_; uint8_t v_tag_6079_; 
v___x_6078_ = lean_st_ref_swap(v_val_6064_, v___x_6077_);
lean_dec(v_val_6064_);
lean_dec(v___x_6078_);
v_tag_6079_ = 0;
struct lean_results_1 _res = {v_snd_6071_, v_tag_6079_};
return _res;
}
}
}
else
{
uint8_t v_tag_6083_; 
lean_del_object(v___x_6066_);
lean_dec(v_val_6064_);
v_tag_6083_ = 1;
struct lean_results_1 _res = {v___y_6068_, v_tag_6083_};
return _res;
}
}
}
else
{
lean_dec(v_droppedEntriesRef_6052_);
return l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v___y_6062_, v_droppedKeys_6053_, v___y_6054_, v___y_6055_, v___y_6056_, v___y_6057_);
}
}
else
{
lean_dec(v_droppedKeys_6053_);
lean_dec(v_droppedEntriesRef_6052_);
struct lean_results_1 _res = {v___y_6062_, v___y_6063_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___lam__0___boxed(lean_object* v_a_6087_, lean_object* v___x_6088_, lean_object* v_addEntry_6089_, lean_object* v_constantsPerTask_6090_, lean_object* v_droppedEntriesRef_6091_, lean_object* v_droppedKeys_6092_, lean_object* v___y_6093_, lean_object* v___y_6094_, lean_object* v___y_6095_, lean_object* v___y_6096_, lean_object* v___y_6097_){
_start:
{
lean_object* v_res_6098_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___lam__0(v_a_6087_, v___x_6088_, v_addEntry_6089_, v_constantsPerTask_6090_, v_droppedEntriesRef_6091_, v_droppedKeys_6092_, v___y_6093_, v___y_6094_, v___y_6095_, v___y_6096_);
v_res_6098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6098_, 0, _res.v0);
}
lean_dec(v___y_6096_);
lean_dec_ref(v___y_6095_);
lean_dec(v___y_6094_);
lean_dec_ref(v___y_6093_);
lean_dec(v_constantsPerTask_6090_);
lean_dec_ref(v_a_6087_);
return v_res_6098_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg(lean_object* v_ref_6100_, lean_object* v_addEntry_6101_, lean_object* v_droppedKeys_6102_, lean_object* v_constantsPerTask_6103_, lean_object* v_droppedEntriesRef_6104_, lean_object* v_ty_6105_, lean_object* v_a_6106_, lean_object* v_a_6107_, lean_object* v_a_6108_, lean_object* v_a_6109_){
_start:
{
lean_object* v_a_6112_; lean_object* v___x_6121_; lean_object* v_ngen_6122_; lean_object* v_namePrefix_6123_; lean_object* v_idx_6124_; lean_object* v___x_6126_; uint8_t v_isShared_6127_; uint8_t v_isSharedCheck_6163_; 
v___x_6121_ = lean_st_ref_get(v_a_6109_);
v_ngen_6122_ = lean_ctor_get(v___x_6121_, 2);
lean_inc_ref(v_ngen_6122_);
lean_dec(v___x_6121_);
v_namePrefix_6123_ = lean_ctor_get(v_ngen_6122_, 0);
v_idx_6124_ = lean_ctor_get(v_ngen_6122_, 1);
v_isSharedCheck_6163_ = !lean_is_exclusive(v_ngen_6122_);
if (v_isSharedCheck_6163_ == 0)
{
v___x_6126_ = v_ngen_6122_;
v_isShared_6127_ = v_isSharedCheck_6163_;
goto v_resetjp_6125_;
}
else
{
lean_inc(v_idx_6124_);
lean_inc(v_namePrefix_6123_);
lean_dec(v_ngen_6122_);
v___x_6126_ = lean_box(0);
v_isShared_6127_ = v_isSharedCheck_6163_;
goto v_resetjp_6125_;
}
v___jp_6111_:
{
lean_object* v___y_6113_; uint8_t v___y_6114_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_getMatch___redArg(v_a_6112_, v_ty_6105_, v_a_6106_, v_a_6107_, v_a_6108_, v_a_6109_);
v___y_6113_ = _res.v0;
v___y_6114_ = _res.v1;
}
if (v___y_6114_ == 0)
{
lean_object* v_fst_6115_; lean_object* v_snd_6116_; lean_object* v___x_6117_; lean_object* v___x_6118_; uint8_t v_tag_6119_; 
v_fst_6115_ = lean_ctor_get(v___y_6113_, 0);
lean_inc(v_fst_6115_);
v_snd_6116_ = lean_ctor_get(v___y_6113_, 1);
lean_inc(v_snd_6116_);
lean_dec(v___y_6113_);
v___x_6117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6117_, 0, v_snd_6116_);
v___x_6118_ = lean_st_ref_swap(v_ref_6100_, v___x_6117_);
lean_dec(v___x_6118_);
v_tag_6119_ = 0;
struct lean_results_1 _res = {v_fst_6115_, v_tag_6119_};
return _res;
}
else
{
uint8_t v_tag_6120_; 
v_tag_6120_ = 1;
struct lean_results_1 _res = {v___y_6113_, v_tag_6120_};
return _res;
}
}
v_resetjp_6125_:
{
lean_object* v___x_6128_; lean_object* v___x_6129_; lean_object* v___x_6131_; 
lean_inc(v_idx_6124_);
lean_inc(v_namePrefix_6123_);
v___x_6128_ = l_Lean_Name_num___override(v_namePrefix_6123_, v_idx_6124_);
v___x_6129_ = lean_unsigned_to_nat(1u);
if (v_isShared_6127_ == 0)
{
lean_ctor_set(v___x_6126_, 1, v___x_6129_);
lean_ctor_set(v___x_6126_, 0, v___x_6128_);
v___x_6131_ = v___x_6126_;
goto v_reusejp_6130_;
}
else
{
lean_object* v_reuseFailAlloc_6162_; 
v_reuseFailAlloc_6162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6162_, 0, v___x_6128_);
lean_ctor_set(v_reuseFailAlloc_6162_, 1, v___x_6129_);
v___x_6131_ = v_reuseFailAlloc_6162_;
goto v_reusejp_6130_;
}
v_reusejp_6130_:
{
lean_object* v___f_6132_; lean_object* v___x_6133_; lean_object* v___x_6134_; lean_object* v___x_6135_; lean_object* v_env_6136_; lean_object* v_nextMacroScope_6137_; lean_object* v_auxDeclNGen_6138_; lean_object* v_traceState_6139_; lean_object* v_cache_6140_; lean_object* v_recordedDeps_6141_; lean_object* v_messages_6142_; lean_object* v_infoState_6143_; lean_object* v_snapshotTasks_6144_; lean_object* v___x_6146_; uint8_t v_isShared_6147_; uint8_t v_isSharedCheck_6160_; 
lean_inc_ref(v_a_6108_);
v___f_6132_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_6132_, 0, v_a_6108_);
lean_closure_set(v___f_6132_, 1, v___x_6131_);
lean_closure_set(v___f_6132_, 2, v_addEntry_6101_);
lean_closure_set(v___f_6132_, 3, v_constantsPerTask_6103_);
lean_closure_set(v___f_6132_, 4, v_droppedEntriesRef_6104_);
lean_closure_set(v___f_6132_, 5, v_droppedKeys_6102_);
v___x_6133_ = lean_nat_add(v_idx_6124_, v___x_6129_);
lean_dec(v_idx_6124_);
v___x_6134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6134_, 0, v_namePrefix_6123_);
lean_ctor_set(v___x_6134_, 1, v___x_6133_);
v___x_6135_ = lean_st_ref_take(v_a_6109_);
v_env_6136_ = lean_ctor_get(v___x_6135_, 0);
v_nextMacroScope_6137_ = lean_ctor_get(v___x_6135_, 1);
v_auxDeclNGen_6138_ = lean_ctor_get(v___x_6135_, 3);
v_traceState_6139_ = lean_ctor_get(v___x_6135_, 4);
v_cache_6140_ = lean_ctor_get(v___x_6135_, 5);
v_recordedDeps_6141_ = lean_ctor_get(v___x_6135_, 6);
v_messages_6142_ = lean_ctor_get(v___x_6135_, 7);
v_infoState_6143_ = lean_ctor_get(v___x_6135_, 8);
v_snapshotTasks_6144_ = lean_ctor_get(v___x_6135_, 9);
v_isSharedCheck_6160_ = !lean_is_exclusive(v___x_6135_);
if (v_isSharedCheck_6160_ == 0)
{
lean_object* v_unused_6161_; 
v_unused_6161_ = lean_ctor_get(v___x_6135_, 2);
lean_dec(v_unused_6161_);
v___x_6146_ = v___x_6135_;
v_isShared_6147_ = v_isSharedCheck_6160_;
goto v_resetjp_6145_;
}
else
{
lean_inc(v_snapshotTasks_6144_);
lean_inc(v_infoState_6143_);
lean_inc(v_messages_6142_);
lean_inc(v_recordedDeps_6141_);
lean_inc(v_cache_6140_);
lean_inc(v_traceState_6139_);
lean_inc(v_auxDeclNGen_6138_);
lean_inc(v_nextMacroScope_6137_);
lean_inc(v_env_6136_);
lean_dec(v___x_6135_);
v___x_6146_ = lean_box(0);
v_isShared_6147_ = v_isSharedCheck_6160_;
goto v_resetjp_6145_;
}
v_resetjp_6145_:
{
lean_object* v___x_6149_; 
if (v_isShared_6147_ == 0)
{
lean_ctor_set(v___x_6146_, 2, v___x_6134_);
v___x_6149_ = v___x_6146_;
goto v_reusejp_6148_;
}
else
{
lean_object* v_reuseFailAlloc_6159_; 
v_reuseFailAlloc_6159_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6159_, 0, v_env_6136_);
lean_ctor_set(v_reuseFailAlloc_6159_, 1, v_nextMacroScope_6137_);
lean_ctor_set(v_reuseFailAlloc_6159_, 2, v___x_6134_);
lean_ctor_set(v_reuseFailAlloc_6159_, 3, v_auxDeclNGen_6138_);
lean_ctor_set(v_reuseFailAlloc_6159_, 4, v_traceState_6139_);
lean_ctor_set(v_reuseFailAlloc_6159_, 5, v_cache_6140_);
lean_ctor_set(v_reuseFailAlloc_6159_, 6, v_recordedDeps_6141_);
lean_ctor_set(v_reuseFailAlloc_6159_, 7, v_messages_6142_);
lean_ctor_set(v_reuseFailAlloc_6159_, 8, v_infoState_6143_);
lean_ctor_set(v_reuseFailAlloc_6159_, 9, v_snapshotTasks_6144_);
v___x_6149_ = v_reuseFailAlloc_6159_;
goto v_reusejp_6148_;
}
v_reusejp_6148_:
{
lean_object* v___x_6150_; lean_object* v___x_6151_; 
v___x_6150_ = lean_st_ref_put(v_a_6109_, v___x_6149_);
v___x_6151_ = lean_st_ref_get(v_ref_6100_);
if (!lean_is_scalar(v___x_6151_))
{
lean_object* v_val_6158_; 
lean_dec_ref(v___f_6132_);
v_val_6158_ = lean_ctor_get(v___x_6151_, 0);
lean_inc(v_val_6158_);
lean_dec_ref_known(v___x_6151_, 1);
v_a_6112_ = v_val_6158_;
goto v___jp_6111_;
}
else
{
lean_object* v___x_6152_; lean_object* v___x_6153_; lean_object* v___x_6154_; lean_object* v___y_6155_; uint8_t v___y_6156_; 
v___x_6152_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_6108_);
v___x_6153_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___closed__0));
v___x_6154_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(v___x_6153_, v___x_6152_, v___f_6132_, v___x_6154_, v_a_6106_, v_a_6107_, v_a_6108_, v_a_6109_);
v___y_6155_ = _res.v0;
v___y_6156_ = _res.v1;
}
lean_dec_ref(v___x_6152_);
if (v___y_6156_ == 0)
{
v_a_6112_ = v___y_6155_;
goto v___jp_6111_;
}
else
{
uint8_t v_tag_6157_; 
lean_dec_ref(v_ty_6105_);
v_tag_6157_ = 1;
struct lean_results_1 _res = {v___y_6155_, v_tag_6157_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___boxed(lean_object* v_ref_6164_, lean_object* v_addEntry_6165_, lean_object* v_droppedKeys_6166_, lean_object* v_constantsPerTask_6167_, lean_object* v_droppedEntriesRef_6168_, lean_object* v_ty_6169_, lean_object* v_a_6170_, lean_object* v_a_6171_, lean_object* v_a_6172_, lean_object* v_a_6173_, lean_object* v_a_6174_){
_start:
{
lean_object* v_res_6175_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg(v_ref_6164_, v_addEntry_6165_, v_droppedKeys_6166_, v_constantsPerTask_6167_, v_droppedEntriesRef_6168_, v_ty_6169_, v_a_6170_, v_a_6171_, v_a_6172_, v_a_6173_);
v_res_6175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6175_, 0, _res.v0);
}
lean_dec(v_a_6173_);
lean_dec_ref(v_a_6172_);
lean_dec(v_a_6171_);
lean_dec_ref(v_a_6170_);
lean_dec(v_ref_6164_);
return v_res_6175_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findImportMatches(lean_object* v_00_u03b1_6176_, lean_object* v_ref_6177_, lean_object* v_addEntry_6178_, lean_object* v_droppedKeys_6179_, lean_object* v_constantsPerTask_6180_, lean_object* v_droppedEntriesRef_6181_, lean_object* v_ty_6182_, lean_object* v_a_6183_, lean_object* v_a_6184_, lean_object* v_a_6185_, lean_object* v_a_6186_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg(v_ref_6177_, v_addEntry_6178_, v_droppedKeys_6179_, v_constantsPerTask_6180_, v_droppedEntriesRef_6181_, v_ty_6182_, v_a_6183_, v_a_6184_, v_a_6185_, v_a_6186_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___boxed(lean_object* v_00_u03b1_6190_, lean_object* v_ref_6191_, lean_object* v_addEntry_6192_, lean_object* v_droppedKeys_6193_, lean_object* v_constantsPerTask_6194_, lean_object* v_droppedEntriesRef_6195_, lean_object* v_ty_6196_, lean_object* v_a_6197_, lean_object* v_a_6198_, lean_object* v_a_6199_, lean_object* v_a_6200_, lean_object* v_a_6201_){
_start:
{
lean_object* v_res_6202_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_findImportMatches(v_00_u03b1_6190_, v_ref_6191_, v_addEntry_6192_, v_droppedKeys_6193_, v_constantsPerTask_6194_, v_droppedEntriesRef_6195_, v_ty_6196_, v_a_6197_, v_a_6198_, v_a_6199_, v_a_6200_);
v_res_6202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6202_, 0, _res.v0);
}
lean_dec(v_a_6200_);
lean_dec_ref(v_a_6199_);
lean_dec(v_a_6198_);
lean_dec_ref(v_a_6197_);
lean_dec(v_ref_6191_);
return v_res_6202_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0(lean_object* v_00_u03b1_6203_, lean_object* v_cctx_6204_, lean_object* v_ngen_6205_, lean_object* v_env_6206_, lean_object* v_act_6207_, lean_object* v_constantsPerTask_6208_, lean_object* v___y_6209_, lean_object* v___y_6210_, lean_object* v___y_6211_, lean_object* v___y_6212_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg(v_cctx_6204_, v_ngen_6205_, v_env_6206_, v_act_6207_, v_constantsPerTask_6208_, v___y_6209_, v___y_6210_, v___y_6211_, v___y_6212_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___boxed(lean_object* v_00_u03b1_6216_, lean_object* v_cctx_6217_, lean_object* v_ngen_6218_, lean_object* v_env_6219_, lean_object* v_act_6220_, lean_object* v_constantsPerTask_6221_, lean_object* v___y_6222_, lean_object* v___y_6223_, lean_object* v___y_6224_, lean_object* v___y_6225_, lean_object* v___y_6226_){
_start:
{
lean_object* v_res_6227_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0(v_00_u03b1_6216_, v_cctx_6217_, v_ngen_6218_, v_env_6219_, v_act_6220_, v_constantsPerTask_6221_, v___y_6222_, v___y_6223_, v___y_6224_, v___y_6225_);
v_res_6227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6227_, 0, _res.v0);
}
lean_dec(v___y_6225_);
lean_dec_ref(v___y_6224_);
lean_dec(v___y_6223_);
lean_dec_ref(v___y_6222_);
lean_dec(v_constantsPerTask_6221_);
return v_res_6227_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1(lean_object* v_00_u03b1_6228_, lean_object* v_cctx_6229_, lean_object* v_env_6230_, lean_object* v_act_6231_, lean_object* v_constantsPerTask_6232_, lean_object* v_n_6233_, lean_object* v_ngen_6234_, lean_object* v_tasks_6235_, lean_object* v_start_6236_, lean_object* v_cnt_6237_, lean_object* v_idx_6238_, lean_object* v___y_6239_, lean_object* v___y_6240_, lean_object* v___y_6241_, lean_object* v___y_6242_){
_start:
{
return l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg(v_cctx_6229_, v_env_6230_, v_act_6231_, v_constantsPerTask_6232_, v_n_6233_, v_ngen_6234_, v_tasks_6235_, v_start_6236_, v_cnt_6237_, v_idx_6238_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___boxed(lean_object* v_00_u03b1_6246_, lean_object* v_cctx_6247_, lean_object* v_env_6248_, lean_object* v_act_6249_, lean_object* v_constantsPerTask_6250_, lean_object* v_n_6251_, lean_object* v_ngen_6252_, lean_object* v_tasks_6253_, lean_object* v_start_6254_, lean_object* v_cnt_6255_, lean_object* v_idx_6256_, lean_object* v___y_6257_, lean_object* v___y_6258_, lean_object* v___y_6259_, lean_object* v___y_6260_, lean_object* v___y_6261_){
_start:
{
lean_object* v_res_6262_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1(v_00_u03b1_6246_, v_cctx_6247_, v_env_6248_, v_act_6249_, v_constantsPerTask_6250_, v_n_6251_, v_ngen_6252_, v_tasks_6253_, v_start_6254_, v_cnt_6255_, v_idx_6256_, v___y_6257_, v___y_6258_, v___y_6259_, v___y_6260_);
v_res_6262_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6262_, 0, _res.v0);
}
lean_dec(v___y_6260_);
lean_dec_ref(v___y_6259_);
lean_dec(v___y_6258_);
lean_dec_ref(v___y_6257_);
lean_dec(v_constantsPerTask_6250_);
return v_res_6262_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2(lean_object* v_00_u03b1_6263_, lean_object* v_z_6264_, lean_object* v_tasks_6265_){
_start:
{
lean_object* v___x_6266_; 
v___x_6266_ = l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg(v_z_6264_, v_tasks_6265_);
return v___x_6266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___boxed(lean_object* v_00_u03b1_6267_, lean_object* v_z_6268_, lean_object* v_tasks_6269_){
_start:
{
lean_object* v_res_6270_; 
v_res_6270_ = l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2(v_00_u03b1_6267_, v_z_6268_, v_tasks_6269_);
lean_dec_ref(v_tasks_6269_);
return v_res_6270_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5(lean_object* v_00_u03b1_6271_, lean_object* v_as_6272_, size_t v_i_6273_, size_t v_stop_6274_, lean_object* v_b_6275_){
_start:
{
lean_object* v___x_6276_; 
v___x_6276_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg(v_as_6272_, v_i_6273_, v_stop_6274_, v_b_6275_);
return v___x_6276_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b1_6277_, lean_object* v_as_6278_, lean_object* v_i_6279_, lean_object* v_stop_6280_, lean_object* v_b_6281_){
_start:
{
size_t v_i_boxed_6282_; size_t v_stop_boxed_6283_; lean_object* v_res_6284_; 
v_i_boxed_6282_ = lean_unbox_usize(v_i_6279_);
lean_dec(v_i_6279_);
v_stop_boxed_6283_ = lean_unbox_usize(v_stop_6280_);
lean_dec(v_stop_6280_);
v_res_6284_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5(v_00_u03b1_6277_, v_as_6278_, v_i_boxed_6282_, v_stop_boxed_6283_, v_b_6281_);
lean_dec_ref(v_as_6278_);
return v_res_6284_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg(lean_object* v___y_6285_){
_start:
{
lean_object* v___x_6287_; lean_object* v_ngen_6288_; lean_object* v_namePrefix_6289_; lean_object* v_idx_6290_; lean_object* v___x_6292_; uint8_t v_isShared_6293_; uint8_t v_isSharedCheck_6321_; 
v___x_6287_ = lean_st_ref_get(v___y_6285_);
v_ngen_6288_ = lean_ctor_get(v___x_6287_, 2);
lean_inc_ref(v_ngen_6288_);
lean_dec(v___x_6287_);
v_namePrefix_6289_ = lean_ctor_get(v_ngen_6288_, 0);
v_idx_6290_ = lean_ctor_get(v_ngen_6288_, 1);
v_isSharedCheck_6321_ = !lean_is_exclusive(v_ngen_6288_);
if (v_isSharedCheck_6321_ == 0)
{
v___x_6292_ = v_ngen_6288_;
v_isShared_6293_ = v_isSharedCheck_6321_;
goto v_resetjp_6291_;
}
else
{
lean_inc(v_idx_6290_);
lean_inc(v_namePrefix_6289_);
lean_dec(v_ngen_6288_);
v___x_6292_ = lean_box(0);
v_isShared_6293_ = v_isSharedCheck_6321_;
goto v_resetjp_6291_;
}
v_resetjp_6291_:
{
lean_object* v___x_6294_; lean_object* v___x_6295_; lean_object* v___x_6297_; 
lean_inc(v_idx_6290_);
lean_inc(v_namePrefix_6289_);
v___x_6294_ = l_Lean_Name_num___override(v_namePrefix_6289_, v_idx_6290_);
v___x_6295_ = lean_unsigned_to_nat(1u);
if (v_isShared_6293_ == 0)
{
lean_ctor_set(v___x_6292_, 1, v___x_6295_);
lean_ctor_set(v___x_6292_, 0, v___x_6294_);
v___x_6297_ = v___x_6292_;
goto v_reusejp_6296_;
}
else
{
lean_object* v_reuseFailAlloc_6320_; 
v_reuseFailAlloc_6320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6320_, 0, v___x_6294_);
lean_ctor_set(v_reuseFailAlloc_6320_, 1, v___x_6295_);
v___x_6297_ = v_reuseFailAlloc_6320_;
goto v_reusejp_6296_;
}
v_reusejp_6296_:
{
lean_object* v___x_6298_; lean_object* v___x_6299_; lean_object* v___x_6300_; lean_object* v_env_6301_; lean_object* v_nextMacroScope_6302_; lean_object* v_auxDeclNGen_6303_; lean_object* v_traceState_6304_; lean_object* v_cache_6305_; lean_object* v_recordedDeps_6306_; lean_object* v_messages_6307_; lean_object* v_infoState_6308_; lean_object* v_snapshotTasks_6309_; lean_object* v___x_6311_; uint8_t v_isShared_6312_; uint8_t v_isSharedCheck_6318_; 
v___x_6298_ = lean_nat_add(v_idx_6290_, v___x_6295_);
lean_dec(v_idx_6290_);
v___x_6299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6299_, 0, v_namePrefix_6289_);
lean_ctor_set(v___x_6299_, 1, v___x_6298_);
v___x_6300_ = lean_st_ref_take(v___y_6285_);
v_env_6301_ = lean_ctor_get(v___x_6300_, 0);
v_nextMacroScope_6302_ = lean_ctor_get(v___x_6300_, 1);
v_auxDeclNGen_6303_ = lean_ctor_get(v___x_6300_, 3);
v_traceState_6304_ = lean_ctor_get(v___x_6300_, 4);
v_cache_6305_ = lean_ctor_get(v___x_6300_, 5);
v_recordedDeps_6306_ = lean_ctor_get(v___x_6300_, 6);
v_messages_6307_ = lean_ctor_get(v___x_6300_, 7);
v_infoState_6308_ = lean_ctor_get(v___x_6300_, 8);
v_snapshotTasks_6309_ = lean_ctor_get(v___x_6300_, 9);
v_isSharedCheck_6318_ = !lean_is_exclusive(v___x_6300_);
if (v_isSharedCheck_6318_ == 0)
{
lean_object* v_unused_6319_; 
v_unused_6319_ = lean_ctor_get(v___x_6300_, 2);
lean_dec(v_unused_6319_);
v___x_6311_ = v___x_6300_;
v_isShared_6312_ = v_isSharedCheck_6318_;
goto v_resetjp_6310_;
}
else
{
lean_inc(v_snapshotTasks_6309_);
lean_inc(v_infoState_6308_);
lean_inc(v_messages_6307_);
lean_inc(v_recordedDeps_6306_);
lean_inc(v_cache_6305_);
lean_inc(v_traceState_6304_);
lean_inc(v_auxDeclNGen_6303_);
lean_inc(v_nextMacroScope_6302_);
lean_inc(v_env_6301_);
lean_dec(v___x_6300_);
v___x_6311_ = lean_box(0);
v_isShared_6312_ = v_isSharedCheck_6318_;
goto v_resetjp_6310_;
}
v_resetjp_6310_:
{
lean_object* v___x_6314_; 
if (v_isShared_6312_ == 0)
{
lean_ctor_set(v___x_6311_, 2, v___x_6299_);
v___x_6314_ = v___x_6311_;
goto v_reusejp_6313_;
}
else
{
lean_object* v_reuseFailAlloc_6317_; 
v_reuseFailAlloc_6317_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6317_, 0, v_env_6301_);
lean_ctor_set(v_reuseFailAlloc_6317_, 1, v_nextMacroScope_6302_);
lean_ctor_set(v_reuseFailAlloc_6317_, 2, v___x_6299_);
lean_ctor_set(v_reuseFailAlloc_6317_, 3, v_auxDeclNGen_6303_);
lean_ctor_set(v_reuseFailAlloc_6317_, 4, v_traceState_6304_);
lean_ctor_set(v_reuseFailAlloc_6317_, 5, v_cache_6305_);
lean_ctor_set(v_reuseFailAlloc_6317_, 6, v_recordedDeps_6306_);
lean_ctor_set(v_reuseFailAlloc_6317_, 7, v_messages_6307_);
lean_ctor_set(v_reuseFailAlloc_6317_, 8, v_infoState_6308_);
lean_ctor_set(v_reuseFailAlloc_6317_, 9, v_snapshotTasks_6309_);
v___x_6314_ = v_reuseFailAlloc_6317_;
goto v_reusejp_6313_;
}
v_reusejp_6313_:
{
lean_object* v___x_6315_; uint8_t v_tag_6316_; 
v___x_6315_ = lean_st_ref_put(v___y_6285_, v___x_6314_);
v_tag_6316_ = 0;
struct lean_results_1 _res = {v___x_6297_, v_tag_6316_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg___boxed(lean_object* v___y_6322_, lean_object* v___y_6323_){
_start:
{
lean_object* v_res_6324_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg(v___y_6322_);
v_res_6324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6324_, 0, _res.v0);
}
lean_dec(v___y_6322_);
return v_res_6324_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1(lean_object* v___y_6325_, lean_object* v___y_6326_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg(v___y_6326_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___boxed(lean_object* v___y_6330_, lean_object* v___y_6331_, lean_object* v___y_6332_){
_start:
{
lean_object* v_res_6333_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1(v___y_6330_, v___y_6331_);
v_res_6333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6333_, 0, _res.v0);
}
lean_dec(v___y_6331_);
lean_dec_ref(v___y_6330_);
return v_res_6333_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__0(void){
_start:
{
lean_object* v___x_6334_; lean_object* v___x_6335_; lean_object* v___x_6336_; 
v___x_6334_ = lean_unsigned_to_nat(32u);
v___x_6335_ = lean_mk_empty_array_with_capacity(v___x_6334_);
v___x_6336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6336_, 0, v___x_6335_);
return v___x_6336_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__1(void){
_start:
{
size_t v___x_6337_; lean_object* v___x_6338_; lean_object* v___x_6339_; lean_object* v___x_6340_; lean_object* v___x_6341_; lean_object* v___x_6342_; 
v___x_6337_ = ((size_t)5ULL);
v___x_6338_ = lean_unsigned_to_nat(0u);
v___x_6339_ = lean_unsigned_to_nat(32u);
v___x_6340_ = lean_mk_empty_array_with_capacity(v___x_6339_);
v___x_6341_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__0);
v___x_6342_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_6342_, 0, v___x_6341_);
lean_ctor_set(v___x_6342_, 1, v___x_6340_);
lean_ctor_set(v___x_6342_, 2, v___x_6338_);
lean_ctor_set(v___x_6342_, 3, v___x_6338_);
lean_ctor_set_usize(v___x_6342_, 4, v___x_6337_);
return v___x_6342_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__2(void){
_start:
{
lean_object* v___x_6343_; lean_object* v___x_6344_; lean_object* v___x_6345_; lean_object* v___x_6346_; 
v___x_6343_ = lean_box(1);
v___x_6344_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__1);
v___x_6345_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_6346_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6346_, 0, v___x_6345_);
lean_ctor_set(v___x_6346_, 1, v___x_6344_);
lean_ctor_set(v___x_6346_, 2, v___x_6343_);
return v___x_6346_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object* v_msgData_6347_, lean_object* v___y_6348_, lean_object* v___y_6349_){
_start:
{
lean_object* v___x_6351_; lean_object* v_toCold_6352_; lean_object* v_env_6353_; lean_object* v_options_6354_; uint8_t v___x_6355_; lean_object* v_env_6356_; lean_object* v___x_6357_; lean_object* v___x_6358_; lean_object* v___x_6359_; lean_object* v___x_6360_; uint8_t v_tag_6361_; 
v___x_6351_ = lean_st_ref_get(v___y_6349_);
v_toCold_6352_ = lean_ctor_get(v___y_6348_, 0);
v_env_6353_ = lean_ctor_get(v___x_6351_, 0);
lean_inc_ref(v_env_6353_);
lean_dec(v___x_6351_);
v_options_6354_ = lean_ctor_get(v_toCold_6352_, 2);
v___x_6355_ = 0;
v_env_6356_ = l_Lean_Environment_setRecordingDeps(v_env_6353_, v___x_6355_);
v___x_6357_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1);
v___x_6358_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__2);
lean_inc_ref(v_options_6354_);
v___x_6359_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_6359_, 0, v_env_6356_);
lean_ctor_set(v___x_6359_, 1, v___x_6357_);
lean_ctor_set(v___x_6359_, 2, v___x_6358_);
lean_ctor_set(v___x_6359_, 3, v_options_6354_);
v___x_6360_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6360_, 0, v___x_6359_);
lean_ctor_set(v___x_6360_, 1, v_msgData_6347_);
v_tag_6361_ = 0;
struct lean_results_1 _res = {v___x_6360_, v_tag_6361_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___boxed(lean_object* v_msgData_6362_, lean_object* v___y_6363_, lean_object* v___y_6364_, lean_object* v___y_6365_){
_start:
{
lean_object* v_res_6366_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5(v_msgData_6362_, v___y_6363_, v___y_6364_);
v_res_6366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6366_, 0, _res.v0);
}
lean_dec(v___y_6364_);
lean_dec_ref(v___y_6363_);
return v_res_6366_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4(lean_object* v_ref_6367_, lean_object* v_msgData_6368_, uint8_t v_severity_6369_, uint8_t v_isSilent_6370_, lean_object* v___y_6371_, lean_object* v___y_6372_){
_start:
{
lean_object* v___y_6375_; uint8_t v___y_6376_; lean_object* v___y_6377_; lean_object* v___y_6378_; lean_object* v___y_6379_; uint8_t v___y_6380_; lean_object* v___y_6381_; lean_object* v_toCold_6382_; lean_object* v___y_6383_; lean_object* v___y_6412_; lean_object* v___y_6413_; uint8_t v___y_6414_; uint8_t v___y_6415_; lean_object* v___y_6416_; lean_object* v___y_6417_; uint8_t v___y_6418_; lean_object* v___y_6419_; lean_object* v___y_6433_; uint8_t v___y_6434_; lean_object* v___y_6435_; uint8_t v___y_6436_; lean_object* v___y_6437_; uint8_t v___y_6438_; lean_object* v___y_6439_; uint8_t v___y_6443_; uint8_t v___y_6444_; uint8_t v___x_6454_; uint8_t v___y_6456_; uint8_t v___x_6462_; 
v___x_6454_ = 2;
v___x_6462_ = l_Lean_instBEqMessageSeverity_beq(v_severity_6369_, v___x_6454_);
if (v___x_6462_ == 0)
{
v___y_6456_ = v___x_6462_;
goto v___jp_6455_;
}
else
{
uint8_t v___x_6463_; 
lean_inc_ref(v_msgData_6368_);
v___x_6463_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_6368_);
if (v___x_6463_ == 0)
{
v___y_6456_ = v___x_6463_;
goto v___jp_6455_;
}
else
{
lean_object* v___x_6464_; uint8_t v_tag_6465_; 
lean_dec_ref(v_msgData_6368_);
v___x_6464_ = lean_box(0);
v_tag_6465_ = 0;
struct lean_results_1 _res = {v___x_6464_, v_tag_6465_};
return _res;
}
}
v___jp_6374_:
{
lean_object* v_currNamespace_6384_; lean_object* v_openDecls_6385_; lean_object* v___x_6386_; lean_object* v___x_6387_; lean_object* v___x_6388_; lean_object* v___x_6389_; lean_object* v_env_6390_; lean_object* v_nextMacroScope_6391_; lean_object* v_ngen_6392_; lean_object* v_auxDeclNGen_6393_; lean_object* v_traceState_6394_; lean_object* v_cache_6395_; lean_object* v_recordedDeps_6396_; lean_object* v_messages_6397_; lean_object* v_infoState_6398_; lean_object* v_snapshotTasks_6399_; lean_object* v___x_6401_; uint8_t v_isShared_6402_; uint8_t v_isSharedCheck_6410_; 
v_currNamespace_6384_ = lean_ctor_get(v_toCold_6382_, 4);
v_openDecls_6385_ = lean_ctor_get(v_toCold_6382_, 5);
lean_inc(v_openDecls_6385_);
lean_inc(v_currNamespace_6384_);
v___x_6386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6386_, 0, v_currNamespace_6384_);
lean_ctor_set(v___x_6386_, 1, v_openDecls_6385_);
v___x_6387_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_6387_, 0, v___x_6386_);
lean_ctor_set(v___x_6387_, 1, v___y_6378_);
lean_inc_ref(v___y_6375_);
lean_inc_ref(v___y_6377_);
v___x_6388_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_6388_, 0, v___y_6377_);
lean_ctor_set(v___x_6388_, 1, v___y_6381_);
lean_ctor_set(v___x_6388_, 2, v___y_6379_);
lean_ctor_set(v___x_6388_, 3, v___y_6375_);
lean_ctor_set(v___x_6388_, 4, v___x_6387_);
lean_ctor_set_uint8(v___x_6388_, sizeof(void*)*5, v___y_6380_);
lean_ctor_set_uint8(v___x_6388_, sizeof(void*)*5 + 1, v___y_6376_);
lean_ctor_set_uint8(v___x_6388_, sizeof(void*)*5 + 2, v_isSilent_6370_);
v___x_6389_ = lean_st_ref_take(v___y_6383_);
v_env_6390_ = lean_ctor_get(v___x_6389_, 0);
v_nextMacroScope_6391_ = lean_ctor_get(v___x_6389_, 1);
v_ngen_6392_ = lean_ctor_get(v___x_6389_, 2);
v_auxDeclNGen_6393_ = lean_ctor_get(v___x_6389_, 3);
v_traceState_6394_ = lean_ctor_get(v___x_6389_, 4);
v_cache_6395_ = lean_ctor_get(v___x_6389_, 5);
v_recordedDeps_6396_ = lean_ctor_get(v___x_6389_, 6);
v_messages_6397_ = lean_ctor_get(v___x_6389_, 7);
v_infoState_6398_ = lean_ctor_get(v___x_6389_, 8);
v_snapshotTasks_6399_ = lean_ctor_get(v___x_6389_, 9);
v_isSharedCheck_6410_ = !lean_is_exclusive(v___x_6389_);
if (v_isSharedCheck_6410_ == 0)
{
v___x_6401_ = v___x_6389_;
v_isShared_6402_ = v_isSharedCheck_6410_;
goto v_resetjp_6400_;
}
else
{
lean_inc(v_snapshotTasks_6399_);
lean_inc(v_infoState_6398_);
lean_inc(v_messages_6397_);
lean_inc(v_recordedDeps_6396_);
lean_inc(v_cache_6395_);
lean_inc(v_traceState_6394_);
lean_inc(v_auxDeclNGen_6393_);
lean_inc(v_ngen_6392_);
lean_inc(v_nextMacroScope_6391_);
lean_inc(v_env_6390_);
lean_dec(v___x_6389_);
v___x_6401_ = lean_box(0);
v_isShared_6402_ = v_isSharedCheck_6410_;
goto v_resetjp_6400_;
}
v_resetjp_6400_:
{
lean_object* v___x_6403_; lean_object* v___x_6404_; lean_object* v___x_6406_; 
v___x_6403_ = lean_box(0);
v___x_6404_ = l_Lean_MessageLog_add(v___x_6388_, v_messages_6397_);
if (v_isShared_6402_ == 0)
{
lean_ctor_set(v___x_6401_, 7, v___x_6404_);
v___x_6406_ = v___x_6401_;
goto v_reusejp_6405_;
}
else
{
lean_object* v_reuseFailAlloc_6409_; 
v_reuseFailAlloc_6409_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6409_, 0, v_env_6390_);
lean_ctor_set(v_reuseFailAlloc_6409_, 1, v_nextMacroScope_6391_);
lean_ctor_set(v_reuseFailAlloc_6409_, 2, v_ngen_6392_);
lean_ctor_set(v_reuseFailAlloc_6409_, 3, v_auxDeclNGen_6393_);
lean_ctor_set(v_reuseFailAlloc_6409_, 4, v_traceState_6394_);
lean_ctor_set(v_reuseFailAlloc_6409_, 5, v_cache_6395_);
lean_ctor_set(v_reuseFailAlloc_6409_, 6, v_recordedDeps_6396_);
lean_ctor_set(v_reuseFailAlloc_6409_, 7, v___x_6404_);
lean_ctor_set(v_reuseFailAlloc_6409_, 8, v_infoState_6398_);
lean_ctor_set(v_reuseFailAlloc_6409_, 9, v_snapshotTasks_6399_);
v___x_6406_ = v_reuseFailAlloc_6409_;
goto v_reusejp_6405_;
}
v_reusejp_6405_:
{
lean_object* v___x_6407_; uint8_t v_tag_6408_; 
v___x_6407_ = lean_st_ref_put(v___y_6383_, v___x_6406_);
v_tag_6408_ = 0;
struct lean_results_1 _res = {v___x_6403_, v_tag_6408_};
return _res;
}
}
}
v___jp_6411_:
{
lean_object* v_fileName_6420_; lean_object* v_fileMap_6421_; lean_object* v___x_6422_; lean_object* v___y_6423_; uint8_t v___y_6424_; lean_object* v___x_6425_; lean_object* v___x_6426_; lean_object* v___x_6427_; lean_object* v___x_6428_; 
v_fileName_6420_ = lean_ctor_get(v___y_6417_, 0);
v_fileMap_6421_ = lean_ctor_get(v___y_6417_, 1);
v___x_6422_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_6368_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5(v___x_6422_, v___y_6371_, v___y_6372_);
v___y_6423_ = _res.v0;
v___y_6424_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_6421_, 2);
v___x_6425_ = l_Lean_FileMap_toPosition(v_fileMap_6421_, v___y_6416_);
lean_dec(v___y_6416_);
v___x_6426_ = l_Lean_FileMap_toPosition(v_fileMap_6421_, v___y_6419_);
lean_dec(v___y_6419_);
v___x_6427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6427_, 0, v___x_6426_);
v___x_6428_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___closed__0));
if (v___y_6415_ == 0)
{
lean_dec_ref(v___y_6412_);
v___y_6375_ = v___x_6428_;
v___y_6376_ = v___y_6414_;
v___y_6377_ = v_fileName_6420_;
v___y_6378_ = v___y_6423_;
v___y_6379_ = v___x_6427_;
v___y_6380_ = v___y_6418_;
v___y_6381_ = v___x_6425_;
v_toCold_6382_ = v___y_6413_;
v___y_6383_ = v___y_6372_;
goto v___jp_6374_;
}
else
{
uint8_t v___x_6429_; 
lean_inc(v___y_6423_);
v___x_6429_ = l_Lean_MessageData_hasTag(v___y_6412_, v___y_6423_);
if (v___x_6429_ == 0)
{
lean_object* v___x_6430_; uint8_t v_tag_6431_; 
lean_dec_ref_known(v___x_6427_, 1);
lean_dec_ref(v___x_6425_);
lean_dec(v___y_6423_);
v___x_6430_ = lean_box(0);
v_tag_6431_ = 0;
struct lean_results_1 _res = {v___x_6430_, v_tag_6431_};
return _res;
}
else
{
v___y_6375_ = v___x_6428_;
v___y_6376_ = v___y_6414_;
v___y_6377_ = v_fileName_6420_;
v___y_6378_ = v___y_6423_;
v___y_6379_ = v___x_6427_;
v___y_6380_ = v___y_6418_;
v___y_6381_ = v___x_6425_;
v_toCold_6382_ = v___y_6413_;
v___y_6383_ = v___y_6372_;
goto v___jp_6374_;
}
}
}
v___jp_6432_:
{
lean_object* v___x_6440_; 
v___x_6440_ = l_Lean_Syntax_getTailPos_x3f(v___y_6437_, v___y_6438_);
lean_dec(v___y_6437_);
if (!lean_is_scalar(v___x_6440_))
{
lean_object* v_val_6441_; 
v_val_6441_ = lean_ctor_get(v___x_6440_, 0);
lean_inc(v_val_6441_);
lean_dec_ref_known(v___x_6440_, 1);
v___y_6412_ = v___y_6433_;
v___y_6413_ = v___y_6435_;
v___y_6414_ = v___y_6436_;
v___y_6415_ = v___y_6434_;
v___y_6416_ = v___y_6439_;
v___y_6417_ = v___y_6435_;
v___y_6418_ = v___y_6438_;
v___y_6419_ = v_val_6441_;
goto v___jp_6411_;
}
else
{
lean_inc(v___y_6439_);
v___y_6412_ = v___y_6433_;
v___y_6413_ = v___y_6435_;
v___y_6414_ = v___y_6436_;
v___y_6415_ = v___y_6434_;
v___y_6416_ = v___y_6439_;
v___y_6417_ = v___y_6435_;
v___y_6418_ = v___y_6438_;
v___y_6419_ = v___y_6439_;
goto v___jp_6411_;
}
}
v___jp_6442_:
{
lean_object* v_toCold_6445_; lean_object* v_ref_6446_; uint8_t v_suppressElabErrors_6447_; lean_object* v___x_6448_; lean_object* v___f_6449_; lean_object* v_ref_6450_; lean_object* v___x_6451_; 
v_toCold_6445_ = lean_ctor_get(v___y_6371_, 0);
v_ref_6446_ = lean_ctor_get(v___y_6371_, 2);
v_suppressElabErrors_6447_ = lean_ctor_get_uint8(v___y_6371_, sizeof(void*)*3 + 2);
v___x_6448_ = lean_box(v_suppressElabErrors_6447_);
v___f_6449_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___boxed), 2, 1);
lean_closure_set(v___f_6449_, 0, v___x_6448_);
v_ref_6450_ = l_Lean_replaceRef(v_ref_6367_, v_ref_6446_);
v___x_6451_ = l_Lean_Syntax_getPos_x3f(v_ref_6450_, v___y_6443_);
if (!lean_is_scalar(v___x_6451_))
{
lean_object* v_val_6453_; 
v_val_6453_ = lean_ctor_get(v___x_6451_, 0);
lean_inc(v_val_6453_);
lean_dec_ref_known(v___x_6451_, 1);
v___y_6433_ = v___f_6449_;
v___y_6434_ = v_suppressElabErrors_6447_;
v___y_6435_ = v_toCold_6445_;
v___y_6436_ = v___y_6444_;
v___y_6437_ = v_ref_6450_;
v___y_6438_ = v___y_6443_;
v___y_6439_ = v_val_6453_;
goto v___jp_6432_;
}
else
{
lean_object* v___x_6452_; 
v___x_6452_ = lean_unsigned_to_nat(0u);
v___y_6433_ = v___f_6449_;
v___y_6434_ = v_suppressElabErrors_6447_;
v___y_6435_ = v_toCold_6445_;
v___y_6436_ = v___y_6444_;
v___y_6437_ = v_ref_6450_;
v___y_6438_ = v___y_6443_;
v___y_6439_ = v___x_6452_;
goto v___jp_6432_;
}
}
v___jp_6455_:
{
uint8_t v___x_6457_; uint8_t v___x_6458_; 
v___x_6457_ = 1;
v___x_6458_ = l_Lean_instBEqMessageSeverity_beq(v_severity_6369_, v___x_6457_);
if (v___x_6458_ == 0)
{
v___y_6443_ = v___y_6456_;
v___y_6444_ = v_severity_6369_;
goto v___jp_6442_;
}
else
{
lean_object* v___x_6459_; lean_object* v___x_6460_; uint8_t v___x_6461_; 
v___x_6459_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_6371_);
v___x_6460_ = l_Lean_warningAsError;
v___x_6461_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9(v___x_6459_, v___x_6460_);
lean_dec_ref(v___x_6459_);
if (v___x_6461_ == 0)
{
v___y_6443_ = v___y_6456_;
v___y_6444_ = v_severity_6369_;
goto v___jp_6442_;
}
else
{
v___y_6443_ = v___y_6456_;
v___y_6444_ = v___x_6454_;
goto v___jp_6442_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_ref_6466_, lean_object* v_msgData_6467_, lean_object* v_severity_6468_, lean_object* v_isSilent_6469_, lean_object* v___y_6470_, lean_object* v___y_6471_, lean_object* v___y_6472_){
_start:
{
uint8_t v_severity_boxed_6473_; uint8_t v_isSilent_boxed_6474_; lean_object* v_res_6475_; 
v_severity_boxed_6473_ = lean_unbox(v_severity_6468_);
v_isSilent_boxed_6474_ = lean_unbox(v_isSilent_6469_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4(v_ref_6466_, v_msgData_6467_, v_severity_boxed_6473_, v_isSilent_boxed_6474_, v___y_6470_, v___y_6471_);
v_res_6475_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6475_, 0, _res.v0);
}
lean_dec(v___y_6471_);
lean_dec_ref(v___y_6470_);
lean_dec(v_ref_6466_);
return v_res_6475_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2(lean_object* v_msgData_6476_, uint8_t v_severity_6477_, uint8_t v_isSilent_6478_, lean_object* v___y_6479_, lean_object* v___y_6480_){
_start:
{
lean_object* v_ref_6482_; 
v_ref_6482_ = lean_ctor_get(v___y_6479_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4(v_ref_6482_, v_msgData_6476_, v_severity_6477_, v_isSilent_6478_, v___y_6479_, v___y_6480_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2___boxed(lean_object* v_msgData_6485_, lean_object* v_severity_6486_, lean_object* v_isSilent_6487_, lean_object* v___y_6488_, lean_object* v___y_6489_, lean_object* v___y_6490_){
_start:
{
uint8_t v_severity_boxed_6491_; uint8_t v_isSilent_boxed_6492_; lean_object* v_res_6493_; 
v_severity_boxed_6491_ = lean_unbox(v_severity_6486_);
v_isSilent_boxed_6492_ = lean_unbox(v_isSilent_6487_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2(v_msgData_6485_, v_severity_boxed_6491_, v_isSilent_boxed_6492_, v___y_6488_, v___y_6489_);
v_res_6493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6493_, 0, _res.v0);
}
lean_dec(v___y_6489_);
lean_dec_ref(v___y_6488_);
return v_res_6493_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0(lean_object* v_msgData_6494_, lean_object* v___y_6495_, lean_object* v___y_6496_){
_start:
{
uint8_t v___x_6498_; uint8_t v___x_6499_; 
v___x_6498_ = 2;
v___x_6499_ = 0;
return l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2(v_msgData_6494_, v___x_6498_, v___x_6499_, v___y_6495_, v___y_6496_);
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0___boxed(lean_object* v_msgData_6502_, lean_object* v___y_6503_, lean_object* v___y_6504_, lean_object* v___y_6505_){
_start:
{
lean_object* v_res_6506_; 
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0(v_msgData_6502_, v___y_6503_, v___y_6504_);
v_res_6506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6506_, 0, _res.v0);
}
lean_dec(v___y_6504_);
lean_dec_ref(v___y_6503_);
return v_res_6506_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0(lean_object* v_f_6507_, lean_object* v___y_6508_, lean_object* v___y_6509_){
_start:
{
lean_object* v_module_6511_; lean_object* v_const_6512_; lean_object* v_exception_6513_; lean_object* v___x_6514_; lean_object* v___x_6515_; lean_object* v___x_6516_; lean_object* v___x_6517_; lean_object* v___x_6518_; lean_object* v___x_6519_; lean_object* v___x_6520_; lean_object* v___x_6521_; lean_object* v___x_6522_; lean_object* v___x_6523_; lean_object* v___x_6524_; 
v_module_6511_ = lean_ctor_get(v_f_6507_, 0);
lean_inc(v_module_6511_);
v_const_6512_ = lean_ctor_get(v_f_6507_, 1);
lean_inc(v_const_6512_);
v_exception_6513_ = lean_ctor_get(v_f_6507_, 2);
lean_inc_ref(v_exception_6513_);
lean_dec_ref(v_f_6507_);
v___x_6514_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1);
v___x_6515_ = l_Lean_MessageData_ofName(v_const_6512_);
v___x_6516_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6516_, 0, v___x_6514_);
lean_ctor_set(v___x_6516_, 1, v___x_6515_);
v___x_6517_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3);
v___x_6518_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6518_, 0, v___x_6516_);
lean_ctor_set(v___x_6518_, 1, v___x_6517_);
v___x_6519_ = l_Lean_MessageData_ofName(v_module_6511_);
v___x_6520_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6520_, 0, v___x_6518_);
lean_ctor_set(v___x_6520_, 1, v___x_6519_);
v___x_6521_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5);
v___x_6522_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6522_, 0, v___x_6520_);
lean_ctor_set(v___x_6522_, 1, v___x_6521_);
v___x_6523_ = l_Lean_Exception_toMessageData(v_exception_6513_);
lean_dec_ref(v_exception_6513_);
v___x_6524_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_6524_, 0, v___x_6522_);
lean_ctor_set(v___x_6524_, 1, v___x_6523_);
return l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0(v___x_6524_, v___y_6508_, v___y_6509_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0___boxed(lean_object* v_f_6527_, lean_object* v___y_6528_, lean_object* v___y_6529_, lean_object* v___y_6530_){
_start:
{
lean_object* v_res_6531_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0(v_f_6527_, v___y_6528_, v___y_6529_);
v_res_6531_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6531_, 0, _res.v0);
}
lean_dec(v___y_6529_);
lean_dec_ref(v___y_6528_);
return v_res_6531_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__2(lean_object* v_as_6532_, size_t v_i_6533_, size_t v_stop_6534_, lean_object* v_b_6535_, lean_object* v___y_6536_, lean_object* v___y_6537_){
_start:
{
uint8_t v___x_6539_; 
v___x_6539_ = lean_usize_dec_eq(v_i_6533_, v_stop_6534_);
if (v___x_6539_ == 0)
{
lean_object* v___x_6540_; lean_object* v___y_6541_; uint8_t v___y_6542_; 
v___x_6540_ = lean_array_uget_borrowed(v_as_6532_, v_i_6533_);
lean_inc(v___x_6540_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0(v___x_6540_, v___y_6536_, v___y_6537_);
v___y_6541_ = _res.v0;
v___y_6542_ = _res.v1;
}
if (v___y_6542_ == 0)
{
size_t v___x_6543_; size_t v___x_6544_; 
v___x_6543_ = ((size_t)1ULL);
v___x_6544_ = lean_usize_add(v_i_6533_, v___x_6543_);
v_i_6533_ = v___x_6544_;
v_b_6535_ = v___y_6541_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_6541_, v___y_6542_};
return _res;
}
}
else
{
uint8_t v_tag_6547_; 
v_tag_6547_ = 0;
struct lean_results_1 _res = {v_b_6535_, v_tag_6547_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__2___boxed(lean_object* v_as_6548_, lean_object* v_i_6549_, lean_object* v_stop_6550_, lean_object* v_b_6551_, lean_object* v___y_6552_, lean_object* v___y_6553_, lean_object* v___y_6554_){
_start:
{
size_t v_i_boxed_6555_; size_t v_stop_boxed_6556_; lean_object* v_res_6557_; 
v_i_boxed_6555_ = lean_unbox_usize(v_i_6549_);
lean_dec(v_i_6549_);
v_stop_boxed_6556_ = lean_unbox_usize(v_stop_6550_);
lean_dec(v_stop_6550_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__2(v_as_6548_, v_i_boxed_6555_, v_stop_boxed_6556_, v_b_6551_, v___y_6552_, v___y_6553_);
v_res_6557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6557_, 0, _res.v0);
}
lean_dec(v___y_6553_);
lean_dec_ref(v___y_6552_);
lean_dec_ref(v_as_6548_);
return v_res_6557_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg(lean_object* v_entriesForConst_6558_, lean_object* v_a_6559_, lean_object* v_a_6560_){
_start:
{
lean_object* v___x_6562_; lean_object* v_env_6563_; lean_object* v___y_6564_; uint8_t v___y_6565_; lean_object* v___x_6566_; lean_object* v___x_6567_; lean_object* v___x_6571_; lean_object* v___x_6572_; lean_object* v___x_6573_; uint8_t v___x_6574_; 
v___x_6562_ = lean_st_ref_get(v_a_6560_);
v_env_6563_ = lean_ctor_get(v___x_6562_, 0);
lean_inc_ref(v_env_6563_);
lean_dec(v___x_6562_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg(v_a_6560_);
v___y_6564_ = _res.v0;
v___y_6565_ = _res.v1;
}
v___x_6566_ = l_Lean_Meta_LazyDiscrTree_ImportData_new();
lean_inc_ref(v_a_6559_);
v___x_6567_ = l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg(v_a_6559_, v___y_6564_, v_env_6563_, v___x_6566_, v_entriesForConst_6558_);
v___x_6571_ = lean_st_ref_get(v___x_6566_);
lean_dec(v___x_6566_);
v___x_6572_ = lean_unsigned_to_nat(0u);
v___x_6573_ = lean_array_get_size(v___x_6571_);
v___x_6574_ = lean_nat_dec_lt(v___x_6572_, v___x_6573_);
if (v___x_6574_ == 0)
{
lean_dec(v___x_6571_);
goto v___jp_6568_;
}
else
{
lean_object* v___x_6575_; size_t v___x_6576_; size_t v___x_6577_; lean_object* v___y_6578_; uint8_t v___y_6579_; 
v___x_6575_ = lean_box(0);
v___x_6576_ = ((size_t)0ULL);
v___x_6577_ = lean_usize_of_nat(v___x_6573_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__2(v___x_6571_, v___x_6576_, v___x_6577_, v___x_6575_, v_a_6559_, v_a_6560_);
v___y_6578_ = _res.v0;
v___y_6579_ = _res.v1;
}
lean_dec(v___x_6571_);
if (v___y_6579_ == 0)
{
lean_dec(v___y_6578_);
goto v___jp_6568_;
}
else
{
uint8_t v_tag_6580_; 
lean_dec_ref(v___x_6567_);
v_tag_6580_ = 1;
struct lean_results_1 _res = {v___y_6578_, v_tag_6580_};
return _res;
}
}
v___jp_6568_:
{
lean_object* v___x_6569_; uint8_t v_tag_6570_; 
v___x_6569_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(v___x_6567_);
v_tag_6570_ = 0;
struct lean_results_1 _res = {v___x_6569_, v_tag_6570_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg___boxed(lean_object* v_entriesForConst_6581_, lean_object* v_a_6582_, lean_object* v_a_6583_, lean_object* v_a_6584_){
_start:
{
lean_object* v_res_6585_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg(v_entriesForConst_6581_, v_a_6582_, v_a_6583_);
v_res_6585_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6585_, 0, _res.v0);
}
lean_dec(v_a_6583_);
lean_dec_ref(v_a_6582_);
return v_res_6585_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree(lean_object* v_00_u03b1_6586_, lean_object* v_entriesForConst_6587_, lean_object* v_a_6588_, lean_object* v_a_6589_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg(v_entriesForConst_6587_, v_a_6588_, v_a_6589_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___boxed(lean_object* v_00_u03b1_6593_, lean_object* v_entriesForConst_6594_, lean_object* v_a_6595_, lean_object* v_a_6596_, lean_object* v_a_6597_){
_start:
{
lean_object* v_res_6598_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree(v_00_u03b1_6593_, v_entriesForConst_6594_, v_a_6595_, v_a_6596_);
v_res_6598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6598_, 0, _res.v0);
}
lean_dec(v_a_6596_);
lean_dec_ref(v_a_6595_);
return v_res_6598_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___lam__0(lean_object* v_entriesForConst_6599_, lean_object* v_droppedEntriesRef_6600_, lean_object* v_droppedKeys_6601_, lean_object* v___y_6602_, lean_object* v___y_6603_, lean_object* v___y_6604_, lean_object* v___y_6605_){
_start:
{
lean_object* v_t_6608_; lean_object* v___y_6611_; uint8_t v___y_6612_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg(v_entriesForConst_6599_, v___y_6604_, v___y_6605_);
v___y_6611_ = _res.v0;
v___y_6612_ = _res.v1;
}
if (v___y_6612_ == 0)
{
if (lean_obj_tag(v_droppedEntriesRef_6600_) == 1)
{
lean_object* v_val_6613_; lean_object* v___x_6615_; uint8_t v_isShared_6616_; uint8_t v_isSharedCheck_6632_; 
v_val_6613_ = lean_ctor_get(v_droppedEntriesRef_6600_, 0);
v_isSharedCheck_6632_ = !lean_is_exclusive(v_droppedEntriesRef_6600_);
if (v_isSharedCheck_6632_ == 0)
{
v___x_6615_ = v_droppedEntriesRef_6600_;
v_isShared_6616_ = v_isSharedCheck_6632_;
goto v_resetjp_6614_;
}
else
{
lean_inc(v_val_6613_);
lean_dec(v_droppedEntriesRef_6600_);
v___x_6615_ = lean_box(0);
v_isShared_6616_ = v_isSharedCheck_6632_;
goto v_resetjp_6614_;
}
v_resetjp_6614_:
{
lean_object* v___y_6617_; uint8_t v___y_6618_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(v___y_6611_, v_droppedKeys_6601_, v___y_6602_, v___y_6603_, v___y_6604_, v___y_6605_);
v___y_6617_ = _res.v0;
v___y_6618_ = _res.v1;
}
lean_dec(v_droppedKeys_6601_);
if (v___y_6618_ == 0)
{
lean_object* v_fst_6619_; lean_object* v_snd_6620_; lean_object* v___x_6621_; lean_object* v___y_6623_; 
v_fst_6619_ = lean_ctor_get(v___y_6617_, 0);
lean_inc(v_fst_6619_);
v_snd_6620_ = lean_ctor_get(v___y_6617_, 1);
lean_inc(v_snd_6620_);
lean_dec(v___y_6617_);
v___x_6621_ = lean_st_ref_get(v_val_6613_);
if (!lean_is_scalar(v___x_6621_))
{
lean_object* v_val_6630_; 
v_val_6630_ = lean_ctor_get(v___x_6621_, 0);
lean_inc(v_val_6630_);
lean_dec_ref_known(v___x_6621_, 1);
v___y_6623_ = v_val_6630_;
goto v___jp_6622_;
}
else
{
lean_object* v___x_6629_; 
v___x_6629_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___y_6623_ = v___x_6629_;
goto v___jp_6622_;
}
v___jp_6622_:
{
lean_object* v___x_6624_; lean_object* v___x_6626_; 
v___x_6624_ = l_Array_append___redArg(v___y_6623_, v_fst_6619_);
lean_dec(v_fst_6619_);
if (v_isShared_6616_ == 0)
{
lean_ctor_set(v___x_6615_, 0, v___x_6624_);
v___x_6626_ = v___x_6615_;
goto v_reusejp_6625_;
}
else
{
lean_object* v_reuseFailAlloc_6628_; 
v_reuseFailAlloc_6628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6628_, 0, v___x_6624_);
v___x_6626_ = v_reuseFailAlloc_6628_;
goto v_reusejp_6625_;
}
v_reusejp_6625_:
{
lean_object* v___x_6627_; 
v___x_6627_ = lean_st_ref_swap(v_val_6613_, v___x_6626_);
lean_dec(v_val_6613_);
lean_dec(v___x_6627_);
v_t_6608_ = v_snd_6620_;
goto v___jp_6607_;
}
}
}
else
{
uint8_t v_tag_6631_; 
lean_del_object(v___x_6615_);
lean_dec(v_val_6613_);
v_tag_6631_ = 1;
struct lean_results_1 _res = {v___y_6617_, v_tag_6631_};
return _res;
}
}
}
else
{
lean_object* v___y_6633_; uint8_t v___y_6634_; 
lean_dec(v_droppedEntriesRef_6600_);
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v___y_6611_, v_droppedKeys_6601_, v___y_6602_, v___y_6603_, v___y_6604_, v___y_6605_);
v___y_6633_ = _res.v0;
v___y_6634_ = _res.v1;
}
if (v___y_6634_ == 0)
{
v_t_6608_ = v___y_6633_;
goto v___jp_6607_;
}
else
{
uint8_t v_tag_6635_; 
v_tag_6635_ = 1;
struct lean_results_1 _res = {v___y_6633_, v_tag_6635_};
return _res;
}
}
}
else
{
uint8_t v_tag_6636_; 
lean_dec(v_droppedKeys_6601_);
lean_dec(v_droppedEntriesRef_6600_);
v_tag_6636_ = 1;
struct lean_results_1 _res = {v___y_6611_, v_tag_6636_};
return _res;
}
v___jp_6607_:
{
lean_object* v___x_6609_; uint8_t v_tag_6610_; 
v___x_6609_ = lean_st_mk_ref(v_t_6608_);
v_tag_6610_ = 0;
struct lean_results_1 _res = {v___x_6609_, v_tag_6610_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___lam__0___boxed(lean_object* v_entriesForConst_6637_, lean_object* v_droppedEntriesRef_6638_, lean_object* v_droppedKeys_6639_, lean_object* v___y_6640_, lean_object* v___y_6641_, lean_object* v___y_6642_, lean_object* v___y_6643_, lean_object* v___y_6644_){
_start:
{
lean_object* v_res_6645_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___lam__0(v_entriesForConst_6637_, v_droppedEntriesRef_6638_, v_droppedKeys_6639_, v___y_6640_, v___y_6641_, v___y_6642_, v___y_6643_);
v_res_6645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6645_, 0, _res.v0);
}
lean_dec(v___y_6643_);
lean_dec_ref(v___y_6642_);
lean_dec(v___y_6641_);
lean_dec_ref(v___y_6640_);
return v_res_6645_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg(lean_object* v_entriesForConst_6647_, lean_object* v_droppedKeys_6648_, lean_object* v_droppedEntriesRef_6649_, lean_object* v_a_6650_, lean_object* v_a_6651_, lean_object* v_a_6652_, lean_object* v_a_6653_){
_start:
{
lean_object* v___f_6655_; lean_object* v___x_6656_; lean_object* v___x_6657_; lean_object* v___x_6658_; lean_object* v___y_6659_; uint8_t v___y_6660_; 
v___f_6655_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_6655_, 0, v_entriesForConst_6647_);
lean_closure_set(v___f_6655_, 1, v_droppedEntriesRef_6649_);
lean_closure_set(v___f_6655_, 2, v_droppedKeys_6648_);
v___x_6656_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_6652_);
v___x_6657_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___closed__0));
v___x_6658_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(v___x_6657_, v___x_6656_, v___f_6655_, v___x_6658_, v_a_6650_, v_a_6651_, v_a_6652_, v_a_6653_);
v___y_6659_ = _res.v0;
v___y_6660_ = _res.v1;
}
lean_dec_ref(v___x_6656_);
struct lean_results_1 _res = {v___y_6659_, v___y_6660_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___boxed(lean_object* v_entriesForConst_6661_, lean_object* v_droppedKeys_6662_, lean_object* v_droppedEntriesRef_6663_, lean_object* v_a_6664_, lean_object* v_a_6665_, lean_object* v_a_6666_, lean_object* v_a_6667_, lean_object* v_a_6668_){
_start:
{
lean_object* v_res_6669_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg(v_entriesForConst_6661_, v_droppedKeys_6662_, v_droppedEntriesRef_6663_, v_a_6664_, v_a_6665_, v_a_6666_, v_a_6667_);
v_res_6669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6669_, 0, _res.v0);
}
lean_dec(v_a_6667_);
lean_dec_ref(v_a_6666_);
lean_dec(v_a_6665_);
lean_dec_ref(v_a_6664_);
return v_res_6669_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_createModuleTreeRef(lean_object* v_00_u03b1_6670_, lean_object* v_entriesForConst_6671_, lean_object* v_droppedKeys_6672_, lean_object* v_droppedEntriesRef_6673_, lean_object* v_a_6674_, lean_object* v_a_6675_, lean_object* v_a_6676_, lean_object* v_a_6677_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg(v_entriesForConst_6671_, v_droppedKeys_6672_, v_droppedEntriesRef_6673_, v_a_6674_, v_a_6675_, v_a_6676_, v_a_6677_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___boxed(lean_object* v_00_u03b1_6681_, lean_object* v_entriesForConst_6682_, lean_object* v_droppedKeys_6683_, lean_object* v_droppedEntriesRef_6684_, lean_object* v_a_6685_, lean_object* v_a_6686_, lean_object* v_a_6687_, lean_object* v_a_6688_, lean_object* v_a_6689_){
_start:
{
lean_object* v_res_6690_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_createModuleTreeRef(v_00_u03b1_6681_, v_entriesForConst_6682_, v_droppedKeys_6683_, v_droppedEntriesRef_6684_, v_a_6685_, v_a_6686_, v_a_6687_, v_a_6688_);
v_res_6690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6690_, 0, _res.v0);
}
lean_dec(v_a_6688_);
lean_dec_ref(v_a_6687_);
lean_dec(v_a_6686_);
lean_dec_ref(v_a_6685_);
return v_res_6690_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___lam__0(lean_object* v_moduleRef_6691_, lean_object* v_ty_6692_, lean_object* v___y_6693_, lean_object* v___y_6694_, lean_object* v___y_6695_, lean_object* v___y_6696_){
_start:
{
lean_object* v___x_6698_; lean_object* v___y_6699_; uint8_t v___y_6700_; 
v___x_6698_ = lean_st_ref_get(v_moduleRef_6691_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_getMatch___redArg(v___x_6698_, v_ty_6692_, v___y_6693_, v___y_6694_, v___y_6695_, v___y_6696_);
v___y_6699_ = _res.v0;
v___y_6700_ = _res.v1;
}
if (v___y_6700_ == 0)
{
lean_object* v_fst_6701_; lean_object* v_snd_6702_; lean_object* v___x_6703_; uint8_t v_tag_6704_; 
v_fst_6701_ = lean_ctor_get(v___y_6699_, 0);
lean_inc(v_fst_6701_);
v_snd_6702_ = lean_ctor_get(v___y_6699_, 1);
lean_inc(v_snd_6702_);
lean_dec(v___y_6699_);
v___x_6703_ = lean_st_ref_swap(v_moduleRef_6691_, v_snd_6702_);
lean_dec(v___x_6703_);
v_tag_6704_ = 0;
struct lean_results_1 _res = {v_fst_6701_, v_tag_6704_};
return _res;
}
else
{
uint8_t v_tag_6705_; 
v_tag_6705_ = 1;
struct lean_results_1 _res = {v___y_6699_, v_tag_6705_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___lam__0___boxed(lean_object* v_moduleRef_6706_, lean_object* v_ty_6707_, lean_object* v___y_6708_, lean_object* v___y_6709_, lean_object* v___y_6710_, lean_object* v___y_6711_, lean_object* v___y_6712_){
_start:
{
lean_object* v_res_6713_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___lam__0(v_moduleRef_6706_, v_ty_6707_, v___y_6708_, v___y_6709_, v___y_6710_, v___y_6711_);
v_res_6713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6713_, 0, _res.v0);
}
lean_dec(v___y_6711_);
lean_dec_ref(v___y_6710_);
lean_dec(v___y_6709_);
lean_dec_ref(v___y_6708_);
lean_dec(v_moduleRef_6706_);
return v_res_6713_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg(lean_object* v_moduleRef_6715_, lean_object* v_ty_6716_, lean_object* v_a_6717_, lean_object* v_a_6718_, lean_object* v_a_6719_, lean_object* v_a_6720_){
_start:
{
lean_object* v___f_6722_; lean_object* v___x_6723_; lean_object* v___x_6724_; lean_object* v___x_6725_; lean_object* v___y_6726_; uint8_t v___y_6727_; 
v___f_6722_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_6722_, 0, v_moduleRef_6715_);
lean_closure_set(v___f_6722_, 1, v_ty_6716_);
v___x_6723_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_6719_);
v___x_6724_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___closed__0));
v___x_6725_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(v___x_6724_, v___x_6723_, v___f_6722_, v___x_6725_, v_a_6717_, v_a_6718_, v_a_6719_, v_a_6720_);
v___y_6726_ = _res.v0;
v___y_6727_ = _res.v1;
}
lean_dec_ref(v___x_6723_);
struct lean_results_1 _res = {v___y_6726_, v___y_6727_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___boxed(lean_object* v_moduleRef_6728_, lean_object* v_ty_6729_, lean_object* v_a_6730_, lean_object* v_a_6731_, lean_object* v_a_6732_, lean_object* v_a_6733_, lean_object* v_a_6734_){
_start:
{
lean_object* v_res_6735_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg(v_moduleRef_6728_, v_ty_6729_, v_a_6730_, v_a_6731_, v_a_6732_, v_a_6733_);
v_res_6735_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6735_, 0, _res.v0);
}
lean_dec(v_a_6733_);
lean_dec_ref(v_a_6732_);
lean_dec(v_a_6731_);
lean_dec_ref(v_a_6730_);
return v_res_6735_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findModuleMatches(lean_object* v_00_u03b1_6736_, lean_object* v_moduleRef_6737_, lean_object* v_ty_6738_, lean_object* v_a_6739_, lean_object* v_a_6740_, lean_object* v_a_6741_, lean_object* v_a_6742_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg(v_moduleRef_6737_, v_ty_6738_, v_a_6739_, v_a_6740_, v_a_6741_, v_a_6742_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___boxed(lean_object* v_00_u03b1_6746_, lean_object* v_moduleRef_6747_, lean_object* v_ty_6748_, lean_object* v_a_6749_, lean_object* v_a_6750_, lean_object* v_a_6751_, lean_object* v_a_6752_, lean_object* v_a_6753_){
_start:
{
lean_object* v_res_6754_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_findModuleMatches(v_00_u03b1_6746_, v_moduleRef_6747_, v_ty_6748_, v_a_6749_, v_a_6750_, v_a_6751_, v_a_6752_);
v_res_6754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6754_, 0, _res.v0);
}
lean_dec(v_a_6752_);
lean_dec_ref(v_a_6751_);
lean_dec(v_a_6750_);
lean_dec_ref(v_a_6749_);
return v_res_6754_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg(lean_object* v_adjustResult_6755_, lean_object* v_j_6756_, size_t v_sz_6757_, size_t v_i_6758_, lean_object* v_bs_6759_){
_start:
{
uint8_t v___x_6760_; 
v___x_6760_ = lean_usize_dec_lt(v_i_6758_, v_sz_6757_);
if (v___x_6760_ == 0)
{
lean_dec(v_j_6756_);
lean_dec(v_adjustResult_6755_);
return v_bs_6759_;
}
else
{
lean_object* v_v_6761_; lean_object* v___x_6762_; lean_object* v_bs_x27_6763_; lean_object* v___x_6764_; size_t v___x_6765_; size_t v___x_6766_; lean_object* v___x_6767_; 
v_v_6761_ = lean_array_uget(v_bs_6759_, v_i_6758_);
v___x_6762_ = lean_unsigned_to_nat(0u);
v_bs_x27_6763_ = lean_array_uset(v_bs_6759_, v_i_6758_, v___x_6762_);
lean_inc(v_adjustResult_6755_);
lean_inc(v_j_6756_);
v___x_6764_ = lean_apply_2(v_adjustResult_6755_, v_j_6756_, v_v_6761_);
v___x_6765_ = ((size_t)1ULL);
v___x_6766_ = lean_usize_add(v_i_6758_, v___x_6765_);
v___x_6767_ = lean_array_uset(v_bs_x27_6763_, v_i_6758_, v___x_6764_);
v_i_6758_ = v___x_6766_;
v_bs_6759_ = v___x_6767_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg___boxed(lean_object* v_adjustResult_6769_, lean_object* v_j_6770_, lean_object* v_sz_6771_, lean_object* v_i_6772_, lean_object* v_bs_6773_){
_start:
{
size_t v_sz_boxed_6774_; size_t v_i_boxed_6775_; lean_object* v_res_6776_; 
v_sz_boxed_6774_ = lean_unbox_usize(v_sz_6771_);
lean_dec(v_sz_6771_);
v_i_boxed_6775_ = lean_unbox_usize(v_i_6772_);
lean_dec(v_i_6772_);
v_res_6776_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg(v_adjustResult_6769_, v_j_6770_, v_sz_boxed_6774_, v_i_boxed_6775_, v_bs_6773_);
return v_res_6776_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg(lean_object* v_adjustResult_6777_, lean_object* v_j_6778_, lean_object* v_as_6779_, size_t v_i_6780_, size_t v_stop_6781_, lean_object* v_b_6782_){
_start:
{
uint8_t v___x_6783_; 
v___x_6783_ = lean_usize_dec_eq(v_i_6780_, v_stop_6781_);
if (v___x_6783_ == 0)
{
lean_object* v___x_6784_; size_t v_sz_6785_; size_t v___x_6786_; lean_object* v___x_6787_; lean_object* v___x_6788_; size_t v___x_6789_; size_t v___x_6790_; 
v___x_6784_ = lean_array_uget_borrowed(v_as_6779_, v_i_6780_);
v_sz_6785_ = lean_array_size(v___x_6784_);
v___x_6786_ = ((size_t)0ULL);
lean_inc(v___x_6784_);
lean_inc(v_j_6778_);
lean_inc(v_adjustResult_6777_);
v___x_6787_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg(v_adjustResult_6777_, v_j_6778_, v_sz_6785_, v___x_6786_, v___x_6784_);
v___x_6788_ = l_Array_append___redArg(v_b_6782_, v___x_6787_);
lean_dec_ref(v___x_6787_);
v___x_6789_ = ((size_t)1ULL);
v___x_6790_ = lean_usize_add(v_i_6780_, v___x_6789_);
v_i_6780_ = v___x_6790_;
v_b_6782_ = v___x_6788_;
goto _start;
}
else
{
lean_dec(v_j_6778_);
lean_dec(v_adjustResult_6777_);
return v_b_6782_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg___boxed(lean_object* v_adjustResult_6792_, lean_object* v_j_6793_, lean_object* v_as_6794_, lean_object* v_i_6795_, lean_object* v_stop_6796_, lean_object* v_b_6797_){
_start:
{
size_t v_i_boxed_6798_; size_t v_stop_boxed_6799_; lean_object* v_res_6800_; 
v_i_boxed_6798_ = lean_unbox_usize(v_i_6795_);
lean_dec(v_i_6795_);
v_stop_boxed_6799_ = lean_unbox_usize(v_stop_6796_);
lean_dec(v_stop_6796_);
v_res_6800_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg(v_adjustResult_6792_, v_j_6793_, v_as_6794_, v_i_boxed_6798_, v_stop_boxed_6799_, v_b_6797_);
lean_dec_ref(v_as_6794_);
return v_res_6800_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg(lean_object* v_n_6801_, lean_object* v_aa_6802_, lean_object* v_adjustResult_6803_, lean_object* v_n_6804_, lean_object* v_j_6805_, lean_object* v_a_6806_){
_start:
{
lean_object* v_zero_6807_; uint8_t v_isZero_6808_; 
v_zero_6807_ = lean_unsigned_to_nat(0u);
v_isZero_6808_ = lean_nat_dec_eq(v_j_6805_, v_zero_6807_);
if (v_isZero_6808_ == 1)
{
lean_dec(v_j_6805_);
lean_dec(v_adjustResult_6803_);
return v_a_6806_;
}
else
{
lean_object* v_one_6809_; lean_object* v_n_6810_; lean_object* v___x_6811_; lean_object* v___x_6812_; lean_object* v_j_6813_; lean_object* v_b_6814_; lean_object* v___x_6815_; uint8_t v___x_6816_; 
v_one_6809_ = lean_unsigned_to_nat(1u);
v_n_6810_ = lean_nat_sub(v_j_6805_, v_one_6809_);
v___x_6811_ = lean_nat_sub(v_n_6804_, v_j_6805_);
lean_dec(v_j_6805_);
v___x_6812_ = lean_nat_sub(v_n_6801_, v_one_6809_);
v_j_6813_ = lean_nat_sub(v___x_6812_, v___x_6811_);
lean_dec(v___x_6811_);
lean_dec(v___x_6812_);
v_b_6814_ = lean_array_fget_borrowed(v_aa_6802_, v_j_6813_);
v___x_6815_ = lean_array_get_size(v_b_6814_);
v___x_6816_ = lean_nat_dec_lt(v_zero_6807_, v___x_6815_);
if (v___x_6816_ == 0)
{
lean_dec(v_j_6813_);
v_j_6805_ = v_n_6810_;
goto _start;
}
else
{
size_t v___x_6818_; size_t v___x_6819_; lean_object* v___x_6820_; 
v___x_6818_ = ((size_t)0ULL);
v___x_6819_ = lean_usize_of_nat(v___x_6815_);
lean_inc(v_adjustResult_6803_);
v___x_6820_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg(v_adjustResult_6803_, v_j_6813_, v_b_6814_, v___x_6818_, v___x_6819_, v_a_6806_);
v_j_6805_ = v_n_6810_;
v_a_6806_ = v___x_6820_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg___boxed(lean_object* v_n_6822_, lean_object* v_aa_6823_, lean_object* v_adjustResult_6824_, lean_object* v_n_6825_, lean_object* v_j_6826_, lean_object* v_a_6827_){
_start:
{
lean_object* v_res_6828_; 
v_res_6828_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg(v_n_6822_, v_aa_6823_, v_adjustResult_6824_, v_n_6825_, v_j_6826_, v_a_6827_);
lean_dec(v_n_6825_);
lean_dec_ref(v_aa_6823_);
lean_dec(v_n_6822_);
return v_res_6828_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg(lean_object* v_n_6829_, lean_object* v_adjustResult_6830_, lean_object* v_aa_6831_, lean_object* v_n_6832_, lean_object* v_j_6833_, lean_object* v_a_6834_){
_start:
{
lean_object* v_zero_6835_; uint8_t v_isZero_6836_; 
v_zero_6835_ = lean_unsigned_to_nat(0u);
v_isZero_6836_ = lean_nat_dec_eq(v_j_6833_, v_zero_6835_);
if (v_isZero_6836_ == 1)
{
lean_dec(v_adjustResult_6830_);
return v_a_6834_;
}
else
{
lean_object* v_one_6837_; lean_object* v_n_6838_; lean_object* v___x_6839_; lean_object* v___x_6840_; lean_object* v_j_6841_; lean_object* v_b_6842_; lean_object* v___x_6843_; uint8_t v___x_6844_; 
v_one_6837_ = lean_unsigned_to_nat(1u);
v_n_6838_ = lean_nat_sub(v_j_6833_, v_one_6837_);
v___x_6839_ = lean_nat_sub(v_n_6832_, v_j_6833_);
v___x_6840_ = lean_nat_sub(v_n_6829_, v_one_6837_);
v_j_6841_ = lean_nat_sub(v___x_6840_, v___x_6839_);
lean_dec(v___x_6839_);
lean_dec(v___x_6840_);
v_b_6842_ = lean_array_fget_borrowed(v_aa_6831_, v_j_6841_);
v___x_6843_ = lean_array_get_size(v_b_6842_);
v___x_6844_ = lean_nat_dec_lt(v_zero_6835_, v___x_6843_);
if (v___x_6844_ == 0)
{
lean_object* v___x_6845_; 
lean_dec(v_j_6841_);
v___x_6845_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg(v_n_6829_, v_aa_6831_, v_adjustResult_6830_, v_n_6832_, v_n_6838_, v_a_6834_);
return v___x_6845_;
}
else
{
size_t v___x_6846_; size_t v___x_6847_; lean_object* v___x_6848_; lean_object* v___x_6849_; 
v___x_6846_ = ((size_t)0ULL);
v___x_6847_ = lean_usize_of_nat(v___x_6843_);
lean_inc(v_adjustResult_6830_);
v___x_6848_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg(v_adjustResult_6830_, v_j_6841_, v_b_6842_, v___x_6846_, v___x_6847_, v_a_6834_);
v___x_6849_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg(v_n_6829_, v_aa_6831_, v_adjustResult_6830_, v_n_6832_, v_n_6838_, v___x_6848_);
return v___x_6849_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg___boxed(lean_object* v_n_6850_, lean_object* v_adjustResult_6851_, lean_object* v_aa_6852_, lean_object* v_n_6853_, lean_object* v_j_6854_, lean_object* v_a_6855_){
_start:
{
lean_object* v_res_6856_; 
v_res_6856_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg(v_n_6850_, v_adjustResult_6851_, v_aa_6852_, v_n_6853_, v_j_6854_, v_a_6855_);
lean_dec(v_j_6854_);
lean_dec(v_n_6853_);
lean_dec_ref(v_aa_6852_);
lean_dec(v_n_6850_);
return v_res_6856_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg(lean_object* v_adjustResult_6857_, lean_object* v_mr_6858_, lean_object* v_a_6859_){
_start:
{
lean_object* v_n_6860_; lean_object* v___x_6861_; 
v_n_6860_ = lean_array_get_size(v_mr_6858_);
v___x_6861_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg(v_n_6860_, v_adjustResult_6857_, v_mr_6858_, v_n_6860_, v_n_6860_, v_a_6859_);
return v___x_6861_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg___boxed(lean_object* v_adjustResult_6862_, lean_object* v_mr_6863_, lean_object* v_a_6864_){
_start:
{
lean_object* v_res_6865_; 
v_res_6865_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg(v_adjustResult_6862_, v_mr_6863_, v_a_6864_);
lean_dec_ref(v_mr_6863_);
return v_res_6865_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg(lean_object* v_moduleTreeRef_6866_, lean_object* v_ref_6867_, lean_object* v_addEntry_6868_, lean_object* v_droppedKeys_6869_, lean_object* v_constantsPerTask_6870_, lean_object* v_droppedEntriesRef_6871_, lean_object* v_adjustResult_6872_, lean_object* v_ty_6873_, lean_object* v_a_6874_, lean_object* v_a_6875_, lean_object* v_a_6876_, lean_object* v_a_6877_){
_start:
{
lean_object* v___y_6879_; uint8_t v___y_6880_; 
lean_inc_ref(v_ty_6873_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg(v_moduleTreeRef_6866_, v_ty_6873_, v_a_6874_, v_a_6875_, v_a_6876_, v_a_6877_);
v___y_6879_ = _res.v0;
v___y_6880_ = _res.v1;
}
if (v___y_6880_ == 0)
{
lean_object* v___y_6881_; uint8_t v___y_6882_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg(v_ref_6867_, v_addEntry_6868_, v_droppedKeys_6869_, v_constantsPerTask_6870_, v_droppedEntriesRef_6871_, v_ty_6873_, v_a_6874_, v_a_6875_, v_a_6876_, v_a_6877_);
v___y_6881_ = _res.v0;
v___y_6882_ = _res.v1;
}
if (v___y_6882_ == 0)
{
lean_object* v___x_6883_; lean_object* v___x_6884_; lean_object* v___x_6885_; lean_object* v___x_6886_; lean_object* v___x_6887_; lean_object* v___x_6888_; uint8_t v_tag_6889_; 
v___x_6883_ = l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg(v___y_6879_);
v___x_6884_ = l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg(v___y_6881_);
v___x_6885_ = lean_nat_add(v___x_6883_, v___x_6884_);
lean_dec(v___x_6884_);
lean_dec(v___x_6883_);
v___x_6886_ = lean_mk_empty_array_with_capacity(v___x_6885_);
lean_dec(v___x_6885_);
lean_inc(v_adjustResult_6872_);
v___x_6887_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg(v_adjustResult_6872_, v___y_6879_, v___x_6886_);
lean_dec(v___y_6879_);
v___x_6888_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg(v_adjustResult_6872_, v___y_6881_, v___x_6887_);
lean_dec(v___y_6881_);
v_tag_6889_ = 0;
struct lean_results_1 _res = {v___x_6888_, v_tag_6889_};
return _res;
}
else
{
uint8_t v_tag_6890_; 
lean_dec(v___y_6879_);
lean_dec(v_adjustResult_6872_);
v_tag_6890_ = 1;
struct lean_results_1 _res = {v___y_6881_, v_tag_6890_};
return _res;
}
}
else
{
uint8_t v_tag_6891_; 
lean_dec_ref(v_ty_6873_);
lean_dec(v_adjustResult_6872_);
lean_dec(v_droppedEntriesRef_6871_);
lean_dec(v_constantsPerTask_6870_);
lean_dec(v_droppedKeys_6869_);
lean_dec_ref(v_addEntry_6868_);
v_tag_6891_ = 1;
struct lean_results_1 _res = {v___y_6879_, v_tag_6891_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg___boxed(lean_object* v_moduleTreeRef_6892_, lean_object* v_ref_6893_, lean_object* v_addEntry_6894_, lean_object* v_droppedKeys_6895_, lean_object* v_constantsPerTask_6896_, lean_object* v_droppedEntriesRef_6897_, lean_object* v_adjustResult_6898_, lean_object* v_ty_6899_, lean_object* v_a_6900_, lean_object* v_a_6901_, lean_object* v_a_6902_, lean_object* v_a_6903_, lean_object* v_a_6904_){
_start:
{
lean_object* v_res_6905_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg(v_moduleTreeRef_6892_, v_ref_6893_, v_addEntry_6894_, v_droppedKeys_6895_, v_constantsPerTask_6896_, v_droppedEntriesRef_6897_, v_adjustResult_6898_, v_ty_6899_, v_a_6900_, v_a_6901_, v_a_6902_, v_a_6903_);
v_res_6905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6905_, 0, _res.v0);
}
lean_dec(v_a_6903_);
lean_dec_ref(v_a_6902_);
lean_dec(v_a_6901_);
lean_dec_ref(v_a_6900_);
lean_dec(v_ref_6893_);
return v_res_6905_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findMatchesExt(lean_object* v_00_u03b1_6906_, lean_object* v_00_u03b2_6907_, lean_object* v_moduleTreeRef_6908_, lean_object* v_ref_6909_, lean_object* v_addEntry_6910_, lean_object* v_droppedKeys_6911_, lean_object* v_constantsPerTask_6912_, lean_object* v_droppedEntriesRef_6913_, lean_object* v_adjustResult_6914_, lean_object* v_ty_6915_, lean_object* v_a_6916_, lean_object* v_a_6917_, lean_object* v_a_6918_, lean_object* v_a_6919_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg(v_moduleTreeRef_6908_, v_ref_6909_, v_addEntry_6910_, v_droppedKeys_6911_, v_constantsPerTask_6912_, v_droppedEntriesRef_6913_, v_adjustResult_6914_, v_ty_6915_, v_a_6916_, v_a_6917_, v_a_6918_, v_a_6919_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatchesExt___boxed(lean_object* v_00_u03b1_6923_, lean_object* v_00_u03b2_6924_, lean_object* v_moduleTreeRef_6925_, lean_object* v_ref_6926_, lean_object* v_addEntry_6927_, lean_object* v_droppedKeys_6928_, lean_object* v_constantsPerTask_6929_, lean_object* v_droppedEntriesRef_6930_, lean_object* v_adjustResult_6931_, lean_object* v_ty_6932_, lean_object* v_a_6933_, lean_object* v_a_6934_, lean_object* v_a_6935_, lean_object* v_a_6936_, lean_object* v_a_6937_){
_start:
{
lean_object* v_res_6938_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_findMatchesExt(v_00_u03b1_6923_, v_00_u03b2_6924_, v_moduleTreeRef_6925_, v_ref_6926_, v_addEntry_6927_, v_droppedKeys_6928_, v_constantsPerTask_6929_, v_droppedEntriesRef_6930_, v_adjustResult_6931_, v_ty_6932_, v_a_6933_, v_a_6934_, v_a_6935_, v_a_6936_);
v_res_6938_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6938_, 0, _res.v0);
}
lean_dec(v_a_6936_);
lean_dec_ref(v_a_6935_);
lean_dec(v_a_6934_);
lean_dec_ref(v_a_6933_);
lean_dec(v_ref_6926_);
return v_res_6938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0(lean_object* v_00_u03b1_6939_, lean_object* v_00_u03b2_6940_, lean_object* v_adjustResult_6941_, lean_object* v_mr_6942_, lean_object* v_a_6943_){
_start:
{
lean_object* v___x_6944_; 
v___x_6944_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg(v_adjustResult_6941_, v_mr_6942_, v_a_6943_);
return v___x_6944_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___boxed(lean_object* v_00_u03b1_6945_, lean_object* v_00_u03b2_6946_, lean_object* v_adjustResult_6947_, lean_object* v_mr_6948_, lean_object* v_a_6949_){
_start:
{
lean_object* v_res_6950_; 
v_res_6950_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0(v_00_u03b1_6945_, v_00_u03b2_6946_, v_adjustResult_6947_, v_mr_6948_, v_a_6949_);
lean_dec_ref(v_mr_6948_);
return v_res_6950_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0(lean_object* v_00_u03b1_6951_, lean_object* v_00_u03b2_6952_, lean_object* v_adjustResult_6953_, lean_object* v_j_6954_, size_t v_sz_6955_, size_t v_i_6956_, lean_object* v_bs_6957_){
_start:
{
lean_object* v___x_6958_; 
v___x_6958_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg(v_adjustResult_6953_, v_j_6954_, v_sz_6955_, v_i_6956_, v_bs_6957_);
return v___x_6958_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___boxed(lean_object* v_00_u03b1_6959_, lean_object* v_00_u03b2_6960_, lean_object* v_adjustResult_6961_, lean_object* v_j_6962_, lean_object* v_sz_6963_, lean_object* v_i_6964_, lean_object* v_bs_6965_){
_start:
{
size_t v_sz_boxed_6966_; size_t v_i_boxed_6967_; lean_object* v_res_6968_; 
v_sz_boxed_6966_ = lean_unbox_usize(v_sz_6963_);
lean_dec(v_sz_6963_);
v_i_boxed_6967_ = lean_unbox_usize(v_i_6964_);
lean_dec(v_i_6964_);
v_res_6968_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0(v_00_u03b1_6959_, v_00_u03b2_6960_, v_adjustResult_6961_, v_j_6962_, v_sz_boxed_6966_, v_i_boxed_6967_, v_bs_6965_);
return v_res_6968_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1(lean_object* v_00_u03b1_6969_, lean_object* v_00_u03b2_6970_, lean_object* v_adjustResult_6971_, lean_object* v_j_6972_, lean_object* v_as_6973_, size_t v_i_6974_, size_t v_stop_6975_, lean_object* v_b_6976_){
_start:
{
lean_object* v___x_6977_; 
v___x_6977_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg(v_adjustResult_6971_, v_j_6972_, v_as_6973_, v_i_6974_, v_stop_6975_, v_b_6976_);
return v___x_6977_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___boxed(lean_object* v_00_u03b1_6978_, lean_object* v_00_u03b2_6979_, lean_object* v_adjustResult_6980_, lean_object* v_j_6981_, lean_object* v_as_6982_, lean_object* v_i_6983_, lean_object* v_stop_6984_, lean_object* v_b_6985_){
_start:
{
size_t v_i_boxed_6986_; size_t v_stop_boxed_6987_; lean_object* v_res_6988_; 
v_i_boxed_6986_ = lean_unbox_usize(v_i_6983_);
lean_dec(v_i_6983_);
v_stop_boxed_6987_ = lean_unbox_usize(v_stop_6984_);
lean_dec(v_stop_6984_);
v_res_6988_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1(v_00_u03b1_6978_, v_00_u03b2_6979_, v_adjustResult_6980_, v_j_6981_, v_as_6982_, v_i_boxed_6986_, v_stop_boxed_6987_, v_b_6985_);
lean_dec_ref(v_as_6982_);
return v_res_6988_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2(lean_object* v_00_u03b2_6989_, lean_object* v_n_6990_, lean_object* v_00_u03b1_6991_, lean_object* v_adjustResult_6992_, lean_object* v_aa_6993_, lean_object* v_n_6994_, lean_object* v_j_6995_, lean_object* v_a_6996_, lean_object* v_a_6997_){
_start:
{
lean_object* v___x_6998_; 
v___x_6998_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg(v_n_6990_, v_adjustResult_6992_, v_aa_6993_, v_n_6994_, v_j_6995_, v_a_6997_);
return v___x_6998_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___boxed(lean_object* v_00_u03b2_6999_, lean_object* v_n_7000_, lean_object* v_00_u03b1_7001_, lean_object* v_adjustResult_7002_, lean_object* v_aa_7003_, lean_object* v_n_7004_, lean_object* v_j_7005_, lean_object* v_a_7006_, lean_object* v_a_7007_){
_start:
{
lean_object* v_res_7008_; 
v_res_7008_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2(v_00_u03b2_6999_, v_n_7000_, v_00_u03b1_7001_, v_adjustResult_7002_, v_aa_7003_, v_n_7004_, v_j_7005_, v_a_7006_, v_a_7007_);
lean_dec(v_j_7005_);
lean_dec(v_n_7004_);
lean_dec_ref(v_aa_7003_);
lean_dec(v_n_7000_);
return v_res_7008_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3(lean_object* v_00_u03b2_7009_, lean_object* v_n_7010_, lean_object* v_00_u03b1_7011_, lean_object* v_aa_7012_, lean_object* v_adjustResult_7013_, lean_object* v_n_7014_, lean_object* v_j_7015_, lean_object* v_a_7016_, lean_object* v_a_7017_){
_start:
{
lean_object* v___x_7018_; 
v___x_7018_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg(v_n_7010_, v_aa_7012_, v_adjustResult_7013_, v_n_7014_, v_j_7015_, v_a_7017_);
return v___x_7018_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___boxed(lean_object* v_00_u03b2_7019_, lean_object* v_n_7020_, lean_object* v_00_u03b1_7021_, lean_object* v_aa_7022_, lean_object* v_adjustResult_7023_, lean_object* v_n_7024_, lean_object* v_j_7025_, lean_object* v_a_7026_, lean_object* v_a_7027_){
_start:
{
lean_object* v_res_7028_; 
v_res_7028_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3(v_00_u03b2_7019_, v_n_7020_, v_00_u03b1_7021_, v_aa_7022_, v_adjustResult_7023_, v_n_7024_, v_j_7025_, v_a_7026_, v_a_7027_);
lean_dec(v_n_7024_);
lean_dec_ref(v_aa_7022_);
lean_dec(v_n_7020_);
return v_res_7028_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg___lam__0(lean_object* v_x_7029_, lean_object* v_v_7030_){
_start:
{
lean_inc(v_v_7030_);
return v_v_7030_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg___lam__0___boxed(lean_object* v_x_7031_, lean_object* v_v_7032_){
_start:
{
lean_object* v_res_7033_; 
v_res_7033_ = l_Lean_Meta_LazyDiscrTree_findMatches___redArg___lam__0(v_x_7031_, v_v_7032_);
lean_dec(v_v_7032_);
lean_dec(v_x_7031_);
return v_res_7033_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findMatches___redArg(lean_object* v_ref_7035_, lean_object* v_addEntry_7036_, lean_object* v_droppedKeys_7037_, lean_object* v_constantsPerTask_7038_, lean_object* v_droppedEntriesRef_7039_, lean_object* v_ty_7040_, lean_object* v_a_7041_, lean_object* v_a_7042_, lean_object* v_a_7043_, lean_object* v_a_7044_){
_start:
{
lean_object* v___f_7046_; lean_object* v___y_7047_; uint8_t v___y_7048_; 
v___f_7046_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_findMatches___redArg___closed__0));
lean_inc(v_droppedEntriesRef_7039_);
lean_inc(v_droppedKeys_7037_);
lean_inc_ref(v_addEntry_7036_);
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg(v_addEntry_7036_, v_droppedKeys_7037_, v_droppedEntriesRef_7039_, v_a_7041_, v_a_7042_, v_a_7043_, v_a_7044_);
v___y_7047_ = _res.v0;
v___y_7048_ = _res.v1;
}
if (v___y_7048_ == 0)
{
return l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg(v___y_7047_, v_ref_7035_, v_addEntry_7036_, v_droppedKeys_7037_, v_constantsPerTask_7038_, v_droppedEntriesRef_7039_, v___f_7046_, v_ty_7040_, v_a_7041_, v_a_7042_, v_a_7043_, v_a_7044_);
}
else
{
uint8_t v_tag_7051_; 
lean_dec_ref(v_ty_7040_);
lean_dec(v_droppedEntriesRef_7039_);
lean_dec(v_constantsPerTask_7038_);
lean_dec(v_droppedKeys_7037_);
lean_dec_ref(v_addEntry_7036_);
v_tag_7051_ = 1;
struct lean_results_1 _res = {v___y_7047_, v_tag_7051_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg___boxed(lean_object* v_ref_7052_, lean_object* v_addEntry_7053_, lean_object* v_droppedKeys_7054_, lean_object* v_constantsPerTask_7055_, lean_object* v_droppedEntriesRef_7056_, lean_object* v_ty_7057_, lean_object* v_a_7058_, lean_object* v_a_7059_, lean_object* v_a_7060_, lean_object* v_a_7061_, lean_object* v_a_7062_){
_start:
{
lean_object* v_res_7063_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_findMatches___redArg(v_ref_7052_, v_addEntry_7053_, v_droppedKeys_7054_, v_constantsPerTask_7055_, v_droppedEntriesRef_7056_, v_ty_7057_, v_a_7058_, v_a_7059_, v_a_7060_, v_a_7061_);
v_res_7063_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7063_, 0, _res.v0);
}
lean_dec(v_a_7061_);
lean_dec_ref(v_a_7060_);
lean_dec(v_a_7059_);
lean_dec_ref(v_a_7058_);
lean_dec(v_ref_7052_);
return v_res_7063_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_LazyDiscrTree_findMatches(lean_object* v_00_u03b1_7064_, lean_object* v_ref_7065_, lean_object* v_addEntry_7066_, lean_object* v_droppedKeys_7067_, lean_object* v_constantsPerTask_7068_, lean_object* v_droppedEntriesRef_7069_, lean_object* v_ty_7070_, lean_object* v_a_7071_, lean_object* v_a_7072_, lean_object* v_a_7073_, lean_object* v_a_7074_){
_start:
{
return l_Lean_Meta_LazyDiscrTree_findMatches___redArg(v_ref_7065_, v_addEntry_7066_, v_droppedKeys_7067_, v_constantsPerTask_7068_, v_droppedEntriesRef_7069_, v_ty_7070_, v_a_7071_, v_a_7072_, v_a_7073_, v_a_7074_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___boxed(lean_object* v_00_u03b1_7078_, lean_object* v_ref_7079_, lean_object* v_addEntry_7080_, lean_object* v_droppedKeys_7081_, lean_object* v_constantsPerTask_7082_, lean_object* v_droppedEntriesRef_7083_, lean_object* v_ty_7084_, lean_object* v_a_7085_, lean_object* v_a_7086_, lean_object* v_a_7087_, lean_object* v_a_7088_, lean_object* v_a_7089_){
_start:
{
lean_object* v_res_7090_; 
{
struct lean_results_1 _res = l_Lean_Meta_LazyDiscrTree_findMatches(v_00_u03b1_7078_, v_ref_7079_, v_addEntry_7080_, v_droppedKeys_7081_, v_constantsPerTask_7082_, v_droppedEntriesRef_7083_, v_ty_7084_, v_a_7085_, v_a_7086_, v_a_7087_, v_a_7088_);
v_res_7090_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7090_, 0, _res.v0);
}
lean_dec(v_a_7088_);
lean_dec_ref(v_a_7087_);
lean_dec(v_a_7086_);
lean_dec_ref(v_a_7085_);
lean_dec(v_ref_7079_);
return v_res_7090_;
}
}
lean_object* runtime_initialize_Lean_Meta_CompletionName(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_DiscrTree(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_LazyDiscrTree(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_CompletionName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_DiscrTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_LazyDiscrTree_MatchClone_tmpStar = _init_l_Lean_Meta_LazyDiscrTree_MatchClone_tmpStar();
lean_mark_persistent(l_Lean_Meta_LazyDiscrTree_MatchClone_tmpStar);
l_Lean_Meta_LazyDiscrTree_initCapacity = _init_l_Lean_Meta_LazyDiscrTree_initCapacity();
lean_mark_persistent(l_Lean_Meta_LazyDiscrTree_initCapacity);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_LazyDiscrTree(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_CompletionName(uint8_t builtin);
lean_object* initialize_Lean_Meta_DiscrTree(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_LazyDiscrTree(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_CompletionName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_DiscrTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_LazyDiscrTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_LazyDiscrTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_LazyDiscrTree(builtin);
}
#ifdef __cplusplus
}
#endif
