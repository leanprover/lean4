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
lean_object* l_Lean_Meta_DiscrTree_reduceDT(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
uint8_t l_IO_CancelToken_isSet(lean_object*);
extern lean_object* l_Lean_interruptExceptionId;
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
uint8_t l_Lean_instBEqLiteral_beq(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t l_Lean_Literal_hash(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_getFirstDiscrPos(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
lean_object* l_Lean_Meta_throwIsDefEqStuck___redArg();
lean_object* l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_getReducibilityStatusCore(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isMatcherAppCore_x3f(lean_object*, lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_ignoreArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_ignoreArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_pushArgsAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_shouldAddAsStar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_shouldAddAsStar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg();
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
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__0;
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__1;
static lean_once_cell_t l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__2;
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__0_value;
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__1 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0_value)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0_value;
static const lean_ctor_object l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0_value)}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__1 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getMatchKeyArgs(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LazyDiscrTree_pushArgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_pushArgs___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_pushArgs___closed__0_value;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_pushArgs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_pushArgs___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushArgs(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_initCapacity;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_rootKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_rootKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_buildPath(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_buildPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_patternPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LazyDiscrTree_pushArgs___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_patternPath___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_patternPath___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_patternPath(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_patternPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_targetPath___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_targetPath___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_LazyDiscrTree_targetPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_LazyDiscrTree_targetPath___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_LazyDiscrTree_targetPath___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_targetPath___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_targetPath(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_targetPath___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_setTrie___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_setTrie___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_setTrie(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_setTrie___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntries(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntries___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalNode___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalNode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalNode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeyAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeyAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeyAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeyAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKey___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKey___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushRootCase(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushRootCase___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatch___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatch___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeys___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeys___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeys(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeys___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_collectSubtreeAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeyAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeyAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeyAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeyAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKey___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKey___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeys___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeys(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeys___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "lazy discriminator import initialization"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__2;
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "build module discriminator tree"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "lazy discriminator local search"};
static const lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatchesExt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
default: 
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
default: 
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
default: 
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
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_ignoreArg(lean_object* v_a_354_, lean_object* v_i_355_, lean_object* v_infos_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_){
_start:
{
lean_object* v___x_362_; uint8_t v___x_363_; 
v___x_362_ = lean_array_get_size(v_infos_356_);
v___x_363_ = lean_nat_dec_lt(v_i_355_, v___x_362_);
if (v___x_363_ == 0)
{
lean_object* v___x_364_; 
v___x_364_ = l_Lean_Meta_isProof(v_a_354_, v_a_357_, v_a_358_, v_a_359_, v_a_360_);
return v___x_364_;
}
else
{
lean_object* v_info_365_; uint8_t v_isInstance_366_; uint8_t v___y_368_; 
v_info_365_ = lean_array_fget_borrowed(v_infos_356_, v_i_355_);
v_isInstance_366_ = lean_ctor_get_uint8(v_info_365_, sizeof(void*)*1 + 4);
if (v_isInstance_366_ == 0)
{
uint8_t v___x_384_; 
v___x_384_ = l_Lean_Meta_ParamInfo_isImplicit(v_info_365_);
if (v___x_384_ == 0)
{
uint8_t v___x_385_; 
v___x_385_ = l_Lean_Meta_ParamInfo_isStrictImplicit(v_info_365_);
if (v___x_385_ == 0)
{
lean_object* v___x_386_; 
v___x_386_ = l_Lean_Meta_isProof(v_a_354_, v_a_357_, v_a_358_, v_a_359_, v_a_360_);
return v___x_386_;
}
else
{
v___y_368_ = v___x_385_;
goto v___jp_367_;
}
}
else
{
v___y_368_ = v___x_363_;
goto v___jp_367_;
}
}
else
{
lean_object* v___x_387_; lean_object* v___x_388_; 
lean_dec_ref(v_a_354_);
v___x_387_ = lean_box(v___x_363_);
v___x_388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_388_, 0, v___x_387_);
return v___x_388_;
}
v___jp_367_:
{
lean_object* v___x_369_; 
v___x_369_ = l_Lean_Meta_isType(v_a_354_, v_a_357_, v_a_358_, v_a_359_, v_a_360_);
if (lean_obj_tag(v___x_369_) == 0)
{
lean_object* v_a_370_; lean_object* v___x_372_; uint8_t v_isShared_373_; uint8_t v_isSharedCheck_383_; 
v_a_370_ = lean_ctor_get(v___x_369_, 0);
v_isSharedCheck_383_ = !lean_is_exclusive(v___x_369_);
if (v_isSharedCheck_383_ == 0)
{
v___x_372_ = v___x_369_;
v_isShared_373_ = v_isSharedCheck_383_;
goto v_resetjp_371_;
}
else
{
lean_inc(v_a_370_);
lean_dec(v___x_369_);
v___x_372_ = lean_box(0);
v_isShared_373_ = v_isSharedCheck_383_;
goto v_resetjp_371_;
}
v_resetjp_371_:
{
uint8_t v___x_374_; 
v___x_374_ = lean_unbox(v_a_370_);
lean_dec(v_a_370_);
if (v___x_374_ == 0)
{
lean_object* v___x_375_; lean_object* v___x_377_; 
v___x_375_ = lean_box(v___y_368_);
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 0, v___x_375_);
v___x_377_ = v___x_372_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v___x_375_);
v___x_377_ = v_reuseFailAlloc_378_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
return v___x_377_;
}
}
else
{
lean_object* v___x_379_; lean_object* v___x_381_; 
v___x_379_ = lean_box(v_isInstance_366_);
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 0, v___x_379_);
v___x_381_ = v___x_372_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v___x_379_);
v___x_381_ = v_reuseFailAlloc_382_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
return v___x_381_;
}
}
}
}
else
{
return v___x_369_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_ignoreArg___boxed(lean_object* v_a_389_, lean_object* v_i_390_, lean_object* v_infos_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_){
_start:
{
lean_object* v_res_397_; 
v_res_397_ = l_Lean_Meta_LazyDiscrTree_MatchClone_ignoreArg(v_a_389_, v_i_390_, v_infos_391_, v_a_392_, v_a_393_, v_a_394_, v_a_395_);
lean_dec(v_a_395_);
lean_dec_ref(v_a_394_);
lean_dec(v_a_393_);
lean_dec_ref(v_a_392_);
lean_dec_ref(v_infos_391_);
lean_dec(v_i_390_);
return v_res_397_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_pushArgsAux(lean_object* v_infos_398_, lean_object* v_x_399_, lean_object* v_x_400_, lean_object* v_x_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_){
_start:
{
if (lean_obj_tag(v_x_400_) == 5)
{
lean_object* v_fn_407_; lean_object* v_arg_408_; lean_object* v___x_409_; 
v_fn_407_ = lean_ctor_get(v_x_400_, 0);
lean_inc_ref(v_fn_407_);
v_arg_408_ = lean_ctor_get(v_x_400_, 1);
lean_inc_ref_n(v_arg_408_, 2);
lean_dec_ref_known(v_x_400_, 2);
v___x_409_ = l_Lean_Meta_LazyDiscrTree_MatchClone_ignoreArg(v_arg_408_, v_x_399_, v_infos_398_, v_a_402_, v_a_403_, v_a_404_, v_a_405_);
if (lean_obj_tag(v___x_409_) == 0)
{
lean_object* v_a_410_; uint8_t v___x_411_; 
v_a_410_ = lean_ctor_get(v___x_409_, 0);
lean_inc(v_a_410_);
lean_dec_ref_known(v___x_409_, 1);
v___x_411_ = lean_unbox(v_a_410_);
lean_dec(v_a_410_);
if (v___x_411_ == 0)
{
lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_412_ = lean_unsigned_to_nat(1u);
v___x_413_ = lean_nat_sub(v_x_399_, v___x_412_);
lean_dec(v_x_399_);
v___x_414_ = lean_array_push(v_x_401_, v_arg_408_);
v_x_399_ = v___x_413_;
v_x_400_ = v_fn_407_;
v_x_401_ = v___x_414_;
goto _start;
}
else
{
lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; 
lean_dec_ref(v_arg_408_);
v___x_416_ = lean_unsigned_to_nat(1u);
v___x_417_ = lean_nat_sub(v_x_399_, v___x_416_);
lean_dec(v_x_399_);
v___x_418_ = l_Lean_Meta_LazyDiscrTree_MatchClone_tmpStar;
v___x_419_ = lean_array_push(v_x_401_, v___x_418_);
v_x_399_ = v___x_417_;
v_x_400_ = v_fn_407_;
v_x_401_ = v___x_419_;
goto _start;
}
}
else
{
lean_object* v_a_421_; lean_object* v___x_423_; uint8_t v_isShared_424_; uint8_t v_isSharedCheck_428_; 
lean_dec_ref(v_arg_408_);
lean_dec_ref(v_fn_407_);
lean_dec_ref(v_x_401_);
lean_dec(v_x_399_);
v_a_421_ = lean_ctor_get(v___x_409_, 0);
v_isSharedCheck_428_ = !lean_is_exclusive(v___x_409_);
if (v_isSharedCheck_428_ == 0)
{
v___x_423_ = v___x_409_;
v_isShared_424_ = v_isSharedCheck_428_;
goto v_resetjp_422_;
}
else
{
lean_inc(v_a_421_);
lean_dec(v___x_409_);
v___x_423_ = lean_box(0);
v_isShared_424_ = v_isSharedCheck_428_;
goto v_resetjp_422_;
}
v_resetjp_422_:
{
lean_object* v___x_426_; 
if (v_isShared_424_ == 0)
{
v___x_426_ = v___x_423_;
goto v_reusejp_425_;
}
else
{
lean_object* v_reuseFailAlloc_427_; 
v_reuseFailAlloc_427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_427_, 0, v_a_421_);
v___x_426_ = v_reuseFailAlloc_427_;
goto v_reusejp_425_;
}
v_reusejp_425_:
{
return v___x_426_;
}
}
}
}
else
{
lean_object* v___x_429_; 
lean_dec_ref(v_x_400_);
lean_dec(v_x_399_);
v___x_429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_429_, 0, v_x_401_);
return v___x_429_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_pushArgsAux___boxed(lean_object* v_infos_430_, lean_object* v_x_431_, lean_object* v_x_432_, lean_object* v_x_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_){
_start:
{
lean_object* v_res_439_; 
v_res_439_ = l_Lean_Meta_LazyDiscrTree_MatchClone_pushArgsAux(v_infos_430_, v_x_431_, v_x_432_, v_x_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
lean_dec(v_a_437_);
lean_dec_ref(v_a_436_);
lean_dec(v_a_435_);
lean_dec_ref(v_a_434_);
lean_dec_ref(v_infos_430_);
return v_res_439_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral(lean_object* v_e_454_){
_start:
{
uint8_t v___x_455_; uint8_t v___x_456_; 
v___x_455_ = l_Lean_Expr_isRawNatLit(v_e_454_);
v___x_456_ = 1;
if (v___x_455_ == 0)
{
lean_object* v_f_457_; uint8_t v___x_458_; 
v_f_457_ = l_Lean_Expr_getAppFn(v_e_454_);
v___x_458_ = l_Lean_Expr_isConst(v_f_457_);
if (v___x_458_ == 0)
{
lean_dec_ref(v_f_457_);
lean_dec_ref(v_e_454_);
return v___x_455_;
}
else
{
lean_object* v_fName_459_; lean_object* v___x_477_; uint8_t v___x_478_; 
v_fName_459_ = l_Lean_Expr_constName_x21(v_f_457_);
lean_dec_ref(v_f_457_);
v___x_477_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__7));
v___x_478_ = lean_name_eq(v_fName_459_, v___x_477_);
if (v___x_478_ == 0)
{
goto v___jp_466_;
}
else
{
lean_object* v___x_479_; lean_object* v___x_480_; uint8_t v___x_481_; 
v___x_479_ = l_Lean_Expr_getAppNumArgs(v_e_454_);
v___x_480_ = lean_unsigned_to_nat(1u);
v___x_481_ = lean_nat_dec_eq(v___x_479_, v___x_480_);
lean_dec(v___x_479_);
if (v___x_481_ == 0)
{
goto v___jp_466_;
}
else
{
lean_object* v___x_482_; 
lean_dec(v_fName_459_);
v___x_482_ = l_Lean_Expr_appArg_x21(v_e_454_);
lean_dec_ref(v_e_454_);
v_e_454_ = v___x_482_;
goto _start;
}
}
v___jp_460_:
{
lean_object* v___x_461_; uint8_t v___x_462_; 
v___x_461_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__2));
v___x_462_ = lean_name_eq(v_fName_459_, v___x_461_);
lean_dec(v_fName_459_);
if (v___x_462_ == 0)
{
lean_dec_ref(v_e_454_);
return v___x_455_;
}
else
{
lean_object* v___x_463_; lean_object* v___x_464_; uint8_t v___x_465_; 
v___x_463_ = l_Lean_Expr_getAppNumArgs(v_e_454_);
lean_dec_ref(v_e_454_);
v___x_464_ = lean_unsigned_to_nat(0u);
v___x_465_ = lean_nat_dec_eq(v___x_463_, v___x_464_);
lean_dec(v___x_463_);
if (v___x_465_ == 0)
{
return v___x_465_;
}
else
{
return v___x_456_;
}
}
}
v___jp_466_:
{
lean_object* v___x_467_; uint8_t v___x_468_; 
v___x_467_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__5));
v___x_468_ = lean_name_eq(v_fName_459_, v___x_467_);
if (v___x_468_ == 0)
{
goto v___jp_460_;
}
else
{
lean_object* v___x_469_; lean_object* v___x_470_; uint8_t v___x_471_; 
v___x_469_ = l_Lean_Expr_getAppNumArgs(v_e_454_);
v___x_470_ = lean_unsigned_to_nat(3u);
v___x_471_ = lean_nat_dec_eq(v___x_469_, v___x_470_);
if (v___x_471_ == 0)
{
lean_dec(v___x_469_);
goto v___jp_460_;
}
else
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; 
lean_dec(v_fName_459_);
v___x_472_ = lean_unsigned_to_nat(1u);
v___x_473_ = lean_nat_sub(v___x_469_, v___x_472_);
lean_dec(v___x_469_);
v___x_474_ = lean_nat_sub(v___x_473_, v___x_472_);
lean_dec(v___x_473_);
v___x_475_ = l_Lean_Expr_getRevArg_x21(v_e_454_, v___x_474_);
lean_dec_ref(v_e_454_);
v_e_454_ = v___x_475_;
goto _start;
}
}
}
}
}
else
{
lean_dec_ref(v_e_454_);
return v___x_456_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___boxed(lean_object* v_e_484_){
_start:
{
uint8_t v_res_485_; lean_object* v_r_486_; 
v_res_485_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral(v_e_484_);
v_r_486_ = lean_box(v_res_485_);
return v_r_486_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f_loop(lean_object* v_e_489_){
_start:
{
lean_object* v_f_490_; 
v_f_490_ = l_Lean_Expr_getAppFn(v_e_489_);
switch(lean_obj_tag(v_f_490_))
{
case 9:
{
lean_object* v_a_491_; 
lean_dec_ref(v_e_489_);
v_a_491_ = lean_ctor_get(v_f_490_, 0);
lean_inc_ref(v_a_491_);
lean_dec_ref_known(v_f_490_, 1);
if (lean_obj_tag(v_a_491_) == 0)
{
lean_object* v_val_492_; lean_object* v___x_494_; uint8_t v_isShared_495_; uint8_t v_isSharedCheck_499_; 
v_val_492_ = lean_ctor_get(v_a_491_, 0);
v_isSharedCheck_499_ = !lean_is_exclusive(v_a_491_);
if (v_isSharedCheck_499_ == 0)
{
v___x_494_ = v_a_491_;
v_isShared_495_ = v_isSharedCheck_499_;
goto v_resetjp_493_;
}
else
{
lean_inc(v_val_492_);
lean_dec(v_a_491_);
v___x_494_ = lean_box(0);
v_isShared_495_ = v_isSharedCheck_499_;
goto v_resetjp_493_;
}
v_resetjp_493_:
{
lean_object* v___x_497_; 
if (v_isShared_495_ == 0)
{
lean_ctor_set_tag(v___x_494_, 1);
v___x_497_ = v___x_494_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v_val_492_);
v___x_497_ = v_reuseFailAlloc_498_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
return v___x_497_;
}
}
}
else
{
lean_object* v___x_500_; 
lean_dec_ref(v_a_491_);
v___x_500_ = lean_box(0);
return v___x_500_;
}
}
case 4:
{
lean_object* v_declName_501_; lean_object* v___x_522_; uint8_t v___x_523_; 
v_declName_501_ = lean_ctor_get(v_f_490_, 0);
lean_inc(v_declName_501_);
lean_dec_ref_known(v_f_490_, 2);
v___x_522_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__7));
v___x_523_ = lean_name_eq(v_declName_501_, v___x_522_);
if (v___x_523_ == 0)
{
goto v___jp_511_;
}
else
{
lean_object* v___x_524_; lean_object* v___x_525_; uint8_t v___x_526_; 
v___x_524_ = l_Lean_Expr_getAppNumArgs(v_e_489_);
v___x_525_ = lean_unsigned_to_nat(1u);
v___x_526_ = lean_nat_dec_eq(v___x_524_, v___x_525_);
lean_dec(v___x_524_);
if (v___x_526_ == 0)
{
goto v___jp_511_;
}
else
{
lean_object* v___x_527_; lean_object* v___x_528_; 
lean_dec(v_declName_501_);
v___x_527_ = l_Lean_Expr_appArg_x21(v_e_489_);
lean_dec_ref(v_e_489_);
v___x_528_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f_loop(v___x_527_);
if (lean_obj_tag(v___x_528_) == 0)
{
return v___x_528_;
}
else
{
lean_object* v_val_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_537_; 
v_val_529_ = lean_ctor_get(v___x_528_, 0);
v_isSharedCheck_537_ = !lean_is_exclusive(v___x_528_);
if (v_isSharedCheck_537_ == 0)
{
v___x_531_ = v___x_528_;
v_isShared_532_ = v_isSharedCheck_537_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_val_529_);
lean_dec(v___x_528_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_537_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
lean_object* v___x_533_; lean_object* v___x_535_; 
v___x_533_ = lean_nat_add(v_val_529_, v___x_525_);
lean_dec(v_val_529_);
if (v_isShared_532_ == 0)
{
lean_ctor_set(v___x_531_, 0, v___x_533_);
v___x_535_ = v___x_531_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v___x_533_);
v___x_535_ = v_reuseFailAlloc_536_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
return v___x_535_;
}
}
}
}
}
v___jp_502_:
{
lean_object* v___x_503_; uint8_t v___x_504_; 
v___x_503_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__2));
v___x_504_ = lean_name_eq(v_declName_501_, v___x_503_);
lean_dec(v_declName_501_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; 
lean_dec_ref(v_e_489_);
v___x_505_ = lean_box(0);
return v___x_505_;
}
else
{
lean_object* v___x_506_; lean_object* v___x_507_; uint8_t v___x_508_; 
v___x_506_ = l_Lean_Expr_getAppNumArgs(v_e_489_);
lean_dec_ref(v_e_489_);
v___x_507_ = lean_unsigned_to_nat(0u);
v___x_508_ = lean_nat_dec_eq(v___x_506_, v___x_507_);
lean_dec(v___x_506_);
if (v___x_508_ == 0)
{
lean_object* v___x_509_; 
v___x_509_ = lean_box(0);
return v___x_509_;
}
else
{
lean_object* v___x_510_; 
v___x_510_ = ((lean_object*)(l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f_loop___closed__0));
return v___x_510_;
}
}
}
v___jp_511_:
{
lean_object* v___x_512_; uint8_t v___x_513_; 
v___x_512_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__5));
v___x_513_ = lean_name_eq(v_declName_501_, v___x_512_);
if (v___x_513_ == 0)
{
goto v___jp_502_;
}
else
{
lean_object* v___x_514_; lean_object* v___x_515_; uint8_t v___x_516_; 
v___x_514_ = l_Lean_Expr_getAppNumArgs(v_e_489_);
v___x_515_ = lean_unsigned_to_nat(3u);
v___x_516_ = lean_nat_dec_eq(v___x_514_, v___x_515_);
if (v___x_516_ == 0)
{
lean_dec(v___x_514_);
goto v___jp_502_;
}
else
{
lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; 
lean_dec(v_declName_501_);
v___x_517_ = lean_unsigned_to_nat(1u);
v___x_518_ = lean_nat_sub(v___x_514_, v___x_517_);
lean_dec(v___x_514_);
v___x_519_ = lean_nat_sub(v___x_518_, v___x_517_);
lean_dec(v___x_518_);
v___x_520_ = l_Lean_Expr_getRevArg_x21(v_e_489_, v___x_519_);
lean_dec_ref(v_e_489_);
v_e_489_ = v___x_520_;
goto _start;
}
}
}
}
default: 
{
lean_object* v___x_538_; 
lean_dec_ref(v_f_490_);
lean_dec_ref(v_e_489_);
v___x_538_ = lean_box(0);
return v___x_538_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f(lean_object* v_e_539_){
_start:
{
uint8_t v___x_540_; 
lean_inc_ref(v_e_539_);
v___x_540_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral(v_e_539_);
if (v___x_540_ == 0)
{
lean_object* v___x_541_; 
lean_dec_ref(v_e_539_);
v___x_541_ = lean_box(0);
return v___x_541_;
}
else
{
lean_object* v___x_542_; 
v___x_542_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f_loop(v_e_539_);
if (lean_obj_tag(v___x_542_) == 1)
{
lean_object* v_val_543_; lean_object* v___x_545_; uint8_t v_isShared_546_; uint8_t v_isSharedCheck_551_; 
v_val_543_ = lean_ctor_get(v___x_542_, 0);
v_isSharedCheck_551_ = !lean_is_exclusive(v___x_542_);
if (v_isSharedCheck_551_ == 0)
{
v___x_545_ = v___x_542_;
v_isShared_546_ = v_isSharedCheck_551_;
goto v_resetjp_544_;
}
else
{
lean_inc(v_val_543_);
lean_dec(v___x_542_);
v___x_545_ = lean_box(0);
v_isShared_546_ = v_isSharedCheck_551_;
goto v_resetjp_544_;
}
v_resetjp_544_:
{
lean_object* v___x_547_; lean_object* v___x_549_; 
v___x_547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_547_, 0, v_val_543_);
if (v_isShared_546_ == 0)
{
lean_ctor_set(v___x_545_, 0, v___x_547_);
v___x_549_ = v___x_545_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v___x_547_);
v___x_549_ = v_reuseFailAlloc_550_;
goto v_reusejp_548_;
}
v_reusejp_548_:
{
return v___x_549_;
}
}
}
else
{
lean_object* v___x_552_; 
lean_dec(v___x_542_);
v___x_552_ = lean_box(0);
return v___x_552_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType(lean_object* v_e_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_){
_start:
{
lean_object* v___x_561_; 
v___x_561_ = lean_whnf(v_e_555_, v_a_556_, v_a_557_, v_a_558_, v_a_559_);
if (lean_obj_tag(v___x_561_) == 0)
{
lean_object* v_a_562_; lean_object* v___x_564_; uint8_t v_isShared_565_; uint8_t v_isSharedCheck_572_; 
v_a_562_ = lean_ctor_get(v___x_561_, 0);
v_isSharedCheck_572_ = !lean_is_exclusive(v___x_561_);
if (v_isSharedCheck_572_ == 0)
{
v___x_564_ = v___x_561_;
v_isShared_565_ = v_isSharedCheck_572_;
goto v_resetjp_563_;
}
else
{
lean_inc(v_a_562_);
lean_dec(v___x_561_);
v___x_564_ = lean_box(0);
v_isShared_565_ = v_isSharedCheck_572_;
goto v_resetjp_563_;
}
v_resetjp_563_:
{
lean_object* v___x_566_; uint8_t v___x_567_; lean_object* v___x_568_; lean_object* v___x_570_; 
v___x_566_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType___closed__0));
v___x_567_ = l_Lean_Expr_isConstOf(v_a_562_, v___x_566_);
lean_dec(v_a_562_);
v___x_568_ = lean_box(v___x_567_);
if (v_isShared_565_ == 0)
{
lean_ctor_set(v___x_564_, 0, v___x_568_);
v___x_570_ = v___x_564_;
goto v_reusejp_569_;
}
else
{
lean_object* v_reuseFailAlloc_571_; 
v_reuseFailAlloc_571_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_571_, 0, v___x_568_);
v___x_570_ = v_reuseFailAlloc_571_;
goto v_reusejp_569_;
}
v_reusejp_569_:
{
return v___x_570_;
}
}
}
else
{
lean_object* v_a_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_580_; 
v_a_573_ = lean_ctor_get(v___x_561_, 0);
v_isSharedCheck_580_ = !lean_is_exclusive(v___x_561_);
if (v_isSharedCheck_580_ == 0)
{
v___x_575_ = v___x_561_;
v_isShared_576_ = v_isSharedCheck_580_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_a_573_);
lean_dec(v___x_561_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_580_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v___x_578_; 
if (v_isShared_576_ == 0)
{
v___x_578_ = v___x_575_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_579_; 
v_reuseFailAlloc_579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_579_, 0, v_a_573_);
v___x_578_ = v_reuseFailAlloc_579_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
return v___x_578_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType___boxed(lean_object* v_e_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_){
_start:
{
lean_object* v_res_587_; 
v_res_587_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType(v_e_581_, v_a_582_, v_a_583_, v_a_584_, v_a_585_);
lean_dec(v_a_585_);
lean_dec_ref(v_a_584_);
lean_dec(v_a_583_);
lean_dec_ref(v_a_582_);
return v_res_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset(lean_object* v_fName_601_, lean_object* v_e_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_){
_start:
{
lean_object* v___x_665_; uint8_t v___x_666_; 
v___x_665_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__6));
v___x_666_ = lean_name_eq(v_fName_601_, v___x_665_);
if (v___x_666_ == 0)
{
goto v___jp_642_;
}
else
{
lean_object* v___x_667_; lean_object* v___x_668_; uint8_t v___x_669_; 
v___x_667_ = l_Lean_Expr_getAppNumArgs(v_e_602_);
v___x_668_ = lean_unsigned_to_nat(2u);
v___x_669_ = lean_nat_dec_eq(v___x_667_, v___x_668_);
lean_dec(v___x_667_);
if (v___x_669_ == 0)
{
goto v___jp_642_;
}
else
{
lean_object* v___x_670_; uint8_t v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; 
v___x_670_ = l_Lean_Expr_appArg_x21(v_e_602_);
v___x_671_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral(v___x_670_);
v___x_672_ = lean_box(v___x_671_);
v___x_673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_673_, 0, v___x_672_);
return v___x_673_;
}
}
v___jp_608_:
{
lean_object* v___x_609_; uint8_t v___x_610_; 
v___x_609_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral___closed__7));
v___x_610_ = lean_name_eq(v_fName_601_, v___x_609_);
if (v___x_610_ == 0)
{
lean_object* v___x_611_; lean_object* v___x_612_; 
v___x_611_ = lean_box(v___x_610_);
v___x_612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_612_, 0, v___x_611_);
return v___x_612_;
}
else
{
lean_object* v___x_613_; lean_object* v___x_614_; uint8_t v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; 
v___x_613_ = l_Lean_Expr_getAppNumArgs(v_e_602_);
v___x_614_ = lean_unsigned_to_nat(1u);
v___x_615_ = lean_nat_dec_eq(v___x_613_, v___x_614_);
lean_dec(v___x_613_);
v___x_616_ = lean_box(v___x_615_);
v___x_617_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_617_, 0, v___x_616_);
return v___x_617_;
}
}
v___jp_618_:
{
lean_object* v___x_619_; uint8_t v___x_620_; 
v___x_619_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__2));
v___x_620_ = lean_name_eq(v_fName_601_, v___x_619_);
if (v___x_620_ == 0)
{
goto v___jp_608_;
}
else
{
lean_object* v___x_621_; lean_object* v___x_622_; uint8_t v___x_623_; 
v___x_621_ = l_Lean_Expr_getAppNumArgs(v_e_602_);
v___x_622_ = lean_unsigned_to_nat(6u);
v___x_623_ = lean_nat_dec_eq(v___x_621_, v___x_622_);
if (v___x_623_ == 0)
{
lean_dec(v___x_621_);
goto v___jp_608_;
}
else
{
lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; 
v___x_624_ = lean_unsigned_to_nat(1u);
v___x_625_ = lean_nat_sub(v___x_621_, v___x_624_);
lean_dec(v___x_621_);
v___x_626_ = lean_nat_sub(v___x_625_, v___x_624_);
lean_dec(v___x_625_);
v___x_627_ = l_Lean_Expr_getRevArg_x21(v_e_602_, v___x_626_);
v___x_628_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType(v___x_627_, v_a_603_, v_a_604_, v_a_605_, v_a_606_);
if (lean_obj_tag(v___x_628_) == 0)
{
lean_object* v_a_629_; uint8_t v___x_630_; 
v_a_629_ = lean_ctor_get(v___x_628_, 0);
v___x_630_ = lean_unbox(v_a_629_);
if (v___x_630_ == 0)
{
return v___x_628_;
}
else
{
lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_640_; 
v_isSharedCheck_640_ = !lean_is_exclusive(v___x_628_);
if (v_isSharedCheck_640_ == 0)
{
lean_object* v_unused_641_; 
v_unused_641_ = lean_ctor_get(v___x_628_, 0);
lean_dec(v_unused_641_);
v___x_632_ = v___x_628_;
v_isShared_633_ = v_isSharedCheck_640_;
goto v_resetjp_631_;
}
else
{
lean_dec(v___x_628_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_640_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
lean_object* v___x_634_; uint8_t v___x_635_; lean_object* v___x_636_; lean_object* v___x_638_; 
v___x_634_ = l_Lean_Expr_appArg_x21(v_e_602_);
v___x_635_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral(v___x_634_);
v___x_636_ = lean_box(v___x_635_);
if (v_isShared_633_ == 0)
{
lean_ctor_set(v___x_632_, 0, v___x_636_);
v___x_638_ = v___x_632_;
goto v_reusejp_637_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v___x_636_);
v___x_638_ = v_reuseFailAlloc_639_;
goto v_reusejp_637_;
}
v_reusejp_637_:
{
return v___x_638_;
}
}
}
}
else
{
return v___x_628_;
}
}
}
}
v___jp_642_:
{
lean_object* v___x_643_; uint8_t v___x_644_; 
v___x_643_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___closed__5));
v___x_644_ = lean_name_eq(v_fName_601_, v___x_643_);
if (v___x_644_ == 0)
{
goto v___jp_618_;
}
else
{
lean_object* v___x_645_; lean_object* v___x_646_; uint8_t v___x_647_; 
v___x_645_ = l_Lean_Expr_getAppNumArgs(v_e_602_);
v___x_646_ = lean_unsigned_to_nat(4u);
v___x_647_ = lean_nat_dec_eq(v___x_645_, v___x_646_);
if (v___x_647_ == 0)
{
lean_dec(v___x_645_);
goto v___jp_618_;
}
else
{
lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; 
v___x_648_ = lean_unsigned_to_nat(1u);
v___x_649_ = lean_nat_sub(v___x_645_, v___x_648_);
lean_dec(v___x_645_);
v___x_650_ = l_Lean_Expr_getRevArg_x21(v_e_602_, v___x_649_);
v___x_651_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNatType(v___x_650_, v_a_603_, v_a_604_, v_a_605_, v_a_606_);
if (lean_obj_tag(v___x_651_) == 0)
{
lean_object* v_a_652_; uint8_t v___x_653_; 
v_a_652_ = lean_ctor_get(v___x_651_, 0);
v___x_653_ = lean_unbox(v_a_652_);
if (v___x_653_ == 0)
{
return v___x_651_;
}
else
{
lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_663_; 
v_isSharedCheck_663_ = !lean_is_exclusive(v___x_651_);
if (v_isSharedCheck_663_ == 0)
{
lean_object* v_unused_664_; 
v_unused_664_ = lean_ctor_get(v___x_651_, 0);
lean_dec(v_unused_664_);
v___x_655_ = v___x_651_;
v_isShared_656_ = v_isSharedCheck_663_;
goto v_resetjp_654_;
}
else
{
lean_dec(v___x_651_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_663_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v___x_657_; uint8_t v___x_658_; lean_object* v___x_659_; lean_object* v___x_661_; 
v___x_657_ = l_Lean_Expr_appArg_x21(v_e_602_);
v___x_658_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNumeral(v___x_657_);
v___x_659_ = lean_box(v___x_658_);
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 0, v___x_659_);
v___x_661_ = v___x_655_;
goto v_reusejp_660_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v___x_659_);
v___x_661_ = v_reuseFailAlloc_662_;
goto v_reusejp_660_;
}
v_reusejp_660_:
{
return v___x_661_;
}
}
}
}
else
{
return v___x_651_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset___boxed(lean_object* v_fName_674_, lean_object* v_e_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_){
_start:
{
lean_object* v_res_681_; 
v_res_681_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset(v_fName_674_, v_e_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_);
lean_dec(v_a_679_);
lean_dec_ref(v_a_678_);
lean_dec(v_a_677_);
lean_dec_ref(v_a_676_);
lean_dec_ref(v_e_675_);
lean_dec(v_fName_674_);
return v_res_681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_shouldAddAsStar(lean_object* v_fName_682_, lean_object* v_e_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_){
_start:
{
lean_object* v___x_689_; 
v___x_689_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset(v_fName_682_, v_e_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_);
return v___x_689_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_shouldAddAsStar___boxed(lean_object* v_fName_690_, lean_object* v_e_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_){
_start:
{
lean_object* v_res_697_; 
v_res_697_ = l_Lean_Meta_LazyDiscrTree_MatchClone_shouldAddAsStar(v_fName_690_, v_e_691_, v_a_692_, v_a_693_, v_a_694_, v_a_695_);
lean_dec(v_a_695_);
lean_dec_ref(v_a_694_);
lean_dec(v_a_693_);
lean_dec_ref(v_a_692_);
lean_dec_ref(v_e_691_);
lean_dec(v_fName_690_);
return v_res_697_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0(lean_object* v_e_700_, lean_object* v___y_701_, lean_object* v___y_702_){
_start:
{
uint8_t v___x_704_; 
v___x_704_ = l_Lean_Expr_hasLooseBVars(v_e_700_);
if (v___x_704_ == 0)
{
lean_object* v___x_705_; lean_object* v___x_706_; 
v___x_705_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_705_, 0, v_e_700_);
v___x_706_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_706_, 0, v___x_705_);
return v___x_706_;
}
else
{
uint8_t v___x_707_; uint8_t v___x_708_; 
v___x_707_ = 0;
v___x_708_ = l_Lean_Expr_isHeadBetaTarget(v_e_700_, v___x_707_);
if (v___x_708_ == 0)
{
lean_object* v___x_709_; lean_object* v___x_710_; 
lean_dec_ref(v_e_700_);
v___x_709_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0___closed__0));
v___x_710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_710_, 0, v___x_709_);
return v___x_710_;
}
else
{
lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; 
v___x_711_ = l_Lean_Expr_headBeta(v_e_700_);
lean_dec_ref(v_e_700_);
v___x_712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_712_, 0, v___x_711_);
v___x_713_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_713_, 0, v___x_712_);
return v___x_713_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0___boxed(lean_object* v_e_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_){
_start:
{
lean_object* v_res_718_; 
v_res_718_ = l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__0(v_e_714_, v___y_715_, v___y_716_);
lean_dec(v___y_716_);
lean_dec_ref(v___y_715_);
return v_res_718_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__1(lean_object* v_e_719_, lean_object* v___y_720_, lean_object* v___y_721_){
_start:
{
lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_723_, 0, v_e_719_);
v___x_724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_724_, 0, v___x_723_);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__1___boxed(lean_object* v_e_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
lean_object* v_res_729_; 
v_res_729_ = l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___lam__1(v_e_725_, v___y_726_, v___y_727_);
lean_dec(v___y_727_);
lean_dec_ref(v___y_726_);
return v_res_729_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; 
v___x_730_ = lean_box(0);
v___x_731_ = l_Lean_interruptExceptionId;
v___x_732_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_732_, 0, v___x_731_);
lean_ctor_set(v___x_732_, 1, v___x_730_);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg(){
_start:
{
lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_734_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg___closed__0);
v___x_735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_735_, 0, v___x_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object* v___y_736_){
_start:
{
lean_object* v_res_737_; 
v_res_737_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg();
return v_res_737_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_743_; lean_object* v___x_744_; 
v___x_743_ = l_Lean_maxRecDepthErrorMessage;
v___x_744_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_744_, 0, v___x_743_);
return v___x_744_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__4(void){
_start:
{
lean_object* v___x_745_; lean_object* v___x_746_; 
v___x_745_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__3);
v___x_746_ = l_Lean_MessageData_ofFormat(v___x_745_);
return v___x_746_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; 
v___x_747_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__4);
v___x_748_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__2));
v___x_749_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_749_, 0, v___x_748_);
lean_ctor_set(v___x_749_, 1, v___x_747_);
return v___x_749_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg(lean_object* v_ref_750_){
_start:
{
lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; 
v___x_752_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___closed__5);
v___x_753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_753_, 0, v_ref_750_);
lean_ctor_set(v___x_753_, 1, v___x_752_);
v___x_754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_754_, 0, v___x_753_);
return v___x_754_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object* v_ref_755_, lean_object* v___y_756_){
_start:
{
lean_object* v_res_757_; 
v_res_757_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_755_);
return v_res_757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___redArg(lean_object* v_x_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_){
_start:
{
lean_object* v___y_764_; lean_object* v___y_774_; uint8_t v___y_775_; uint8_t v___y_776_; uint16_t v___y_777_; lean_object* v___y_778_; lean_object* v___y_779_; uint8_t v___y_780_; lean_object* v_toCold_785_; lean_object* v_currRecDepth_786_; lean_object* v_ref_787_; uint16_t v_optionFlags_788_; uint8_t v_suppressElabErrors_789_; uint8_t v_checkDeprecated_790_; uint8_t v_isRecordingDeps_791_; lean_object* v_maxRecDepth_792_; lean_object* v_cancelTk_x3f_793_; 
v_toCold_785_ = lean_ctor_get(v___y_760_, 0);
v_currRecDepth_786_ = lean_ctor_get(v___y_760_, 1);
v_ref_787_ = lean_ctor_get(v___y_760_, 2);
v_optionFlags_788_ = lean_ctor_get_uint16(v___y_760_, sizeof(void*)*3);
v_suppressElabErrors_789_ = lean_ctor_get_uint8(v___y_760_, sizeof(void*)*3 + 2);
v_checkDeprecated_790_ = lean_ctor_get_uint8(v___y_760_, sizeof(void*)*3 + 3);
v_isRecordingDeps_791_ = lean_ctor_get_uint8(v___y_760_, sizeof(void*)*3 + 4);
v_maxRecDepth_792_ = lean_ctor_get(v_toCold_785_, 3);
v_cancelTk_x3f_793_ = lean_ctor_get(v_toCold_785_, 10);
if (lean_obj_tag(v_cancelTk_x3f_793_) == 1)
{
lean_object* v_val_799_; uint8_t v___x_800_; 
v_val_799_ = lean_ctor_get(v_cancelTk_x3f_793_, 0);
v___x_800_ = l_IO_CancelToken_isSet(v_val_799_);
if (v___x_800_ == 0)
{
goto v___jp_794_;
}
else
{
lean_object* v___x_801_; lean_object* v_a_802_; lean_object* v___x_804_; uint8_t v_isShared_805_; uint8_t v_isSharedCheck_809_; 
lean_dec_ref(v_x_758_);
v___x_801_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg();
v_a_802_ = lean_ctor_get(v___x_801_, 0);
v_isSharedCheck_809_ = !lean_is_exclusive(v___x_801_);
if (v_isSharedCheck_809_ == 0)
{
v___x_804_ = v___x_801_;
v_isShared_805_ = v_isSharedCheck_809_;
goto v_resetjp_803_;
}
else
{
lean_inc(v_a_802_);
lean_dec(v___x_801_);
v___x_804_ = lean_box(0);
v_isShared_805_ = v_isSharedCheck_809_;
goto v_resetjp_803_;
}
v_resetjp_803_:
{
lean_object* v___x_807_; 
if (v_isShared_805_ == 0)
{
v___x_807_ = v___x_804_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v_a_802_);
v___x_807_ = v_reuseFailAlloc_808_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
return v___x_807_;
}
}
}
}
else
{
goto v___jp_794_;
}
v___jp_763_:
{
if (lean_obj_tag(v___y_764_) == 0)
{
return v___y_764_;
}
else
{
lean_object* v_a_765_; lean_object* v___x_767_; uint8_t v_isShared_768_; uint8_t v_isSharedCheck_772_; 
v_a_765_ = lean_ctor_get(v___y_764_, 0);
v_isSharedCheck_772_ = !lean_is_exclusive(v___y_764_);
if (v_isSharedCheck_772_ == 0)
{
v___x_767_ = v___y_764_;
v_isShared_768_ = v_isSharedCheck_772_;
goto v_resetjp_766_;
}
else
{
lean_inc(v_a_765_);
lean_dec(v___y_764_);
v___x_767_ = lean_box(0);
v_isShared_768_ = v_isSharedCheck_772_;
goto v_resetjp_766_;
}
v_resetjp_766_:
{
lean_object* v___x_770_; 
if (v_isShared_768_ == 0)
{
v___x_770_ = v___x_767_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v_a_765_);
v___x_770_ = v_reuseFailAlloc_771_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
return v___x_770_;
}
}
}
}
v___jp_773_:
{
lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_781_ = lean_unsigned_to_nat(1u);
v___x_782_ = lean_nat_add(v___y_779_, v___x_781_);
lean_inc_ref(v___y_778_);
v___x_783_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_783_, 0, v___y_778_);
lean_ctor_set(v___x_783_, 1, v___x_782_);
lean_ctor_set(v___x_783_, 2, v___y_774_);
lean_ctor_set_uint16(v___x_783_, sizeof(void*)*3, v___y_777_);
lean_ctor_set_uint8(v___x_783_, sizeof(void*)*3 + 2, v___y_776_);
lean_ctor_set_uint8(v___x_783_, sizeof(void*)*3 + 3, v___y_780_);
lean_ctor_set_uint8(v___x_783_, sizeof(void*)*3 + 4, v___y_775_);
lean_inc(v___y_761_);
lean_inc(v___y_759_);
v___x_784_ = lean_apply_4(v_x_758_, v___y_759_, v___x_783_, v___y_761_, lean_box(0));
v___y_764_ = v___x_784_;
goto v___jp_763_;
}
v___jp_794_:
{
lean_object* v___x_795_; uint8_t v___x_796_; 
v___x_795_ = lean_unsigned_to_nat(0u);
v___x_796_ = lean_nat_dec_eq(v_maxRecDepth_792_, v___x_795_);
if (v___x_796_ == 0)
{
uint8_t v___x_797_; 
v___x_797_ = lean_nat_dec_eq(v_currRecDepth_786_, v_maxRecDepth_792_);
if (v___x_797_ == 0)
{
lean_inc(v_ref_787_);
v___y_774_ = v_ref_787_;
v___y_775_ = v_isRecordingDeps_791_;
v___y_776_ = v_suppressElabErrors_789_;
v___y_777_ = v_optionFlags_788_;
v___y_778_ = v_toCold_785_;
v___y_779_ = v_currRecDepth_786_;
v___y_780_ = v_checkDeprecated_790_;
goto v___jp_773_;
}
else
{
lean_object* v___x_798_; 
lean_dec_ref(v_x_758_);
lean_inc(v_ref_787_);
v___x_798_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_787_);
v___y_764_ = v___x_798_;
goto v___jp_763_;
}
}
else
{
lean_inc(v_ref_787_);
v___y_774_ = v_ref_787_;
v___y_775_ = v_isRecordingDeps_791_;
v___y_776_ = v_suppressElabErrors_789_;
v___y_777_ = v_optionFlags_788_;
v___y_778_ = v_toCold_785_;
v___y_779_ = v_currRecDepth_786_;
v___y_780_ = v_checkDeprecated_790_;
goto v___jp_773_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_x_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_){
_start:
{
lean_object* v_res_815_; 
v_res_815_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___redArg(v_x_810_, v___y_811_, v___y_812_, v___y_813_);
lean_dec(v___y_813_);
lean_dec_ref(v___y_812_);
lean_dec(v___y_811_);
return v_res_815_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(lean_object* v_x_816_, lean_object* v_x_817_){
_start:
{
if (lean_obj_tag(v_x_817_) == 0)
{
return v_x_816_;
}
else
{
lean_object* v_key_818_; lean_object* v_value_819_; lean_object* v_tail_820_; lean_object* v___x_822_; uint8_t v_isShared_823_; uint8_t v_isSharedCheck_843_; 
v_key_818_ = lean_ctor_get(v_x_817_, 0);
v_value_819_ = lean_ctor_get(v_x_817_, 1);
v_tail_820_ = lean_ctor_get(v_x_817_, 2);
v_isSharedCheck_843_ = !lean_is_exclusive(v_x_817_);
if (v_isSharedCheck_843_ == 0)
{
v___x_822_ = v_x_817_;
v_isShared_823_ = v_isSharedCheck_843_;
goto v_resetjp_821_;
}
else
{
lean_inc(v_tail_820_);
lean_inc(v_value_819_);
lean_inc(v_key_818_);
lean_dec(v_x_817_);
v___x_822_ = lean_box(0);
v_isShared_823_ = v_isSharedCheck_843_;
goto v_resetjp_821_;
}
v_resetjp_821_:
{
lean_object* v___x_824_; uint64_t v___x_825_; uint64_t v___x_826_; uint64_t v___x_827_; uint64_t v_fold_828_; uint64_t v___x_829_; uint64_t v___x_830_; uint64_t v___x_831_; size_t v___x_832_; size_t v___x_833_; size_t v___x_834_; size_t v___x_835_; size_t v___x_836_; lean_object* v___x_837_; lean_object* v___x_839_; 
v___x_824_ = lean_array_get_size(v_x_816_);
v___x_825_ = l_Lean_ExprStructEq_hash(v_key_818_);
v___x_826_ = 32ULL;
v___x_827_ = lean_uint64_shift_right(v___x_825_, v___x_826_);
v_fold_828_ = lean_uint64_xor(v___x_825_, v___x_827_);
v___x_829_ = 16ULL;
v___x_830_ = lean_uint64_shift_right(v_fold_828_, v___x_829_);
v___x_831_ = lean_uint64_xor(v_fold_828_, v___x_830_);
v___x_832_ = lean_uint64_to_usize(v___x_831_);
v___x_833_ = lean_usize_of_nat(v___x_824_);
v___x_834_ = ((size_t)1ULL);
v___x_835_ = lean_usize_sub(v___x_833_, v___x_834_);
v___x_836_ = lean_usize_land(v___x_832_, v___x_835_);
v___x_837_ = lean_array_uget_borrowed(v_x_816_, v___x_836_);
lean_inc(v___x_837_);
if (v_isShared_823_ == 0)
{
lean_ctor_set(v___x_822_, 2, v___x_837_);
v___x_839_ = v___x_822_;
goto v_reusejp_838_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v_key_818_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v_value_819_);
lean_ctor_set(v_reuseFailAlloc_842_, 2, v___x_837_);
v___x_839_ = v_reuseFailAlloc_842_;
goto v_reusejp_838_;
}
v_reusejp_838_:
{
lean_object* v___x_840_; 
v___x_840_ = lean_array_uset(v_x_816_, v___x_836_, v___x_839_);
v_x_816_ = v___x_840_;
v_x_817_ = v_tail_820_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(lean_object* v_i_844_, lean_object* v_source_845_, lean_object* v_target_846_){
_start:
{
lean_object* v___x_847_; uint8_t v___x_848_; 
v___x_847_ = lean_array_get_size(v_source_845_);
v___x_848_ = lean_nat_dec_lt(v_i_844_, v___x_847_);
if (v___x_848_ == 0)
{
lean_dec_ref(v_source_845_);
lean_dec(v_i_844_);
return v_target_846_;
}
else
{
lean_object* v_es_849_; lean_object* v___x_850_; lean_object* v_source_851_; lean_object* v_target_852_; lean_object* v___x_853_; lean_object* v___x_854_; 
v_es_849_ = lean_array_fget(v_source_845_, v_i_844_);
v___x_850_ = lean_box(0);
v_source_851_ = lean_array_fset(v_source_845_, v_i_844_, v___x_850_);
v_target_852_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_target_846_, v_es_849_);
v___x_853_ = lean_unsigned_to_nat(1u);
v___x_854_ = lean_nat_add(v_i_844_, v___x_853_);
lean_dec(v_i_844_);
v_i_844_ = v___x_854_;
v_source_845_ = v_source_851_;
v_target_846_ = v_target_852_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10___redArg(lean_object* v_data_856_){
_start:
{
lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v_nbuckets_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_857_ = lean_array_get_size(v_data_856_);
v___x_858_ = lean_unsigned_to_nat(2u);
v_nbuckets_859_ = lean_nat_mul(v___x_857_, v___x_858_);
v___x_860_ = lean_unsigned_to_nat(0u);
v___x_861_ = lean_box(0);
v___x_862_ = lean_mk_array(v_nbuckets_859_, v___x_861_);
v___x_863_ = lean_array_propagate_mark(v_data_856_, v___x_862_);
v___x_864_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v___x_860_, v_data_856_, v___x_863_);
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11___redArg(lean_object* v_a_865_, lean_object* v_b_866_, lean_object* v_x_867_){
_start:
{
if (lean_obj_tag(v_x_867_) == 0)
{
lean_dec(v_b_866_);
lean_dec_ref(v_a_865_);
return v_x_867_;
}
else
{
lean_object* v_key_868_; lean_object* v_value_869_; lean_object* v_tail_870_; lean_object* v___x_872_; uint8_t v_isShared_873_; uint8_t v_isSharedCheck_882_; 
v_key_868_ = lean_ctor_get(v_x_867_, 0);
v_value_869_ = lean_ctor_get(v_x_867_, 1);
v_tail_870_ = lean_ctor_get(v_x_867_, 2);
v_isSharedCheck_882_ = !lean_is_exclusive(v_x_867_);
if (v_isSharedCheck_882_ == 0)
{
v___x_872_ = v_x_867_;
v_isShared_873_ = v_isSharedCheck_882_;
goto v_resetjp_871_;
}
else
{
lean_inc(v_tail_870_);
lean_inc(v_value_869_);
lean_inc(v_key_868_);
lean_dec(v_x_867_);
v___x_872_ = lean_box(0);
v_isShared_873_ = v_isSharedCheck_882_;
goto v_resetjp_871_;
}
v_resetjp_871_:
{
uint8_t v___x_874_; 
v___x_874_ = l_Lean_ExprStructEq_beq(v_key_868_, v_a_865_);
if (v___x_874_ == 0)
{
lean_object* v___x_875_; lean_object* v___x_877_; 
v___x_875_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11___redArg(v_a_865_, v_b_866_, v_tail_870_);
if (v_isShared_873_ == 0)
{
lean_ctor_set(v___x_872_, 2, v___x_875_);
v___x_877_ = v___x_872_;
goto v_reusejp_876_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v_key_868_);
lean_ctor_set(v_reuseFailAlloc_878_, 1, v_value_869_);
lean_ctor_set(v_reuseFailAlloc_878_, 2, v___x_875_);
v___x_877_ = v_reuseFailAlloc_878_;
goto v_reusejp_876_;
}
v_reusejp_876_:
{
return v___x_877_;
}
}
else
{
lean_object* v___x_880_; 
lean_dec(v_value_869_);
lean_dec(v_key_868_);
if (v_isShared_873_ == 0)
{
lean_ctor_set(v___x_872_, 1, v_b_866_);
lean_ctor_set(v___x_872_, 0, v_a_865_);
v___x_880_ = v___x_872_;
goto v_reusejp_879_;
}
else
{
lean_object* v_reuseFailAlloc_881_; 
v_reuseFailAlloc_881_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_881_, 0, v_a_865_);
lean_ctor_set(v_reuseFailAlloc_881_, 1, v_b_866_);
lean_ctor_set(v_reuseFailAlloc_881_, 2, v_tail_870_);
v___x_880_ = v_reuseFailAlloc_881_;
goto v_reusejp_879_;
}
v_reusejp_879_:
{
return v___x_880_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg(lean_object* v_a_883_, lean_object* v_x_884_){
_start:
{
if (lean_obj_tag(v_x_884_) == 0)
{
uint8_t v___x_885_; 
v___x_885_ = 0;
return v___x_885_;
}
else
{
lean_object* v_key_886_; lean_object* v_tail_887_; uint8_t v___x_888_; 
v_key_886_ = lean_ctor_get(v_x_884_, 0);
v_tail_887_ = lean_ctor_get(v_x_884_, 2);
v___x_888_ = l_Lean_ExprStructEq_beq(v_key_886_, v_a_883_);
if (v___x_888_ == 0)
{
v_x_884_ = v_tail_887_;
goto _start;
}
else
{
return v___x_888_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg___boxed(lean_object* v_a_890_, lean_object* v_x_891_){
_start:
{
uint8_t v_res_892_; lean_object* v_r_893_; 
v_res_892_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg(v_a_890_, v_x_891_);
lean_dec(v_x_891_);
lean_dec_ref(v_a_890_);
v_r_893_ = lean_box(v_res_892_);
return v_r_893_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5___redArg(lean_object* v_m_894_, lean_object* v_a_895_, lean_object* v_b_896_){
_start:
{
lean_object* v_size_897_; lean_object* v_buckets_898_; lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_941_; 
v_size_897_ = lean_ctor_get(v_m_894_, 0);
v_buckets_898_ = lean_ctor_get(v_m_894_, 1);
v_isSharedCheck_941_ = !lean_is_exclusive(v_m_894_);
if (v_isSharedCheck_941_ == 0)
{
v___x_900_ = v_m_894_;
v_isShared_901_ = v_isSharedCheck_941_;
goto v_resetjp_899_;
}
else
{
lean_inc(v_buckets_898_);
lean_inc(v_size_897_);
lean_dec(v_m_894_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_941_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
lean_object* v___x_902_; uint64_t v___x_903_; uint64_t v___x_904_; uint64_t v___x_905_; uint64_t v_fold_906_; uint64_t v___x_907_; uint64_t v___x_908_; uint64_t v___x_909_; size_t v___x_910_; size_t v___x_911_; size_t v___x_912_; size_t v___x_913_; size_t v___x_914_; lean_object* v_bkt_915_; uint8_t v___x_916_; 
v___x_902_ = lean_array_get_size(v_buckets_898_);
v___x_903_ = l_Lean_ExprStructEq_hash(v_a_895_);
v___x_904_ = 32ULL;
v___x_905_ = lean_uint64_shift_right(v___x_903_, v___x_904_);
v_fold_906_ = lean_uint64_xor(v___x_903_, v___x_905_);
v___x_907_ = 16ULL;
v___x_908_ = lean_uint64_shift_right(v_fold_906_, v___x_907_);
v___x_909_ = lean_uint64_xor(v_fold_906_, v___x_908_);
v___x_910_ = lean_uint64_to_usize(v___x_909_);
v___x_911_ = lean_usize_of_nat(v___x_902_);
v___x_912_ = ((size_t)1ULL);
v___x_913_ = lean_usize_sub(v___x_911_, v___x_912_);
v___x_914_ = lean_usize_land(v___x_910_, v___x_913_);
v_bkt_915_ = lean_array_uget_borrowed(v_buckets_898_, v___x_914_);
v___x_916_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg(v_a_895_, v_bkt_915_);
if (v___x_916_ == 0)
{
lean_object* v___x_917_; lean_object* v_size_x27_918_; lean_object* v___x_919_; lean_object* v_buckets_x27_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; uint8_t v___x_926_; 
v___x_917_ = lean_unsigned_to_nat(1u);
v_size_x27_918_ = lean_nat_add(v_size_897_, v___x_917_);
lean_dec(v_size_897_);
lean_inc(v_bkt_915_);
v___x_919_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_919_, 0, v_a_895_);
lean_ctor_set(v___x_919_, 1, v_b_896_);
lean_ctor_set(v___x_919_, 2, v_bkt_915_);
v_buckets_x27_920_ = lean_array_uset(v_buckets_898_, v___x_914_, v___x_919_);
v___x_921_ = lean_unsigned_to_nat(4u);
v___x_922_ = lean_nat_mul(v_size_x27_918_, v___x_921_);
v___x_923_ = lean_unsigned_to_nat(3u);
v___x_924_ = lean_nat_div(v___x_922_, v___x_923_);
lean_dec(v___x_922_);
v___x_925_ = lean_array_get_size(v_buckets_x27_920_);
v___x_926_ = lean_nat_dec_le(v___x_924_, v___x_925_);
lean_dec(v___x_924_);
if (v___x_926_ == 0)
{
lean_object* v_val_927_; lean_object* v___x_929_; 
v_val_927_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10___redArg(v_buckets_x27_920_);
if (v_isShared_901_ == 0)
{
lean_ctor_set(v___x_900_, 1, v_val_927_);
lean_ctor_set(v___x_900_, 0, v_size_x27_918_);
v___x_929_ = v___x_900_;
goto v_reusejp_928_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v_size_x27_918_);
lean_ctor_set(v_reuseFailAlloc_930_, 1, v_val_927_);
v___x_929_ = v_reuseFailAlloc_930_;
goto v_reusejp_928_;
}
v_reusejp_928_:
{
return v___x_929_;
}
}
else
{
lean_object* v___x_932_; 
if (v_isShared_901_ == 0)
{
lean_ctor_set(v___x_900_, 1, v_buckets_x27_920_);
lean_ctor_set(v___x_900_, 0, v_size_x27_918_);
v___x_932_ = v___x_900_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v_size_x27_918_);
lean_ctor_set(v_reuseFailAlloc_933_, 1, v_buckets_x27_920_);
v___x_932_ = v_reuseFailAlloc_933_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
return v___x_932_;
}
}
}
else
{
lean_object* v___x_934_; lean_object* v_buckets_x27_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_939_; 
lean_inc(v_bkt_915_);
v___x_934_ = lean_box(0);
v_buckets_x27_935_ = lean_array_uset(v_buckets_898_, v___x_914_, v___x_934_);
v___x_936_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11___redArg(v_a_895_, v_b_896_, v_bkt_915_);
v___x_937_ = lean_array_uset(v_buckets_x27_935_, v___x_914_, v___x_936_);
if (v_isShared_901_ == 0)
{
lean_ctor_set(v___x_900_, 1, v___x_937_);
v___x_939_ = v___x_900_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_940_; 
v_reuseFailAlloc_940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_940_, 0, v_size_897_);
lean_ctor_set(v_reuseFailAlloc_940_, 1, v___x_937_);
v___x_939_ = v_reuseFailAlloc_940_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
return v___x_939_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__2(lean_object* v_a_942_, lean_object* v_e_943_, lean_object* v_a_944_){
_start:
{
lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_946_ = lean_st_ref_take(v_a_942_);
v___x_947_ = lean_box(0);
v___x_948_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5___redArg(v___x_946_, v_e_943_, v_a_944_);
v___x_949_ = lean_st_ref_put(v_a_942_, v___x_948_);
return v___x_947_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__2___boxed(lean_object* v_a_950_, lean_object* v_e_951_, lean_object* v_a_952_, lean_object* v___y_953_){
_start:
{
lean_object* v_res_954_; 
v_res_954_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__2(v_a_950_, v_e_951_, v_a_952_);
lean_dec(v_a_950_);
return v_res_954_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_955_, lean_object* v_x_956_){
_start:
{
if (lean_obj_tag(v_x_956_) == 0)
{
lean_object* v___x_957_; 
v___x_957_ = lean_box(0);
return v___x_957_;
}
else
{
lean_object* v_key_958_; lean_object* v_value_959_; lean_object* v_tail_960_; uint8_t v___x_961_; 
v_key_958_ = lean_ctor_get(v_x_956_, 0);
v_value_959_ = lean_ctor_get(v_x_956_, 1);
v_tail_960_ = lean_ctor_get(v_x_956_, 2);
v___x_961_ = l_Lean_ExprStructEq_beq(v_key_958_, v_a_955_);
if (v___x_961_ == 0)
{
v_x_956_ = v_tail_960_;
goto _start;
}
else
{
lean_object* v___x_963_; 
lean_inc(v_value_959_);
v___x_963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_963_, 0, v_value_959_);
return v___x_963_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_964_, lean_object* v_x_965_){
_start:
{
lean_object* v_res_966_; 
v_res_966_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg(v_a_964_, v_x_965_);
lean_dec(v_x_965_);
lean_dec_ref(v_a_964_);
return v_res_966_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg(lean_object* v_m_967_, lean_object* v_a_968_){
_start:
{
lean_object* v_buckets_969_; lean_object* v___x_970_; uint64_t v___x_971_; uint64_t v___x_972_; uint64_t v___x_973_; uint64_t v_fold_974_; uint64_t v___x_975_; uint64_t v___x_976_; uint64_t v___x_977_; size_t v___x_978_; size_t v___x_979_; size_t v___x_980_; size_t v___x_981_; size_t v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; 
v_buckets_969_ = lean_ctor_get(v_m_967_, 1);
v___x_970_ = lean_array_get_size(v_buckets_969_);
v___x_971_ = l_Lean_ExprStructEq_hash(v_a_968_);
v___x_972_ = 32ULL;
v___x_973_ = lean_uint64_shift_right(v___x_971_, v___x_972_);
v_fold_974_ = lean_uint64_xor(v___x_971_, v___x_973_);
v___x_975_ = 16ULL;
v___x_976_ = lean_uint64_shift_right(v_fold_974_, v___x_975_);
v___x_977_ = lean_uint64_xor(v_fold_974_, v___x_976_);
v___x_978_ = lean_uint64_to_usize(v___x_977_);
v___x_979_ = lean_usize_of_nat(v___x_970_);
v___x_980_ = ((size_t)1ULL);
v___x_981_ = lean_usize_sub(v___x_979_, v___x_980_);
v___x_982_ = lean_usize_land(v___x_978_, v___x_981_);
v___x_983_ = lean_array_uget_borrowed(v_buckets_969_, v___x_982_);
v___x_984_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg(v_a_968_, v___x_983_);
return v___x_984_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_985_, lean_object* v_a_986_){
_start:
{
lean_object* v_res_987_; 
v_res_987_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg(v_m_985_, v_a_986_);
lean_dec_ref(v_a_986_);
lean_dec_ref(v_m_985_);
return v_res_987_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0(lean_object* v_00_u03b1_988_, lean_object* v_x_989_, lean_object* v___y_990_, lean_object* v___y_991_){
_start:
{
lean_object* v___x_993_; lean_object* v___x_994_; 
v___x_993_ = lean_apply_1(v_x_989_, lean_box(0));
v___x_994_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_994_, 0, v___x_993_);
return v___x_994_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0___boxed(lean_object* v_00_u03b1_995_, lean_object* v_x_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_){
_start:
{
lean_object* v_res_1000_; 
v_res_1000_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0(v_00_u03b1_995_, v_x_996_, v___y_997_, v___y_998_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
return v_res_1000_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__3(lean_object* v_pre_1002_, lean_object* v_post_1003_, size_t v_sz_1004_, size_t v_i_1005_, lean_object* v_bs_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_){
_start:
{
uint8_t v___x_1011_; 
v___x_1011_ = lean_usize_dec_lt(v_i_1005_, v_sz_1004_);
if (v___x_1011_ == 0)
{
lean_object* v___x_1012_; 
lean_dec_ref(v_post_1003_);
lean_dec_ref(v_pre_1002_);
v___x_1012_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1012_, 0, v_bs_1006_);
return v___x_1012_;
}
else
{
lean_object* v_v_1013_; lean_object* v___x_1014_; lean_object* v_bs_x27_1015_; lean_object* v___x_1016_; 
v_v_1013_ = lean_array_uget(v_bs_1006_, v_i_1005_);
v___x_1014_ = lean_unsigned_to_nat(0u);
v_bs_x27_1015_ = lean_array_uset(v_bs_1006_, v_i_1005_, v___x_1014_);
lean_inc_ref(v_post_1003_);
lean_inc_ref(v_pre_1002_);
v___x_1016_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1002_, v_post_1003_, v_v_1013_, v___y_1007_, v___y_1008_, v___y_1009_);
if (lean_obj_tag(v___x_1016_) == 0)
{
lean_object* v_a_1017_; size_t v___x_1018_; size_t v___x_1019_; lean_object* v___x_1020_; 
v_a_1017_ = lean_ctor_get(v___x_1016_, 0);
lean_inc(v_a_1017_);
lean_dec_ref_known(v___x_1016_, 1);
v___x_1018_ = ((size_t)1ULL);
v___x_1019_ = lean_usize_add(v_i_1005_, v___x_1018_);
v___x_1020_ = lean_array_uset(v_bs_x27_1015_, v_i_1005_, v_a_1017_);
v_i_1005_ = v___x_1019_;
v_bs_1006_ = v___x_1020_;
goto _start;
}
else
{
lean_object* v_a_1022_; lean_object* v___x_1024_; uint8_t v_isShared_1025_; uint8_t v_isSharedCheck_1029_; 
lean_dec_ref(v_bs_x27_1015_);
lean_dec_ref(v_post_1003_);
lean_dec_ref(v_pre_1002_);
v_a_1022_ = lean_ctor_get(v___x_1016_, 0);
v_isSharedCheck_1029_ = !lean_is_exclusive(v___x_1016_);
if (v_isSharedCheck_1029_ == 0)
{
v___x_1024_ = v___x_1016_;
v_isShared_1025_ = v_isSharedCheck_1029_;
goto v_resetjp_1023_;
}
else
{
lean_inc(v_a_1022_);
lean_dec(v___x_1016_);
v___x_1024_ = lean_box(0);
v_isShared_1025_ = v_isSharedCheck_1029_;
goto v_resetjp_1023_;
}
v_resetjp_1023_:
{
lean_object* v___x_1027_; 
if (v_isShared_1025_ == 0)
{
v___x_1027_ = v___x_1024_;
goto v_reusejp_1026_;
}
else
{
lean_object* v_reuseFailAlloc_1028_; 
v_reuseFailAlloc_1028_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1028_, 0, v_a_1022_);
v___x_1027_ = v_reuseFailAlloc_1028_;
goto v_reusejp_1026_;
}
v_reusejp_1026_:
{
return v___x_1027_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1(lean_object* v___x_1032_, lean_object* v_pre_1033_, lean_object* v_e_1034_, lean_object* v_post_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_){
_start:
{
lean_object* v___x_1040_; 
v___x_1040_ = l_Lean_Core_checkSystem(v___x_1032_, v___y_1037_, v___y_1038_);
if (lean_obj_tag(v___x_1040_) == 0)
{
lean_object* v___x_1041_; 
lean_dec_ref_known(v___x_1040_, 1);
lean_inc_ref(v_pre_1033_);
lean_inc(v___y_1038_);
lean_inc_ref(v___y_1037_);
lean_inc_ref(v_e_1034_);
v___x_1041_ = lean_apply_4(v_pre_1033_, v_e_1034_, v___y_1037_, v___y_1038_, lean_box(0));
if (lean_obj_tag(v___x_1041_) == 0)
{
lean_object* v_a_1042_; lean_object* v___x_1044_; uint8_t v_isShared_1045_; uint8_t v_isSharedCheck_1176_; 
v_a_1042_ = lean_ctor_get(v___x_1041_, 0);
v_isSharedCheck_1176_ = !lean_is_exclusive(v___x_1041_);
if (v_isSharedCheck_1176_ == 0)
{
v___x_1044_ = v___x_1041_;
v_isShared_1045_ = v_isSharedCheck_1176_;
goto v_resetjp_1043_;
}
else
{
lean_inc(v_a_1042_);
lean_dec(v___x_1041_);
v___x_1044_ = lean_box(0);
v_isShared_1045_ = v_isSharedCheck_1176_;
goto v_resetjp_1043_;
}
v_resetjp_1043_:
{
lean_object* v___y_1047_; lean_object* v_f_1048_; lean_object* v_args_1049_; lean_object* v___y_1067_; 
switch(lean_obj_tag(v_a_1042_))
{
case 0:
{
lean_object* v_e_1166_; lean_object* v___x_1168_; 
lean_dec_ref(v_post_1035_);
lean_dec_ref(v_e_1034_);
lean_dec_ref(v_pre_1033_);
v_e_1166_ = lean_ctor_get(v_a_1042_, 0);
lean_inc_ref(v_e_1166_);
lean_dec_ref_known(v_a_1042_, 1);
if (v_isShared_1045_ == 0)
{
lean_ctor_set(v___x_1044_, 0, v_e_1166_);
v___x_1168_ = v___x_1044_;
goto v_reusejp_1167_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v_e_1166_);
v___x_1168_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1167_;
}
v_reusejp_1167_:
{
return v___x_1168_;
}
}
case 1:
{
lean_object* v_e_1170_; lean_object* v___x_1171_; 
lean_del_object(v___x_1044_);
lean_dec_ref(v_e_1034_);
v_e_1170_ = lean_ctor_get(v_a_1042_, 0);
lean_inc_ref(v_e_1170_);
lean_dec_ref_known(v_a_1042_, 1);
lean_inc_ref(v_post_1035_);
lean_inc_ref(v_pre_1033_);
v___x_1171_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1033_, v_post_1035_, v_e_1170_, v___y_1036_, v___y_1037_, v___y_1038_);
if (lean_obj_tag(v___x_1171_) == 0)
{
lean_object* v_a_1172_; lean_object* v___x_1173_; 
v_a_1172_ = lean_ctor_get(v___x_1171_, 0);
lean_inc(v_a_1172_);
lean_dec_ref_known(v___x_1171_, 1);
v___x_1173_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v_a_1172_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1173_;
}
else
{
lean_dec_ref(v_post_1035_);
lean_dec_ref(v_pre_1033_);
return v___x_1171_;
}
}
default: 
{
lean_object* v_e_x3f_1174_; 
lean_del_object(v___x_1044_);
v_e_x3f_1174_ = lean_ctor_get(v_a_1042_, 0);
lean_inc(v_e_x3f_1174_);
lean_dec_ref_known(v_a_1042_, 1);
if (lean_obj_tag(v_e_x3f_1174_) == 0)
{
v___y_1067_ = v_e_1034_;
goto v___jp_1066_;
}
else
{
lean_object* v_val_1175_; 
lean_dec_ref(v_e_1034_);
v_val_1175_ = lean_ctor_get(v_e_x3f_1174_, 0);
lean_inc(v_val_1175_);
lean_dec_ref_known(v_e_x3f_1174_, 1);
v___y_1067_ = v_val_1175_;
goto v___jp_1066_;
}
}
}
v___jp_1046_:
{
lean_object* v___x_1050_; 
lean_inc_ref(v_post_1035_);
lean_inc_ref(v_pre_1033_);
v___x_1050_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1033_, v_post_1035_, v_f_1048_, v___y_1036_, v___y_1037_, v___y_1038_);
if (lean_obj_tag(v___x_1050_) == 0)
{
lean_object* v_a_1051_; size_t v_sz_1052_; size_t v___x_1053_; lean_object* v___x_1054_; 
v_a_1051_ = lean_ctor_get(v___x_1050_, 0);
lean_inc(v_a_1051_);
lean_dec_ref_known(v___x_1050_, 1);
v_sz_1052_ = lean_array_size(v_args_1049_);
v___x_1053_ = ((size_t)0ULL);
lean_inc_ref(v_post_1035_);
lean_inc_ref(v_pre_1033_);
v___x_1054_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__3(v_pre_1033_, v_post_1035_, v_sz_1052_, v___x_1053_, v_args_1049_, v___y_1036_, v___y_1037_, v___y_1038_);
if (lean_obj_tag(v___x_1054_) == 0)
{
lean_object* v_a_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; 
v_a_1055_ = lean_ctor_get(v___x_1054_, 0);
lean_inc(v_a_1055_);
lean_dec_ref_known(v___x_1054_, 1);
v___x_1056_ = l_Lean_Expr_updateAppN(v___y_1047_, v_a_1051_, v_a_1055_);
lean_dec(v_a_1055_);
lean_dec_ref(v___y_1047_);
v___x_1057_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___x_1056_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1057_;
}
else
{
lean_object* v_a_1058_; lean_object* v___x_1060_; uint8_t v_isShared_1061_; uint8_t v_isSharedCheck_1065_; 
lean_dec(v_a_1051_);
lean_dec_ref(v___y_1047_);
lean_dec_ref(v_post_1035_);
lean_dec_ref(v_pre_1033_);
v_a_1058_ = lean_ctor_get(v___x_1054_, 0);
v_isSharedCheck_1065_ = !lean_is_exclusive(v___x_1054_);
if (v_isSharedCheck_1065_ == 0)
{
v___x_1060_ = v___x_1054_;
v_isShared_1061_ = v_isSharedCheck_1065_;
goto v_resetjp_1059_;
}
else
{
lean_inc(v_a_1058_);
lean_dec(v___x_1054_);
v___x_1060_ = lean_box(0);
v_isShared_1061_ = v_isSharedCheck_1065_;
goto v_resetjp_1059_;
}
v_resetjp_1059_:
{
lean_object* v___x_1063_; 
if (v_isShared_1061_ == 0)
{
v___x_1063_ = v___x_1060_;
goto v_reusejp_1062_;
}
else
{
lean_object* v_reuseFailAlloc_1064_; 
v_reuseFailAlloc_1064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1064_, 0, v_a_1058_);
v___x_1063_ = v_reuseFailAlloc_1064_;
goto v_reusejp_1062_;
}
v_reusejp_1062_:
{
return v___x_1063_;
}
}
}
}
else
{
lean_dec_ref(v_args_1049_);
lean_dec_ref(v___y_1047_);
lean_dec_ref(v_post_1035_);
lean_dec_ref(v_pre_1033_);
return v___x_1050_;
}
}
v___jp_1066_:
{
switch(lean_obj_tag(v___y_1067_))
{
case 7:
{
lean_object* v_binderName_1068_; lean_object* v_binderType_1069_; lean_object* v_body_1070_; uint8_t v_binderInfo_1071_; lean_object* v___x_1072_; 
v_binderName_1068_ = lean_ctor_get(v___y_1067_, 0);
v_binderType_1069_ = lean_ctor_get(v___y_1067_, 1);
v_body_1070_ = lean_ctor_get(v___y_1067_, 2);
v_binderInfo_1071_ = lean_ctor_get_uint8(v___y_1067_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1069_);
lean_inc_ref(v_post_1035_);
lean_inc_ref(v_pre_1033_);
v___x_1072_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1033_, v_post_1035_, v_binderType_1069_, v___y_1036_, v___y_1037_, v___y_1038_);
if (lean_obj_tag(v___x_1072_) == 0)
{
lean_object* v_a_1073_; lean_object* v___x_1074_; 
v_a_1073_ = lean_ctor_get(v___x_1072_, 0);
lean_inc(v_a_1073_);
lean_dec_ref_known(v___x_1072_, 1);
lean_inc_ref(v_body_1070_);
lean_inc_ref(v_post_1035_);
lean_inc_ref(v_pre_1033_);
v___x_1074_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1033_, v_post_1035_, v_body_1070_, v___y_1036_, v___y_1037_, v___y_1038_);
if (lean_obj_tag(v___x_1074_) == 0)
{
lean_object* v_a_1075_; size_t v___x_1076_; size_t v___x_1077_; uint8_t v___x_1078_; 
v_a_1075_ = lean_ctor_get(v___x_1074_, 0);
lean_inc(v_a_1075_);
lean_dec_ref_known(v___x_1074_, 1);
v___x_1076_ = lean_ptr_addr(v_binderType_1069_);
v___x_1077_ = lean_ptr_addr(v_a_1073_);
v___x_1078_ = lean_usize_dec_eq(v___x_1076_, v___x_1077_);
if (v___x_1078_ == 0)
{
lean_object* v___x_1079_; lean_object* v___x_1080_; 
lean_inc(v_binderName_1068_);
lean_dec_ref_known(v___y_1067_, 3);
v___x_1079_ = l_Lean_Expr_forallE___override(v_binderName_1068_, v_a_1073_, v_a_1075_, v_binderInfo_1071_);
v___x_1080_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___x_1079_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1080_;
}
else
{
size_t v___x_1081_; size_t v___x_1082_; uint8_t v___x_1083_; 
v___x_1081_ = lean_ptr_addr(v_body_1070_);
v___x_1082_ = lean_ptr_addr(v_a_1075_);
v___x_1083_ = lean_usize_dec_eq(v___x_1081_, v___x_1082_);
if (v___x_1083_ == 0)
{
lean_object* v___x_1084_; lean_object* v___x_1085_; 
lean_inc(v_binderName_1068_);
lean_dec_ref_known(v___y_1067_, 3);
v___x_1084_ = l_Lean_Expr_forallE___override(v_binderName_1068_, v_a_1073_, v_a_1075_, v_binderInfo_1071_);
v___x_1085_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___x_1084_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1085_;
}
else
{
uint8_t v___x_1086_; 
v___x_1086_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1071_, v_binderInfo_1071_);
if (v___x_1086_ == 0)
{
lean_object* v___x_1087_; lean_object* v___x_1088_; 
lean_inc(v_binderName_1068_);
lean_dec_ref_known(v___y_1067_, 3);
v___x_1087_ = l_Lean_Expr_forallE___override(v_binderName_1068_, v_a_1073_, v_a_1075_, v_binderInfo_1071_);
v___x_1088_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___x_1087_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1088_;
}
else
{
lean_object* v___x_1089_; 
lean_dec(v_a_1075_);
lean_dec(v_a_1073_);
v___x_1089_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___y_1067_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1089_;
}
}
}
}
else
{
lean_dec(v_a_1073_);
lean_dec_ref_known(v___y_1067_, 3);
lean_dec_ref(v_post_1035_);
lean_dec_ref(v_pre_1033_);
return v___x_1074_;
}
}
else
{
lean_dec_ref_known(v___y_1067_, 3);
lean_dec_ref(v_post_1035_);
lean_dec_ref(v_pre_1033_);
return v___x_1072_;
}
}
case 6:
{
lean_object* v_binderName_1090_; lean_object* v_binderType_1091_; lean_object* v_body_1092_; uint8_t v_binderInfo_1093_; lean_object* v___x_1094_; 
v_binderName_1090_ = lean_ctor_get(v___y_1067_, 0);
v_binderType_1091_ = lean_ctor_get(v___y_1067_, 1);
v_body_1092_ = lean_ctor_get(v___y_1067_, 2);
v_binderInfo_1093_ = lean_ctor_get_uint8(v___y_1067_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1091_);
lean_inc_ref(v_post_1035_);
lean_inc_ref(v_pre_1033_);
v___x_1094_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1033_, v_post_1035_, v_binderType_1091_, v___y_1036_, v___y_1037_, v___y_1038_);
if (lean_obj_tag(v___x_1094_) == 0)
{
lean_object* v_a_1095_; lean_object* v___x_1096_; 
v_a_1095_ = lean_ctor_get(v___x_1094_, 0);
lean_inc(v_a_1095_);
lean_dec_ref_known(v___x_1094_, 1);
lean_inc_ref(v_body_1092_);
lean_inc_ref(v_post_1035_);
lean_inc_ref(v_pre_1033_);
v___x_1096_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1033_, v_post_1035_, v_body_1092_, v___y_1036_, v___y_1037_, v___y_1038_);
if (lean_obj_tag(v___x_1096_) == 0)
{
lean_object* v_a_1097_; size_t v___x_1098_; size_t v___x_1099_; uint8_t v___x_1100_; 
v_a_1097_ = lean_ctor_get(v___x_1096_, 0);
lean_inc(v_a_1097_);
lean_dec_ref_known(v___x_1096_, 1);
v___x_1098_ = lean_ptr_addr(v_binderType_1091_);
v___x_1099_ = lean_ptr_addr(v_a_1095_);
v___x_1100_ = lean_usize_dec_eq(v___x_1098_, v___x_1099_);
if (v___x_1100_ == 0)
{
lean_object* v___x_1101_; lean_object* v___x_1102_; 
lean_inc(v_binderName_1090_);
lean_dec_ref_known(v___y_1067_, 3);
v___x_1101_ = l_Lean_Expr_lam___override(v_binderName_1090_, v_a_1095_, v_a_1097_, v_binderInfo_1093_);
v___x_1102_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___x_1101_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1102_;
}
else
{
size_t v___x_1103_; size_t v___x_1104_; uint8_t v___x_1105_; 
v___x_1103_ = lean_ptr_addr(v_body_1092_);
v___x_1104_ = lean_ptr_addr(v_a_1097_);
v___x_1105_ = lean_usize_dec_eq(v___x_1103_, v___x_1104_);
if (v___x_1105_ == 0)
{
lean_object* v___x_1106_; lean_object* v___x_1107_; 
lean_inc(v_binderName_1090_);
lean_dec_ref_known(v___y_1067_, 3);
v___x_1106_ = l_Lean_Expr_lam___override(v_binderName_1090_, v_a_1095_, v_a_1097_, v_binderInfo_1093_);
v___x_1107_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___x_1106_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1107_;
}
else
{
uint8_t v___x_1108_; 
v___x_1108_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1093_, v_binderInfo_1093_);
if (v___x_1108_ == 0)
{
lean_object* v___x_1109_; lean_object* v___x_1110_; 
lean_inc(v_binderName_1090_);
lean_dec_ref_known(v___y_1067_, 3);
v___x_1109_ = l_Lean_Expr_lam___override(v_binderName_1090_, v_a_1095_, v_a_1097_, v_binderInfo_1093_);
v___x_1110_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___x_1109_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1110_;
}
else
{
lean_object* v___x_1111_; 
lean_dec(v_a_1097_);
lean_dec(v_a_1095_);
v___x_1111_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___y_1067_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1111_;
}
}
}
}
else
{
lean_dec(v_a_1095_);
lean_dec_ref_known(v___y_1067_, 3);
lean_dec_ref(v_post_1035_);
lean_dec_ref(v_pre_1033_);
return v___x_1096_;
}
}
else
{
lean_dec_ref_known(v___y_1067_, 3);
lean_dec_ref(v_post_1035_);
lean_dec_ref(v_pre_1033_);
return v___x_1094_;
}
}
case 8:
{
lean_object* v_declName_1112_; lean_object* v_type_1113_; lean_object* v_value_1114_; lean_object* v_body_1115_; uint8_t v_nondep_1116_; lean_object* v___x_1117_; 
v_declName_1112_ = lean_ctor_get(v___y_1067_, 0);
v_type_1113_ = lean_ctor_get(v___y_1067_, 1);
v_value_1114_ = lean_ctor_get(v___y_1067_, 2);
v_body_1115_ = lean_ctor_get(v___y_1067_, 3);
v_nondep_1116_ = lean_ctor_get_uint8(v___y_1067_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_1113_);
lean_inc_ref(v_post_1035_);
lean_inc_ref(v_pre_1033_);
v___x_1117_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1033_, v_post_1035_, v_type_1113_, v___y_1036_, v___y_1037_, v___y_1038_);
if (lean_obj_tag(v___x_1117_) == 0)
{
lean_object* v_a_1118_; lean_object* v___x_1119_; 
v_a_1118_ = lean_ctor_get(v___x_1117_, 0);
lean_inc(v_a_1118_);
lean_dec_ref_known(v___x_1117_, 1);
lean_inc_ref(v_value_1114_);
lean_inc_ref(v_post_1035_);
lean_inc_ref(v_pre_1033_);
v___x_1119_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1033_, v_post_1035_, v_value_1114_, v___y_1036_, v___y_1037_, v___y_1038_);
if (lean_obj_tag(v___x_1119_) == 0)
{
lean_object* v_a_1120_; lean_object* v___x_1121_; 
v_a_1120_ = lean_ctor_get(v___x_1119_, 0);
lean_inc(v_a_1120_);
lean_dec_ref_known(v___x_1119_, 1);
lean_inc_ref(v_body_1115_);
lean_inc_ref(v_post_1035_);
lean_inc_ref(v_pre_1033_);
v___x_1121_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1033_, v_post_1035_, v_body_1115_, v___y_1036_, v___y_1037_, v___y_1038_);
if (lean_obj_tag(v___x_1121_) == 0)
{
lean_object* v_a_1122_; size_t v___x_1123_; size_t v___x_1124_; uint8_t v___x_1125_; 
v_a_1122_ = lean_ctor_get(v___x_1121_, 0);
lean_inc(v_a_1122_);
lean_dec_ref_known(v___x_1121_, 1);
v___x_1123_ = lean_ptr_addr(v_type_1113_);
v___x_1124_ = lean_ptr_addr(v_a_1118_);
v___x_1125_ = lean_usize_dec_eq(v___x_1123_, v___x_1124_);
if (v___x_1125_ == 0)
{
lean_object* v___x_1126_; lean_object* v___x_1127_; 
lean_inc(v_declName_1112_);
lean_dec_ref_known(v___y_1067_, 4);
v___x_1126_ = l_Lean_Expr_letE___override(v_declName_1112_, v_a_1118_, v_a_1120_, v_a_1122_, v_nondep_1116_);
v___x_1127_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___x_1126_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1127_;
}
else
{
size_t v___x_1128_; size_t v___x_1129_; uint8_t v___x_1130_; 
v___x_1128_ = lean_ptr_addr(v_value_1114_);
v___x_1129_ = lean_ptr_addr(v_a_1120_);
v___x_1130_ = lean_usize_dec_eq(v___x_1128_, v___x_1129_);
if (v___x_1130_ == 0)
{
lean_object* v___x_1131_; lean_object* v___x_1132_; 
lean_inc(v_declName_1112_);
lean_dec_ref_known(v___y_1067_, 4);
v___x_1131_ = l_Lean_Expr_letE___override(v_declName_1112_, v_a_1118_, v_a_1120_, v_a_1122_, v_nondep_1116_);
v___x_1132_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___x_1131_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1132_;
}
else
{
size_t v___x_1133_; size_t v___x_1134_; uint8_t v___x_1135_; 
v___x_1133_ = lean_ptr_addr(v_body_1115_);
v___x_1134_ = lean_ptr_addr(v_a_1122_);
v___x_1135_ = lean_usize_dec_eq(v___x_1133_, v___x_1134_);
if (v___x_1135_ == 0)
{
lean_object* v___x_1136_; lean_object* v___x_1137_; 
lean_inc(v_declName_1112_);
lean_dec_ref_known(v___y_1067_, 4);
v___x_1136_ = l_Lean_Expr_letE___override(v_declName_1112_, v_a_1118_, v_a_1120_, v_a_1122_, v_nondep_1116_);
v___x_1137_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___x_1136_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1137_;
}
else
{
lean_object* v___x_1138_; 
lean_dec(v_a_1122_);
lean_dec(v_a_1120_);
lean_dec(v_a_1118_);
v___x_1138_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___y_1067_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1138_;
}
}
}
}
else
{
lean_dec(v_a_1120_);
lean_dec(v_a_1118_);
lean_dec_ref_known(v___y_1067_, 4);
lean_dec_ref(v_post_1035_);
lean_dec_ref(v_pre_1033_);
return v___x_1121_;
}
}
else
{
lean_dec(v_a_1118_);
lean_dec_ref_known(v___y_1067_, 4);
lean_dec_ref(v_post_1035_);
lean_dec_ref(v_pre_1033_);
return v___x_1119_;
}
}
else
{
lean_dec_ref_known(v___y_1067_, 4);
lean_dec_ref(v_post_1035_);
lean_dec_ref(v_pre_1033_);
return v___x_1117_;
}
}
case 5:
{
lean_object* v___x_1139_; uint8_t v___x_1140_; 
v___x_1139_ = l_Lean_Expr_getAppFn(v___y_1067_);
v___x_1140_ = l_Lean_Expr_isApp(v___y_1067_);
if (v___x_1140_ == 0)
{
lean_object* v___x_1141_; 
v___x_1141_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___y_1047_ = v___y_1067_;
v_f_1048_ = v___x_1139_;
v_args_1049_ = v___x_1141_;
goto v___jp_1046_;
}
else
{
lean_object* v___x_1142_; lean_object* v___x_1143_; 
v___x_1142_ = l_Lean_Expr_getAppNumArgs(v___y_1067_);
v___x_1143_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1142_, v___y_1067_);
lean_dec(v___x_1142_);
v___y_1047_ = v___y_1067_;
v_f_1048_ = v___x_1139_;
v_args_1049_ = v___x_1143_;
goto v___jp_1046_;
}
}
case 10:
{
lean_object* v_data_1144_; lean_object* v_expr_1145_; lean_object* v___x_1146_; 
v_data_1144_ = lean_ctor_get(v___y_1067_, 0);
v_expr_1145_ = lean_ctor_get(v___y_1067_, 1);
lean_inc_ref(v_expr_1145_);
lean_inc_ref(v_post_1035_);
lean_inc_ref(v_pre_1033_);
v___x_1146_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1033_, v_post_1035_, v_expr_1145_, v___y_1036_, v___y_1037_, v___y_1038_);
if (lean_obj_tag(v___x_1146_) == 0)
{
lean_object* v_a_1147_; size_t v___x_1148_; size_t v___x_1149_; uint8_t v___x_1150_; 
v_a_1147_ = lean_ctor_get(v___x_1146_, 0);
lean_inc(v_a_1147_);
lean_dec_ref_known(v___x_1146_, 1);
v___x_1148_ = lean_ptr_addr(v_expr_1145_);
v___x_1149_ = lean_ptr_addr(v_a_1147_);
v___x_1150_ = lean_usize_dec_eq(v___x_1148_, v___x_1149_);
if (v___x_1150_ == 0)
{
lean_object* v___x_1151_; lean_object* v___x_1152_; 
lean_inc(v_data_1144_);
lean_dec_ref_known(v___y_1067_, 2);
v___x_1151_ = l_Lean_Expr_mdata___override(v_data_1144_, v_a_1147_);
v___x_1152_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___x_1151_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1152_;
}
else
{
lean_object* v___x_1153_; 
lean_dec(v_a_1147_);
v___x_1153_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___y_1067_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1153_;
}
}
else
{
lean_dec_ref_known(v___y_1067_, 2);
lean_dec_ref(v_post_1035_);
lean_dec_ref(v_pre_1033_);
return v___x_1146_;
}
}
case 11:
{
lean_object* v_typeName_1154_; lean_object* v_idx_1155_; lean_object* v_struct_1156_; lean_object* v___x_1157_; 
v_typeName_1154_ = lean_ctor_get(v___y_1067_, 0);
v_idx_1155_ = lean_ctor_get(v___y_1067_, 1);
v_struct_1156_ = lean_ctor_get(v___y_1067_, 2);
lean_inc_ref(v_struct_1156_);
lean_inc_ref(v_post_1035_);
lean_inc_ref(v_pre_1033_);
v___x_1157_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1033_, v_post_1035_, v_struct_1156_, v___y_1036_, v___y_1037_, v___y_1038_);
if (lean_obj_tag(v___x_1157_) == 0)
{
lean_object* v_a_1158_; size_t v___x_1159_; size_t v___x_1160_; uint8_t v___x_1161_; 
v_a_1158_ = lean_ctor_get(v___x_1157_, 0);
lean_inc(v_a_1158_);
lean_dec_ref_known(v___x_1157_, 1);
v___x_1159_ = lean_ptr_addr(v_struct_1156_);
v___x_1160_ = lean_ptr_addr(v_a_1158_);
v___x_1161_ = lean_usize_dec_eq(v___x_1159_, v___x_1160_);
if (v___x_1161_ == 0)
{
lean_object* v___x_1162_; lean_object* v___x_1163_; 
lean_inc(v_idx_1155_);
lean_inc(v_typeName_1154_);
lean_dec_ref_known(v___y_1067_, 3);
v___x_1162_ = l_Lean_Expr_proj___override(v_typeName_1154_, v_idx_1155_, v_a_1158_);
v___x_1163_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___x_1162_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1163_;
}
else
{
lean_object* v___x_1164_; 
lean_dec(v_a_1158_);
v___x_1164_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___y_1067_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1164_;
}
}
else
{
lean_dec_ref_known(v___y_1067_, 3);
lean_dec_ref(v_post_1035_);
lean_dec_ref(v_pre_1033_);
return v___x_1157_;
}
}
default: 
{
lean_object* v___x_1165_; 
v___x_1165_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1033_, v_post_1035_, v___y_1067_, v___y_1036_, v___y_1037_, v___y_1038_);
return v___x_1165_;
}
}
}
}
}
else
{
lean_object* v_a_1177_; lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1184_; 
lean_dec_ref(v_post_1035_);
lean_dec_ref(v_e_1034_);
lean_dec_ref(v_pre_1033_);
v_a_1177_ = lean_ctor_get(v___x_1041_, 0);
v_isSharedCheck_1184_ = !lean_is_exclusive(v___x_1041_);
if (v_isSharedCheck_1184_ == 0)
{
v___x_1179_ = v___x_1041_;
v_isShared_1180_ = v_isSharedCheck_1184_;
goto v_resetjp_1178_;
}
else
{
lean_inc(v_a_1177_);
lean_dec(v___x_1041_);
v___x_1179_ = lean_box(0);
v_isShared_1180_ = v_isSharedCheck_1184_;
goto v_resetjp_1178_;
}
v_resetjp_1178_:
{
lean_object* v___x_1182_; 
if (v_isShared_1180_ == 0)
{
v___x_1182_ = v___x_1179_;
goto v_reusejp_1181_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v_a_1177_);
v___x_1182_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1181_;
}
v_reusejp_1181_:
{
return v___x_1182_;
}
}
}
}
else
{
lean_object* v_a_1185_; lean_object* v___x_1187_; uint8_t v_isShared_1188_; uint8_t v_isSharedCheck_1192_; 
lean_dec_ref(v_post_1035_);
lean_dec_ref(v_e_1034_);
lean_dec_ref(v_pre_1033_);
v_a_1185_ = lean_ctor_get(v___x_1040_, 0);
v_isSharedCheck_1192_ = !lean_is_exclusive(v___x_1040_);
if (v_isSharedCheck_1192_ == 0)
{
v___x_1187_ = v___x_1040_;
v_isShared_1188_ = v_isSharedCheck_1192_;
goto v_resetjp_1186_;
}
else
{
lean_inc(v_a_1185_);
lean_dec(v___x_1040_);
v___x_1187_ = lean_box(0);
v_isShared_1188_ = v_isSharedCheck_1192_;
goto v_resetjp_1186_;
}
v_resetjp_1186_:
{
lean_object* v___x_1190_; 
if (v_isShared_1188_ == 0)
{
v___x_1190_ = v___x_1187_;
goto v_reusejp_1189_;
}
else
{
lean_object* v_reuseFailAlloc_1191_; 
v_reuseFailAlloc_1191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1191_, 0, v_a_1185_);
v___x_1190_ = v_reuseFailAlloc_1191_;
goto v_reusejp_1189_;
}
v_reusejp_1189_:
{
return v___x_1190_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___boxed(lean_object* v___x_1193_, lean_object* v_pre_1194_, lean_object* v_e_1195_, lean_object* v_post_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_){
_start:
{
lean_object* v_res_1201_; 
v_res_1201_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1(v___x_1193_, v_pre_1194_, v_e_1195_, v_post_1196_, v___y_1197_, v___y_1198_, v___y_1199_);
lean_dec(v___y_1199_);
lean_dec_ref(v___y_1198_);
lean_dec(v___y_1197_);
return v_res_1201_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(lean_object* v_pre_1202_, lean_object* v_post_1203_, lean_object* v_e_1204_, lean_object* v_a_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_){
_start:
{
lean_object* v___x_1209_; lean_object* v___x_1210_; 
lean_inc(v_a_1205_);
v___x_1209_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1209_, 0, lean_box(0));
lean_closure_set(v___x_1209_, 1, lean_box(0));
lean_closure_set(v___x_1209_, 2, v_a_1205_);
v___x_1210_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0(lean_box(0), v___x_1209_, v___y_1206_, v___y_1207_);
if (lean_obj_tag(v___x_1210_) == 0)
{
lean_object* v_a_1211_; lean_object* v___x_1213_; uint8_t v_isShared_1214_; uint8_t v_isSharedCheck_1242_; 
v_a_1211_ = lean_ctor_get(v___x_1210_, 0);
v_isSharedCheck_1242_ = !lean_is_exclusive(v___x_1210_);
if (v_isSharedCheck_1242_ == 0)
{
v___x_1213_ = v___x_1210_;
v_isShared_1214_ = v_isSharedCheck_1242_;
goto v_resetjp_1212_;
}
else
{
lean_inc(v_a_1211_);
lean_dec(v___x_1210_);
v___x_1213_ = lean_box(0);
v_isShared_1214_ = v_isSharedCheck_1242_;
goto v_resetjp_1212_;
}
v_resetjp_1212_:
{
lean_object* v___x_1215_; 
v___x_1215_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg(v_a_1211_, v_e_1204_);
lean_dec(v_a_1211_);
if (lean_obj_tag(v___x_1215_) == 0)
{
lean_object* v___x_1216_; lean_object* v___f_1217_; lean_object* v___x_1218_; 
lean_del_object(v___x_1213_);
v___x_1216_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___closed__0));
lean_inc_ref(v_e_1204_);
v___f_1217_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___boxed), 8, 4);
lean_closure_set(v___f_1217_, 0, v___x_1216_);
lean_closure_set(v___f_1217_, 1, v_pre_1202_);
lean_closure_set(v___f_1217_, 2, v_e_1204_);
lean_closure_set(v___f_1217_, 3, v_post_1203_);
v___x_1218_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___redArg(v___f_1217_, v_a_1205_, v___y_1206_, v___y_1207_);
if (lean_obj_tag(v___x_1218_) == 0)
{
lean_object* v_a_1219_; lean_object* v___f_1220_; lean_object* v___x_1221_; 
v_a_1219_ = lean_ctor_get(v___x_1218_, 0);
lean_inc_n(v_a_1219_, 2);
lean_dec_ref_known(v___x_1218_, 1);
lean_inc(v_a_1205_);
v___f_1220_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_1220_, 0, v_a_1205_);
lean_closure_set(v___f_1220_, 1, v_e_1204_);
lean_closure_set(v___f_1220_, 2, v_a_1219_);
v___x_1221_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0(lean_box(0), v___f_1220_, v___y_1206_, v___y_1207_);
if (lean_obj_tag(v___x_1221_) == 0)
{
lean_object* v___x_1223_; uint8_t v_isShared_1224_; uint8_t v_isSharedCheck_1228_; 
v_isSharedCheck_1228_ = !lean_is_exclusive(v___x_1221_);
if (v_isSharedCheck_1228_ == 0)
{
lean_object* v_unused_1229_; 
v_unused_1229_ = lean_ctor_get(v___x_1221_, 0);
lean_dec(v_unused_1229_);
v___x_1223_ = v___x_1221_;
v_isShared_1224_ = v_isSharedCheck_1228_;
goto v_resetjp_1222_;
}
else
{
lean_dec(v___x_1221_);
v___x_1223_ = lean_box(0);
v_isShared_1224_ = v_isSharedCheck_1228_;
goto v_resetjp_1222_;
}
v_resetjp_1222_:
{
lean_object* v___x_1226_; 
if (v_isShared_1224_ == 0)
{
lean_ctor_set(v___x_1223_, 0, v_a_1219_);
v___x_1226_ = v___x_1223_;
goto v_reusejp_1225_;
}
else
{
lean_object* v_reuseFailAlloc_1227_; 
v_reuseFailAlloc_1227_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1227_, 0, v_a_1219_);
v___x_1226_ = v_reuseFailAlloc_1227_;
goto v_reusejp_1225_;
}
v_reusejp_1225_:
{
return v___x_1226_;
}
}
}
else
{
lean_object* v_a_1230_; lean_object* v___x_1232_; uint8_t v_isShared_1233_; uint8_t v_isSharedCheck_1237_; 
lean_dec(v_a_1219_);
v_a_1230_ = lean_ctor_get(v___x_1221_, 0);
v_isSharedCheck_1237_ = !lean_is_exclusive(v___x_1221_);
if (v_isSharedCheck_1237_ == 0)
{
v___x_1232_ = v___x_1221_;
v_isShared_1233_ = v_isSharedCheck_1237_;
goto v_resetjp_1231_;
}
else
{
lean_inc(v_a_1230_);
lean_dec(v___x_1221_);
v___x_1232_ = lean_box(0);
v_isShared_1233_ = v_isSharedCheck_1237_;
goto v_resetjp_1231_;
}
v_resetjp_1231_:
{
lean_object* v___x_1235_; 
if (v_isShared_1233_ == 0)
{
v___x_1235_ = v___x_1232_;
goto v_reusejp_1234_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v_a_1230_);
v___x_1235_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1234_;
}
v_reusejp_1234_:
{
return v___x_1235_;
}
}
}
}
else
{
lean_dec_ref(v_e_1204_);
return v___x_1218_;
}
}
else
{
lean_object* v_val_1238_; lean_object* v___x_1240_; 
lean_dec_ref(v_e_1204_);
lean_dec_ref(v_post_1203_);
lean_dec_ref(v_pre_1202_);
v_val_1238_ = lean_ctor_get(v___x_1215_, 0);
lean_inc(v_val_1238_);
lean_dec_ref_known(v___x_1215_, 1);
if (v_isShared_1214_ == 0)
{
lean_ctor_set(v___x_1213_, 0, v_val_1238_);
v___x_1240_ = v___x_1213_;
goto v_reusejp_1239_;
}
else
{
lean_object* v_reuseFailAlloc_1241_; 
v_reuseFailAlloc_1241_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1241_, 0, v_val_1238_);
v___x_1240_ = v_reuseFailAlloc_1241_;
goto v_reusejp_1239_;
}
v_reusejp_1239_:
{
return v___x_1240_;
}
}
}
}
else
{
lean_object* v_a_1243_; lean_object* v___x_1245_; uint8_t v_isShared_1246_; uint8_t v_isSharedCheck_1250_; 
lean_dec_ref(v_e_1204_);
lean_dec_ref(v_post_1203_);
lean_dec_ref(v_pre_1202_);
v_a_1243_ = lean_ctor_get(v___x_1210_, 0);
v_isSharedCheck_1250_ = !lean_is_exclusive(v___x_1210_);
if (v_isSharedCheck_1250_ == 0)
{
v___x_1245_ = v___x_1210_;
v_isShared_1246_ = v_isSharedCheck_1250_;
goto v_resetjp_1244_;
}
else
{
lean_inc(v_a_1243_);
lean_dec(v___x_1210_);
v___x_1245_ = lean_box(0);
v_isShared_1246_ = v_isSharedCheck_1250_;
goto v_resetjp_1244_;
}
v_resetjp_1244_:
{
lean_object* v___x_1248_; 
if (v_isShared_1246_ == 0)
{
v___x_1248_ = v___x_1245_;
goto v_reusejp_1247_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v_a_1243_);
v___x_1248_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1247_;
}
v_reusejp_1247_:
{
return v___x_1248_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(lean_object* v_pre_1251_, lean_object* v_post_1252_, lean_object* v_e_1253_, lean_object* v_a_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_){
_start:
{
lean_object* v___x_1258_; 
lean_inc_ref(v_post_1252_);
lean_inc(v___y_1256_);
lean_inc_ref(v___y_1255_);
lean_inc_ref(v_e_1253_);
v___x_1258_ = lean_apply_4(v_post_1252_, v_e_1253_, v___y_1255_, v___y_1256_, lean_box(0));
if (lean_obj_tag(v___x_1258_) == 0)
{
lean_object* v_a_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1277_; 
v_a_1259_ = lean_ctor_get(v___x_1258_, 0);
v_isSharedCheck_1277_ = !lean_is_exclusive(v___x_1258_);
if (v_isSharedCheck_1277_ == 0)
{
v___x_1261_ = v___x_1258_;
v_isShared_1262_ = v_isSharedCheck_1277_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_a_1259_);
lean_dec(v___x_1258_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1277_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
switch(lean_obj_tag(v_a_1259_))
{
case 0:
{
lean_object* v_e_1263_; lean_object* v___x_1265_; 
lean_dec_ref(v_e_1253_);
lean_dec_ref(v_post_1252_);
lean_dec_ref(v_pre_1251_);
v_e_1263_ = lean_ctor_get(v_a_1259_, 0);
lean_inc_ref(v_e_1263_);
lean_dec_ref_known(v_a_1259_, 1);
if (v_isShared_1262_ == 0)
{
lean_ctor_set(v___x_1261_, 0, v_e_1263_);
v___x_1265_ = v___x_1261_;
goto v_reusejp_1264_;
}
else
{
lean_object* v_reuseFailAlloc_1266_; 
v_reuseFailAlloc_1266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1266_, 0, v_e_1263_);
v___x_1265_ = v_reuseFailAlloc_1266_;
goto v_reusejp_1264_;
}
v_reusejp_1264_:
{
return v___x_1265_;
}
}
case 1:
{
lean_object* v_e_1267_; lean_object* v___x_1268_; 
lean_del_object(v___x_1261_);
lean_dec_ref(v_e_1253_);
v_e_1267_ = lean_ctor_get(v_a_1259_, 0);
lean_inc_ref(v_e_1267_);
lean_dec_ref_known(v_a_1259_, 1);
v___x_1268_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1251_, v_post_1252_, v_e_1267_, v_a_1254_, v___y_1255_, v___y_1256_);
return v___x_1268_;
}
default: 
{
lean_object* v_e_x3f_1269_; 
lean_dec_ref(v_post_1252_);
lean_dec_ref(v_pre_1251_);
v_e_x3f_1269_ = lean_ctor_get(v_a_1259_, 0);
lean_inc(v_e_x3f_1269_);
lean_dec_ref_known(v_a_1259_, 1);
if (lean_obj_tag(v_e_x3f_1269_) == 0)
{
lean_object* v___x_1271_; 
if (v_isShared_1262_ == 0)
{
lean_ctor_set(v___x_1261_, 0, v_e_1253_);
v___x_1271_ = v___x_1261_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1272_; 
v_reuseFailAlloc_1272_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1272_, 0, v_e_1253_);
v___x_1271_ = v_reuseFailAlloc_1272_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
return v___x_1271_;
}
}
else
{
lean_object* v_val_1273_; lean_object* v___x_1275_; 
lean_dec_ref(v_e_1253_);
v_val_1273_ = lean_ctor_get(v_e_x3f_1269_, 0);
lean_inc(v_val_1273_);
lean_dec_ref_known(v_e_x3f_1269_, 1);
if (v_isShared_1262_ == 0)
{
lean_ctor_set(v___x_1261_, 0, v_val_1273_);
v___x_1275_ = v___x_1261_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v_val_1273_);
v___x_1275_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
return v___x_1275_;
}
}
}
}
}
}
else
{
lean_object* v_a_1278_; lean_object* v___x_1280_; uint8_t v_isShared_1281_; uint8_t v_isSharedCheck_1285_; 
lean_dec_ref(v_e_1253_);
lean_dec_ref(v_post_1252_);
lean_dec_ref(v_pre_1251_);
v_a_1278_ = lean_ctor_get(v___x_1258_, 0);
v_isSharedCheck_1285_ = !lean_is_exclusive(v___x_1258_);
if (v_isSharedCheck_1285_ == 0)
{
v___x_1280_ = v___x_1258_;
v_isShared_1281_ = v_isSharedCheck_1285_;
goto v_resetjp_1279_;
}
else
{
lean_inc(v_a_1278_);
lean_dec(v___x_1258_);
v___x_1280_ = lean_box(0);
v_isShared_1281_ = v_isSharedCheck_1285_;
goto v_resetjp_1279_;
}
v_resetjp_1279_:
{
lean_object* v___x_1283_; 
if (v_isShared_1281_ == 0)
{
v___x_1283_ = v___x_1280_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v_a_1278_);
v___x_1283_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
return v___x_1283_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2___boxed(lean_object* v_pre_1286_, lean_object* v_post_1287_, lean_object* v_e_1288_, lean_object* v_a_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_){
_start:
{
lean_object* v_res_1293_; 
v_res_1293_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1286_, v_post_1287_, v_e_1288_, v_a_1289_, v___y_1290_, v___y_1291_);
lean_dec(v___y_1291_);
lean_dec_ref(v___y_1290_);
lean_dec(v_a_1289_);
return v_res_1293_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__3___boxed(lean_object* v_pre_1294_, lean_object* v_post_1295_, lean_object* v_sz_1296_, lean_object* v_i_1297_, lean_object* v_bs_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_){
_start:
{
size_t v_sz_boxed_1303_; size_t v_i_boxed_1304_; lean_object* v_res_1305_; 
v_sz_boxed_1303_ = lean_unbox_usize(v_sz_1296_);
lean_dec(v_sz_1296_);
v_i_boxed_1304_ = lean_unbox_usize(v_i_1297_);
lean_dec(v_i_1297_);
v_res_1305_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__3(v_pre_1294_, v_post_1295_, v_sz_boxed_1303_, v_i_boxed_1304_, v_bs_1298_, v___y_1299_, v___y_1300_, v___y_1301_);
lean_dec(v___y_1301_);
lean_dec_ref(v___y_1300_);
lean_dec(v___y_1299_);
return v_res_1305_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___boxed(lean_object* v_pre_1306_, lean_object* v_post_1307_, lean_object* v_e_1308_, lean_object* v_a_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_){
_start:
{
lean_object* v_res_1313_; 
v_res_1313_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1306_, v_post_1307_, v_e_1308_, v_a_1309_, v___y_1310_, v___y_1311_);
lean_dec(v___y_1311_);
lean_dec_ref(v___y_1310_);
lean_dec(v_a_1309_);
return v_res_1313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0(lean_object* v_00_u03b1_1314_, lean_object* v_x_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_){
_start:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; 
v___x_1319_ = lean_apply_1(v_x_1315_, lean_box(0));
v___x_1320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1320_, 0, v___x_1319_);
return v___x_1320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0___boxed(lean_object* v_00_u03b1_1321_, lean_object* v_x_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_){
_start:
{
lean_object* v_res_1326_; 
v_res_1326_ = l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0(v_00_u03b1_1321_, v_x_1322_, v___y_1323_, v___y_1324_);
lean_dec(v___y_1324_);
lean_dec_ref(v___y_1323_);
return v_res_1326_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1327_ = lean_box(0);
v___x_1328_ = lean_unsigned_to_nat(16u);
v___x_1329_ = lean_mk_array(v___x_1328_, v___x_1327_);
return v___x_1329_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; 
v___x_1330_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__0, &l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__0_once, _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__0);
v___x_1331_ = lean_unsigned_to_nat(0u);
v___x_1332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1332_, 0, v___x_1331_);
lean_ctor_set(v___x_1332_, 1, v___x_1330_);
return v___x_1332_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__2(void){
_start:
{
lean_object* v___x_1333_; lean_object* v___x_1334_; 
v___x_1333_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__1, &l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__1_once, _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__1);
v___x_1334_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1334_, 0, lean_box(0));
lean_closure_set(v___x_1334_, 1, lean_box(0));
lean_closure_set(v___x_1334_, 2, v___x_1333_);
return v___x_1334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0(lean_object* v_input_1335_, lean_object* v_pre_1336_, lean_object* v_post_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_){
_start:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v_a_1343_; lean_object* v___x_1344_; 
v___x_1341_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__2, &l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__2_once, _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__2);
v___x_1342_ = l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0(lean_box(0), v___x_1341_, v___y_1338_, v___y_1339_);
v_a_1343_ = lean_ctor_get(v___x_1342_, 0);
lean_inc(v_a_1343_);
lean_dec_ref(v___x_1342_);
v___x_1344_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1336_, v_post_1337_, v_input_1335_, v_a_1343_, v___y_1338_, v___y_1339_);
if (lean_obj_tag(v___x_1344_) == 0)
{
lean_object* v_a_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1354_; 
v_a_1345_ = lean_ctor_get(v___x_1344_, 0);
lean_inc(v_a_1345_);
lean_dec_ref_known(v___x_1344_, 1);
v___x_1346_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1346_, 0, lean_box(0));
lean_closure_set(v___x_1346_, 1, lean_box(0));
lean_closure_set(v___x_1346_, 2, v_a_1343_);
v___x_1347_ = l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0(lean_box(0), v___x_1346_, v___y_1338_, v___y_1339_);
v_isSharedCheck_1354_ = !lean_is_exclusive(v___x_1347_);
if (v_isSharedCheck_1354_ == 0)
{
lean_object* v_unused_1355_; 
v_unused_1355_ = lean_ctor_get(v___x_1347_, 0);
lean_dec(v_unused_1355_);
v___x_1349_ = v___x_1347_;
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
else
{
lean_dec(v___x_1347_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
v_resetjp_1348_:
{
lean_object* v___x_1352_; 
if (v_isShared_1350_ == 0)
{
lean_ctor_set(v___x_1349_, 0, v_a_1345_);
v___x_1352_ = v___x_1349_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v_a_1345_);
v___x_1352_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
return v___x_1352_;
}
}
}
else
{
lean_dec(v_a_1343_);
return v___x_1344_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___boxed(lean_object* v_input_1356_, lean_object* v_pre_1357_, lean_object* v_post_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_){
_start:
{
lean_object* v_res_1362_; 
v_res_1362_ = l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0(v_input_1356_, v_pre_1357_, v_post_1358_, v___y_1359_, v___y_1360_);
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
return v_res_1362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta(lean_object* v_e_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_){
_start:
{
lean_object* v___f_1369_; lean_object* v___f_1370_; lean_object* v___x_1371_; 
v___f_1369_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__0));
v___f_1370_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__1));
v___x_1371_ = l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0(v_e_1365_, v___f_1369_, v___f_1370_, v_a_1366_, v_a_1367_);
return v___x_1371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___boxed(lean_object* v_e_1372_, lean_object* v_a_1373_, lean_object* v_a_1374_, lean_object* v_a_1375_){
_start:
{
lean_object* v_res_1376_; 
v_res_1376_ = l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta(v_e_1372_, v_a_1373_, v_a_1374_);
lean_dec(v_a_1374_);
lean_dec_ref(v_a_1373_);
return v_res_1376_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1377_, lean_object* v_m_1378_, lean_object* v_a_1379_){
_start:
{
lean_object* v___x_1380_; 
v___x_1380_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg(v_m_1378_, v_a_1379_);
return v___x_1380_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1381_, lean_object* v_m_1382_, lean_object* v_a_1383_){
_start:
{
lean_object* v_res_1384_; 
v_res_1384_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1(v_00_u03b2_1381_, v_m_1382_, v_a_1383_);
lean_dec_ref(v_a_1383_);
lean_dec_ref(v_m_1382_);
return v_res_1384_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6(lean_object* v_00_u03b1_1385_, lean_object* v_ref_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_){
_start:
{
lean_object* v___x_1390_; 
v___x_1390_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_1386_);
return v___x_1390_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1391_, lean_object* v_ref_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_){
_start:
{
lean_object* v_res_1396_; 
v_res_1396_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6(v_00_u03b1_1391_, v_ref_1392_, v___y_1393_, v___y_1394_);
lean_dec(v___y_1394_);
lean_dec_ref(v___y_1393_);
return v_res_1396_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7(lean_object* v_00_u03b1_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_){
_start:
{
lean_object* v___x_1401_; 
v___x_1401_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg();
return v___x_1401_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___boxed(lean_object* v_00_u03b1_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_){
_start:
{
lean_object* v_res_1406_; 
v_res_1406_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7(v_00_u03b1_1402_, v___y_1403_, v___y_1404_);
lean_dec(v___y_1404_);
lean_dec_ref(v___y_1403_);
return v_res_1406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_1407_, lean_object* v_x_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_){
_start:
{
lean_object* v___x_1413_; 
v___x_1413_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___redArg(v_x_1408_, v___y_1409_, v___y_1410_, v___y_1411_);
return v___x_1413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_1414_, lean_object* v_x_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_){
_start:
{
lean_object* v_res_1420_; 
v_res_1420_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4(v_00_u03b1_1414_, v_x_1415_, v___y_1416_, v___y_1417_, v___y_1418_);
lean_dec(v___y_1418_);
lean_dec_ref(v___y_1417_);
lean_dec(v___y_1416_);
return v_res_1420_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5(lean_object* v_00_u03b2_1421_, lean_object* v_m_1422_, lean_object* v_a_1423_, lean_object* v_b_1424_){
_start:
{
lean_object* v___x_1425_; 
v___x_1425_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5___redArg(v_m_1422_, v_a_1423_, v_b_1424_);
return v___x_1425_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1426_, lean_object* v_a_1427_, lean_object* v_x_1428_){
_start:
{
lean_object* v___x_1429_; 
v___x_1429_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1427_, v_x_1428_);
return v___x_1429_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1430_, lean_object* v_a_1431_, lean_object* v_x_1432_){
_start:
{
lean_object* v_res_1433_; 
v_res_1433_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_1430_, v_a_1431_, v_x_1432_);
lean_dec(v_x_1432_);
lean_dec_ref(v_a_1431_);
return v_res_1433_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9(lean_object* v_00_u03b2_1434_, lean_object* v_a_1435_, lean_object* v_x_1436_){
_start:
{
uint8_t v___x_1437_; 
v___x_1437_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg(v_a_1435_, v_x_1436_);
return v___x_1437_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___boxed(lean_object* v_00_u03b2_1438_, lean_object* v_a_1439_, lean_object* v_x_1440_){
_start:
{
uint8_t v_res_1441_; lean_object* v_r_1442_; 
v_res_1441_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9(v_00_u03b2_1438_, v_a_1439_, v_x_1440_);
lean_dec(v_x_1440_);
lean_dec_ref(v_a_1439_);
v_r_1442_ = lean_box(v_res_1441_);
return v_r_1442_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10(lean_object* v_00_u03b2_1443_, lean_object* v_data_1444_){
_start:
{
lean_object* v___x_1445_; 
v___x_1445_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10___redArg(v_data_1444_);
return v___x_1445_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11(lean_object* v_00_u03b2_1446_, lean_object* v_a_1447_, lean_object* v_b_1448_, lean_object* v_x_1449_){
_start:
{
lean_object* v___x_1450_; 
v___x_1450_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11___redArg(v_a_1447_, v_b_1448_, v_x_1449_);
return v___x_1450_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object* v_00_u03b2_1451_, lean_object* v_i_1452_, lean_object* v_source_1453_, lean_object* v_target_1454_){
_start:
{
lean_object* v___x_1455_; 
v___x_1455_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v_i_1452_, v_source_1453_, v_target_1454_);
return v___x_1455_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object* v_00_u03b2_1456_, lean_object* v_x_1457_, lean_object* v_x_1458_){
_start:
{
lean_object* v___x_1459_; 
v___x_1459_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_x_1457_, v_x_1458_);
return v___x_1459_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg(lean_object* v_declName_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v___x_1463_; lean_object* v_env_1464_; uint8_t v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; 
v___x_1463_ = lean_st_ref_get(v___y_1461_);
v_env_1464_ = lean_ctor_get(v___x_1463_, 0);
lean_inc_ref(v_env_1464_);
lean_dec(v___x_1463_);
v___x_1465_ = l_Lean_isRecCore(v_env_1464_, v_declName_1460_);
lean_dec_ref(v_env_1464_);
v___x_1466_ = lean_box(v___x_1465_);
v___x_1467_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1466_);
return v___x_1467_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg___boxed(lean_object* v_declName_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_){
_start:
{
lean_object* v_res_1471_; 
v_res_1471_ = l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg(v_declName_1468_, v___y_1469_);
lean_dec(v___y_1469_);
lean_dec(v_declName_1468_);
return v_res_1471_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2(lean_object* v_declName_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_){
_start:
{
lean_object* v___x_1478_; 
v___x_1478_ = l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg(v_declName_1472_, v___y_1476_);
return v___x_1478_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___boxed(lean_object* v_declName_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_){
_start:
{
lean_object* v_res_1485_; 
v_res_1485_ = l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2(v_declName_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_);
lean_dec(v___y_1483_);
lean_dec_ref(v___y_1482_);
lean_dec(v___y_1481_);
lean_dec_ref(v___y_1480_);
lean_dec(v_declName_1479_);
return v_res_1485_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg(lean_object* v_declName_1486_, lean_object* v___y_1487_){
_start:
{
lean_object* v___x_1489_; lean_object* v_env_1490_; uint8_t v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; 
v___x_1489_ = lean_st_ref_get(v___y_1487_);
v_env_1490_ = lean_ctor_get(v___x_1489_, 0);
lean_inc_ref(v_env_1490_);
lean_dec(v___x_1489_);
v___x_1491_ = l_Lean_getReducibilityStatusCore(v_env_1490_, v_declName_1486_);
lean_dec_ref(v_env_1490_);
v___x_1492_ = lean_box(v___x_1491_);
v___x_1493_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1493_, 0, v___x_1492_);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg___boxed(lean_object* v_declName_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_){
_start:
{
lean_object* v_res_1497_; 
v_res_1497_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg(v_declName_1494_, v___y_1495_);
lean_dec(v___y_1495_);
return v_res_1497_;
}
}
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0(lean_object* v_declName_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_){
_start:
{
lean_object* v___x_1504_; lean_object* v_a_1505_; lean_object* v___x_1507_; uint8_t v_isShared_1508_; uint8_t v_isSharedCheck_1520_; 
v___x_1504_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg(v_declName_1498_, v___y_1502_);
v_a_1505_ = lean_ctor_get(v___x_1504_, 0);
v_isSharedCheck_1520_ = !lean_is_exclusive(v___x_1504_);
if (v_isSharedCheck_1520_ == 0)
{
v___x_1507_ = v___x_1504_;
v_isShared_1508_ = v_isSharedCheck_1520_;
goto v_resetjp_1506_;
}
else
{
lean_inc(v_a_1505_);
lean_dec(v___x_1504_);
v___x_1507_ = lean_box(0);
v_isShared_1508_ = v_isSharedCheck_1520_;
goto v_resetjp_1506_;
}
v_resetjp_1506_:
{
uint8_t v___x_1509_; 
v___x_1509_ = lean_unbox(v_a_1505_);
lean_dec(v_a_1505_);
if (v___x_1509_ == 0)
{
uint8_t v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1513_; 
v___x_1510_ = 1;
v___x_1511_ = lean_box(v___x_1510_);
if (v_isShared_1508_ == 0)
{
lean_ctor_set(v___x_1507_, 0, v___x_1511_);
v___x_1513_ = v___x_1507_;
goto v_reusejp_1512_;
}
else
{
lean_object* v_reuseFailAlloc_1514_; 
v_reuseFailAlloc_1514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1514_, 0, v___x_1511_);
v___x_1513_ = v_reuseFailAlloc_1514_;
goto v_reusejp_1512_;
}
v_reusejp_1512_:
{
return v___x_1513_;
}
}
else
{
uint8_t v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1518_; 
v___x_1515_ = 0;
v___x_1516_ = lean_box(v___x_1515_);
if (v_isShared_1508_ == 0)
{
lean_ctor_set(v___x_1507_, 0, v___x_1516_);
v___x_1518_ = v___x_1507_;
goto v_reusejp_1517_;
}
else
{
lean_object* v_reuseFailAlloc_1519_; 
v_reuseFailAlloc_1519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1519_, 0, v___x_1516_);
v___x_1518_ = v_reuseFailAlloc_1519_;
goto v_reusejp_1517_;
}
v_reusejp_1517_:
{
return v___x_1518_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0___boxed(lean_object* v_declName_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_){
_start:
{
lean_object* v_res_1527_; 
v_res_1527_ = l_Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0(v_declName_1521_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_);
lean_dec(v___y_1525_);
lean_dec_ref(v___y_1524_);
lean_dec(v___y_1523_);
lean_dec_ref(v___y_1522_);
return v_res_1527_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg(lean_object* v_a_1528_, lean_object* v_b_1529_){
_start:
{
lean_object* v_array_1531_; lean_object* v_start_1532_; lean_object* v_stop_1533_; lean_object* v___x_1535_; uint8_t v_isShared_1536_; uint8_t v_isSharedCheck_1550_; 
v_array_1531_ = lean_ctor_get(v_a_1528_, 0);
v_start_1532_ = lean_ctor_get(v_a_1528_, 1);
v_stop_1533_ = lean_ctor_get(v_a_1528_, 2);
v_isSharedCheck_1550_ = !lean_is_exclusive(v_a_1528_);
if (v_isSharedCheck_1550_ == 0)
{
v___x_1535_ = v_a_1528_;
v_isShared_1536_ = v_isSharedCheck_1550_;
goto v_resetjp_1534_;
}
else
{
lean_inc(v_stop_1533_);
lean_inc(v_start_1532_);
lean_inc(v_array_1531_);
lean_dec(v_a_1528_);
v___x_1535_ = lean_box(0);
v_isShared_1536_ = v_isSharedCheck_1550_;
goto v_resetjp_1534_;
}
v_resetjp_1534_:
{
uint8_t v___x_1537_; 
v___x_1537_ = lean_nat_dec_lt(v_start_1532_, v_stop_1533_);
if (v___x_1537_ == 0)
{
lean_object* v___x_1538_; 
lean_del_object(v___x_1535_);
lean_dec(v_stop_1533_);
lean_dec(v_start_1532_);
lean_dec_ref(v_array_1531_);
v___x_1538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1538_, 0, v_b_1529_);
return v___x_1538_;
}
else
{
lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1543_; 
v___x_1539_ = lean_box(0);
v___x_1540_ = lean_unsigned_to_nat(1u);
v___x_1541_ = lean_nat_add(v_start_1532_, v___x_1540_);
lean_inc_ref(v_array_1531_);
if (v_isShared_1536_ == 0)
{
lean_ctor_set(v___x_1535_, 1, v___x_1541_);
v___x_1543_ = v___x_1535_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v_array_1531_);
lean_ctor_set(v_reuseFailAlloc_1549_, 1, v___x_1541_);
lean_ctor_set(v_reuseFailAlloc_1549_, 2, v_stop_1533_);
v___x_1543_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
lean_object* v___x_1544_; uint8_t v___x_1545_; 
v___x_1544_ = lean_array_fget(v_array_1531_, v_start_1532_);
lean_dec(v_start_1532_);
lean_dec_ref(v_array_1531_);
v___x_1545_ = l_Lean_Expr_hasExprMVar(v___x_1544_);
lean_dec(v___x_1544_);
if (v___x_1545_ == 0)
{
v_a_1528_ = v___x_1543_;
v_b_1529_ = v___x_1539_;
goto _start;
}
else
{
lean_object* v___x_1547_; 
v___x_1547_ = l_Lean_Meta_throwIsDefEqStuck___redArg();
if (lean_obj_tag(v___x_1547_) == 0)
{
lean_dec_ref_known(v___x_1547_, 1);
v_a_1528_ = v___x_1543_;
v_b_1529_ = v___x_1539_;
goto _start;
}
else
{
lean_dec_ref(v___x_1543_);
return v___x_1547_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg___boxed(lean_object* v_a_1551_, lean_object* v_b_1552_, lean_object* v___y_1553_){
_start:
{
lean_object* v_res_1554_; 
v_res_1554_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg(v_a_1551_, v_b_1552_);
return v_res_1554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(lean_object* v_e_1561_, uint8_t v_isMatch_1562_, uint8_t v_root_1563_, lean_object* v_a_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_){
_start:
{
lean_object* v___y_1570_; lean_object* v___y_1571_; lean_object* v___y_1575_; lean_object* v___y_1576_; lean_object* v___y_1580_; lean_object* v_b_1581_; lean_object* v___y_1593_; lean_object* v___y_1594_; lean_object* v___y_1595_; lean_object* v___x_1599_; 
v___x_1599_ = l_Lean_Meta_DiscrTree_reduceDT(v_e_1561_, v_root_1563_, v_a_1564_, v_a_1565_, v_a_1566_, v_a_1567_);
if (lean_obj_tag(v___x_1599_) == 0)
{
lean_object* v_a_1600_; lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1773_; 
v_a_1600_ = lean_ctor_get(v___x_1599_, 0);
v_isSharedCheck_1773_ = !lean_is_exclusive(v___x_1599_);
if (v_isSharedCheck_1773_ == 0)
{
v___x_1602_ = v___x_1599_;
v_isShared_1603_ = v_isSharedCheck_1773_;
goto v_resetjp_1601_;
}
else
{
lean_inc(v_a_1600_);
lean_dec(v___x_1599_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1773_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v___y_1605_; lean_object* v___y_1613_; lean_object* v___y_1614_; lean_object* v___y_1615_; lean_object* v___y_1616_; lean_object* v___y_1617_; lean_object* v___y_1618_; lean_object* v___y_1619_; lean_object* v___y_1635_; lean_object* v___y_1636_; lean_object* v___y_1637_; lean_object* v___y_1638_; 
if (v_root_1563_ == 0)
{
lean_object* v___x_1761_; 
lean_inc(v_a_1600_);
v___x_1761_ = l_Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f(v_a_1600_);
if (lean_obj_tag(v___x_1761_) == 1)
{
lean_object* v_val_1762_; lean_object* v___x_1764_; uint8_t v_isShared_1765_; uint8_t v_isSharedCheck_1772_; 
lean_del_object(v___x_1602_);
lean_dec(v_a_1600_);
v_val_1762_ = lean_ctor_get(v___x_1761_, 0);
v_isSharedCheck_1772_ = !lean_is_exclusive(v___x_1761_);
if (v_isSharedCheck_1772_ == 0)
{
v___x_1764_ = v___x_1761_;
v_isShared_1765_ = v_isSharedCheck_1772_;
goto v_resetjp_1763_;
}
else
{
lean_inc(v_val_1762_);
lean_dec(v___x_1761_);
v___x_1764_ = lean_box(0);
v_isShared_1765_ = v_isSharedCheck_1772_;
goto v_resetjp_1763_;
}
v_resetjp_1763_:
{
lean_object* v___x_1767_; 
if (v_isShared_1765_ == 0)
{
lean_ctor_set_tag(v___x_1764_, 2);
v___x_1767_ = v___x_1764_;
goto v_reusejp_1766_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v_val_1762_);
v___x_1767_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1766_;
}
v_reusejp_1766_:
{
lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; 
v___x_1768_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___x_1769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1769_, 0, v___x_1767_);
lean_ctor_set(v___x_1769_, 1, v___x_1768_);
v___x_1770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1770_, 0, v___x_1769_);
return v___x_1770_;
}
}
}
else
{
lean_dec(v___x_1761_);
v___y_1635_ = v_a_1564_;
v___y_1636_ = v_a_1565_;
v___y_1637_ = v_a_1566_;
v___y_1638_ = v_a_1567_;
goto v___jp_1634_;
}
}
else
{
v___y_1635_ = v_a_1564_;
v___y_1636_ = v_a_1565_;
v___y_1637_ = v_a_1566_;
v___y_1638_ = v_a_1567_;
goto v___jp_1634_;
}
v___jp_1604_:
{
lean_object* v___x_1606_; lean_object* v___x_1607_; uint8_t v___x_1608_; 
v___x_1606_ = l_Lean_Expr_getAppNumArgs(v_a_1600_);
lean_inc(v___x_1606_);
v___x_1607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1607_, 0, v___y_1605_);
lean_ctor_set(v___x_1607_, 1, v___x_1606_);
v___x_1608_ = l_Lean_Expr_isApp(v_a_1600_);
if (v___x_1608_ == 0)
{
lean_object* v___x_1609_; 
lean_dec(v___x_1606_);
lean_dec(v_a_1600_);
v___x_1609_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___y_1575_ = v___x_1607_;
v___y_1576_ = v___x_1609_;
goto v___jp_1574_;
}
else
{
lean_object* v___x_1610_; lean_object* v___x_1611_; 
v___x_1610_ = lean_mk_empty_array_with_capacity(v___x_1606_);
lean_dec(v___x_1606_);
v___x_1611_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_a_1600_, v___x_1610_);
lean_dec(v_a_1600_);
v___y_1575_ = v___x_1607_;
v___y_1576_ = v___x_1611_;
goto v___jp_1574_;
}
}
v___jp_1612_:
{
lean_object* v_numDiscrs_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; 
v_numDiscrs_1620_ = lean_ctor_get(v___y_1614_, 1);
lean_inc(v_numDiscrs_1620_);
v___x_1621_ = l_Lean_Meta_Match_MatcherInfo_getFirstDiscrPos(v___y_1614_);
lean_dec_ref(v___y_1614_);
v___x_1622_ = lean_nat_add(v___x_1621_, v_numDiscrs_1620_);
lean_dec(v_numDiscrs_1620_);
v___x_1623_ = l_Array_toSubarray___redArg(v___y_1619_, v___x_1621_, v___x_1622_);
v___x_1624_ = lean_box(0);
v___x_1625_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg(v___x_1623_, v___x_1624_);
if (lean_obj_tag(v___x_1625_) == 0)
{
lean_dec_ref_known(v___x_1625_, 1);
v___y_1605_ = v___y_1616_;
goto v___jp_1604_;
}
else
{
lean_object* v_a_1626_; lean_object* v___x_1628_; uint8_t v_isShared_1629_; uint8_t v_isSharedCheck_1633_; 
lean_dec(v___y_1616_);
lean_dec(v_a_1600_);
v_a_1626_ = lean_ctor_get(v___x_1625_, 0);
v_isSharedCheck_1633_ = !lean_is_exclusive(v___x_1625_);
if (v_isSharedCheck_1633_ == 0)
{
v___x_1628_ = v___x_1625_;
v_isShared_1629_ = v_isSharedCheck_1633_;
goto v_resetjp_1627_;
}
else
{
lean_inc(v_a_1626_);
lean_dec(v___x_1625_);
v___x_1628_ = lean_box(0);
v_isShared_1629_ = v_isSharedCheck_1633_;
goto v_resetjp_1627_;
}
v_resetjp_1627_:
{
lean_object* v___x_1631_; 
if (v_isShared_1629_ == 0)
{
v___x_1631_ = v___x_1628_;
goto v_reusejp_1630_;
}
else
{
lean_object* v_reuseFailAlloc_1632_; 
v_reuseFailAlloc_1632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1632_, 0, v_a_1626_);
v___x_1631_ = v_reuseFailAlloc_1632_;
goto v_reusejp_1630_;
}
v_reusejp_1630_:
{
return v___x_1631_;
}
}
}
}
v___jp_1634_:
{
lean_object* v___x_1639_; 
v___x_1639_ = l_Lean_Expr_getAppFn(v_a_1600_);
switch(lean_obj_tag(v___x_1639_))
{
case 1:
{
lean_object* v_fvarId_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; uint8_t v___x_1643_; 
lean_del_object(v___x_1602_);
v_fvarId_1640_ = lean_ctor_get(v___x_1639_, 0);
lean_inc(v_fvarId_1640_);
lean_dec_ref_known(v___x_1639_, 1);
v___x_1641_ = l_Lean_Expr_getAppNumArgs(v_a_1600_);
lean_inc(v___x_1641_);
v___x_1642_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1642_, 0, v_fvarId_1640_);
lean_ctor_set(v___x_1642_, 1, v___x_1641_);
v___x_1643_ = l_Lean_Expr_isApp(v_a_1600_);
if (v___x_1643_ == 0)
{
lean_object* v___x_1644_; 
lean_dec(v___x_1641_);
lean_dec(v_a_1600_);
v___x_1644_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___y_1570_ = v___x_1642_;
v___y_1571_ = v___x_1644_;
goto v___jp_1569_;
}
else
{
lean_object* v___x_1645_; lean_object* v___x_1646_; 
v___x_1645_ = lean_mk_empty_array_with_capacity(v___x_1641_);
lean_dec(v___x_1641_);
v___x_1646_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_a_1600_, v___x_1645_);
lean_dec(v_a_1600_);
v___y_1570_ = v___x_1642_;
v___y_1571_ = v___x_1646_;
goto v___jp_1569_;
}
}
case 2:
{
lean_dec(v_a_1600_);
if (v_isMatch_1562_ == 0)
{
lean_object* v_mvarId_1647_; lean_object* v___x_1648_; uint8_t v_isDefEqStuckEx_1649_; 
v_mvarId_1647_ = lean_ctor_get(v___x_1639_, 0);
lean_inc(v_mvarId_1647_);
lean_dec_ref_known(v___x_1639_, 1);
v___x_1648_ = l_Lean_Meta_Context_config(v___y_1635_);
v_isDefEqStuckEx_1649_ = lean_ctor_get_uint8(v___x_1648_, 4);
lean_dec_ref(v___x_1648_);
if (v_isDefEqStuckEx_1649_ == 0)
{
lean_object* v___x_1650_; 
lean_del_object(v___x_1602_);
v___x_1650_ = l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(v_mvarId_1647_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_);
if (lean_obj_tag(v___x_1650_) == 0)
{
lean_object* v_a_1651_; lean_object* v___x_1653_; uint8_t v_isShared_1654_; uint8_t v_isSharedCheck_1664_; 
v_a_1651_ = lean_ctor_get(v___x_1650_, 0);
v_isSharedCheck_1664_ = !lean_is_exclusive(v___x_1650_);
if (v_isSharedCheck_1664_ == 0)
{
v___x_1653_ = v___x_1650_;
v_isShared_1654_ = v_isSharedCheck_1664_;
goto v_resetjp_1652_;
}
else
{
lean_inc(v_a_1651_);
lean_dec(v___x_1650_);
v___x_1653_ = lean_box(0);
v_isShared_1654_ = v_isSharedCheck_1664_;
goto v_resetjp_1652_;
}
v_resetjp_1652_:
{
uint8_t v___x_1655_; 
v___x_1655_ = lean_unbox(v_a_1651_);
lean_dec(v_a_1651_);
if (v___x_1655_ == 0)
{
lean_object* v___x_1656_; lean_object* v___x_1658_; 
v___x_1656_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__1));
if (v_isShared_1654_ == 0)
{
lean_ctor_set(v___x_1653_, 0, v___x_1656_);
v___x_1658_ = v___x_1653_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v___x_1656_);
v___x_1658_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
return v___x_1658_;
}
}
else
{
lean_object* v___x_1660_; lean_object* v___x_1662_; 
v___x_1660_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0));
if (v_isShared_1654_ == 0)
{
lean_ctor_set(v___x_1653_, 0, v___x_1660_);
v___x_1662_ = v___x_1653_;
goto v_reusejp_1661_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v___x_1660_);
v___x_1662_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1661_;
}
v_reusejp_1661_:
{
return v___x_1662_;
}
}
}
}
else
{
lean_object* v_a_1665_; lean_object* v___x_1667_; uint8_t v_isShared_1668_; uint8_t v_isSharedCheck_1672_; 
v_a_1665_ = lean_ctor_get(v___x_1650_, 0);
v_isSharedCheck_1672_ = !lean_is_exclusive(v___x_1650_);
if (v_isSharedCheck_1672_ == 0)
{
v___x_1667_ = v___x_1650_;
v_isShared_1668_ = v_isSharedCheck_1672_;
goto v_resetjp_1666_;
}
else
{
lean_inc(v_a_1665_);
lean_dec(v___x_1650_);
v___x_1667_ = lean_box(0);
v_isShared_1668_ = v_isSharedCheck_1672_;
goto v_resetjp_1666_;
}
v_resetjp_1666_:
{
lean_object* v___x_1670_; 
if (v_isShared_1668_ == 0)
{
v___x_1670_ = v___x_1667_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v_a_1665_);
v___x_1670_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1669_;
}
v_reusejp_1669_:
{
return v___x_1670_;
}
}
}
}
else
{
lean_object* v___x_1673_; lean_object* v___x_1675_; 
lean_dec(v_mvarId_1647_);
v___x_1673_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__1));
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 0, v___x_1673_);
v___x_1675_ = v___x_1602_;
goto v_reusejp_1674_;
}
else
{
lean_object* v_reuseFailAlloc_1676_; 
v_reuseFailAlloc_1676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1676_, 0, v___x_1673_);
v___x_1675_ = v_reuseFailAlloc_1676_;
goto v_reusejp_1674_;
}
v_reusejp_1674_:
{
return v___x_1675_;
}
}
}
else
{
lean_object* v___x_1677_; lean_object* v___x_1679_; 
lean_dec_ref_known(v___x_1639_, 1);
v___x_1677_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0));
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 0, v___x_1677_);
v___x_1679_ = v___x_1602_;
goto v_reusejp_1678_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v___x_1677_);
v___x_1679_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1678_;
}
v_reusejp_1678_:
{
return v___x_1679_;
}
}
}
case 4:
{
lean_object* v_declName_1681_; lean_object* v___x_1682_; uint8_t v_isDefEqStuckEx_1683_; 
lean_del_object(v___x_1602_);
v_declName_1681_ = lean_ctor_get(v___x_1639_, 0);
lean_inc(v_declName_1681_);
lean_dec_ref_known(v___x_1639_, 2);
v___x_1682_ = l_Lean_Meta_Context_config(v___y_1635_);
v_isDefEqStuckEx_1683_ = lean_ctor_get_uint8(v___x_1682_, 4);
lean_dec_ref(v___x_1682_);
if (v_isDefEqStuckEx_1683_ == 0)
{
v___y_1605_ = v_declName_1681_;
goto v___jp_1604_;
}
else
{
uint8_t v___x_1684_; 
v___x_1684_ = l_Lean_Expr_hasExprMVar(v_a_1600_);
if (v___x_1684_ == 0)
{
v___y_1605_ = v_declName_1681_;
goto v___jp_1604_;
}
else
{
lean_object* v___x_1685_; 
lean_inc(v_declName_1681_);
v___x_1685_ = l_Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0(v_declName_1681_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_);
if (lean_obj_tag(v___x_1685_) == 0)
{
lean_object* v_a_1686_; uint8_t v___x_1687_; 
v_a_1686_ = lean_ctor_get(v___x_1685_, 0);
lean_inc(v_a_1686_);
lean_dec_ref_known(v___x_1685_, 1);
v___x_1687_ = lean_unbox(v_a_1686_);
lean_dec(v_a_1686_);
if (v___x_1687_ == 0)
{
lean_object* v___x_1688_; lean_object* v_env_1689_; lean_object* v___x_1690_; 
v___x_1688_ = lean_st_ref_get(v___y_1638_);
v_env_1689_ = lean_ctor_get(v___x_1688_, 0);
lean_inc_ref(v_env_1689_);
lean_dec(v___x_1688_);
v___x_1690_ = l_Lean_Meta_isMatcherAppCore_x3f(v_env_1689_, v_a_1600_);
lean_dec_ref(v_env_1689_);
if (lean_obj_tag(v___x_1690_) == 1)
{
lean_object* v_val_1691_; uint8_t v___x_1692_; 
v_val_1691_ = lean_ctor_get(v___x_1690_, 0);
lean_inc(v_val_1691_);
lean_dec_ref_known(v___x_1690_, 1);
v___x_1692_ = l_Lean_Expr_isApp(v_a_1600_);
if (v___x_1692_ == 0)
{
lean_object* v___x_1693_; 
v___x_1693_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___y_1613_ = v___y_1635_;
v___y_1614_ = v_val_1691_;
v___y_1615_ = v___y_1636_;
v___y_1616_ = v_declName_1681_;
v___y_1617_ = v___y_1638_;
v___y_1618_ = v___y_1637_;
v___y_1619_ = v___x_1693_;
goto v___jp_1612_;
}
else
{
lean_object* v___x_1694_; lean_object* v___x_1695_; 
v___x_1694_ = l_Lean_Expr_getAppNumArgs(v_a_1600_);
v___x_1695_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1694_, v_a_1600_);
lean_dec(v___x_1694_);
v___y_1613_ = v___y_1635_;
v___y_1614_ = v_val_1691_;
v___y_1615_ = v___y_1636_;
v___y_1616_ = v_declName_1681_;
v___y_1617_ = v___y_1638_;
v___y_1618_ = v___y_1637_;
v___y_1619_ = v___x_1695_;
goto v___jp_1612_;
}
}
else
{
lean_object* v___x_1696_; lean_object* v_a_1697_; uint8_t v___x_1698_; 
lean_dec(v___x_1690_);
v___x_1696_ = l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg(v_declName_1681_, v___y_1638_);
v_a_1697_ = lean_ctor_get(v___x_1696_, 0);
lean_inc(v_a_1697_);
lean_dec_ref(v___x_1696_);
v___x_1698_ = lean_unbox(v_a_1697_);
lean_dec(v_a_1697_);
if (v___x_1698_ == 0)
{
v___y_1605_ = v_declName_1681_;
goto v___jp_1604_;
}
else
{
lean_object* v___x_1699_; 
v___x_1699_ = l_Lean_Meta_throwIsDefEqStuck___redArg();
if (lean_obj_tag(v___x_1699_) == 0)
{
lean_dec_ref_known(v___x_1699_, 1);
v___y_1605_ = v_declName_1681_;
goto v___jp_1604_;
}
else
{
lean_object* v_a_1700_; lean_object* v___x_1702_; uint8_t v_isShared_1703_; uint8_t v_isSharedCheck_1707_; 
lean_dec(v_declName_1681_);
lean_dec(v_a_1600_);
v_a_1700_ = lean_ctor_get(v___x_1699_, 0);
v_isSharedCheck_1707_ = !lean_is_exclusive(v___x_1699_);
if (v_isSharedCheck_1707_ == 0)
{
v___x_1702_ = v___x_1699_;
v_isShared_1703_ = v_isSharedCheck_1707_;
goto v_resetjp_1701_;
}
else
{
lean_inc(v_a_1700_);
lean_dec(v___x_1699_);
v___x_1702_ = lean_box(0);
v_isShared_1703_ = v_isSharedCheck_1707_;
goto v_resetjp_1701_;
}
v_resetjp_1701_:
{
lean_object* v___x_1705_; 
if (v_isShared_1703_ == 0)
{
v___x_1705_ = v___x_1702_;
goto v_reusejp_1704_;
}
else
{
lean_object* v_reuseFailAlloc_1706_; 
v_reuseFailAlloc_1706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1706_, 0, v_a_1700_);
v___x_1705_ = v_reuseFailAlloc_1706_;
goto v_reusejp_1704_;
}
v_reusejp_1704_:
{
return v___x_1705_;
}
}
}
}
}
}
else
{
lean_object* v___x_1708_; 
v___x_1708_ = l_Lean_Meta_throwIsDefEqStuck___redArg();
if (lean_obj_tag(v___x_1708_) == 0)
{
lean_dec_ref_known(v___x_1708_, 1);
v___y_1605_ = v_declName_1681_;
goto v___jp_1604_;
}
else
{
lean_object* v_a_1709_; lean_object* v___x_1711_; uint8_t v_isShared_1712_; uint8_t v_isSharedCheck_1716_; 
lean_dec(v_declName_1681_);
lean_dec(v_a_1600_);
v_a_1709_ = lean_ctor_get(v___x_1708_, 0);
v_isSharedCheck_1716_ = !lean_is_exclusive(v___x_1708_);
if (v_isSharedCheck_1716_ == 0)
{
v___x_1711_ = v___x_1708_;
v_isShared_1712_ = v_isSharedCheck_1716_;
goto v_resetjp_1710_;
}
else
{
lean_inc(v_a_1709_);
lean_dec(v___x_1708_);
v___x_1711_ = lean_box(0);
v_isShared_1712_ = v_isSharedCheck_1716_;
goto v_resetjp_1710_;
}
v_resetjp_1710_:
{
lean_object* v___x_1714_; 
if (v_isShared_1712_ == 0)
{
v___x_1714_ = v___x_1711_;
goto v_reusejp_1713_;
}
else
{
lean_object* v_reuseFailAlloc_1715_; 
v_reuseFailAlloc_1715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1715_, 0, v_a_1709_);
v___x_1714_ = v_reuseFailAlloc_1715_;
goto v_reusejp_1713_;
}
v_reusejp_1713_:
{
return v___x_1714_;
}
}
}
}
}
else
{
lean_object* v_a_1717_; lean_object* v___x_1719_; uint8_t v_isShared_1720_; uint8_t v_isSharedCheck_1724_; 
lean_dec(v_declName_1681_);
lean_dec(v_a_1600_);
v_a_1717_ = lean_ctor_get(v___x_1685_, 0);
v_isSharedCheck_1724_ = !lean_is_exclusive(v___x_1685_);
if (v_isSharedCheck_1724_ == 0)
{
v___x_1719_ = v___x_1685_;
v_isShared_1720_ = v_isSharedCheck_1724_;
goto v_resetjp_1718_;
}
else
{
lean_inc(v_a_1717_);
lean_dec(v___x_1685_);
v___x_1719_ = lean_box(0);
v_isShared_1720_ = v_isSharedCheck_1724_;
goto v_resetjp_1718_;
}
v_resetjp_1718_:
{
lean_object* v___x_1722_; 
if (v_isShared_1720_ == 0)
{
v___x_1722_ = v___x_1719_;
goto v_reusejp_1721_;
}
else
{
lean_object* v_reuseFailAlloc_1723_; 
v_reuseFailAlloc_1723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1723_, 0, v_a_1717_);
v___x_1722_ = v_reuseFailAlloc_1723_;
goto v_reusejp_1721_;
}
v_reusejp_1721_:
{
return v___x_1722_;
}
}
}
}
}
}
case 7:
{
lean_object* v_binderType_1725_; lean_object* v_body_1726_; uint8_t v___x_1727_; 
lean_del_object(v___x_1602_);
lean_dec(v_a_1600_);
v_binderType_1725_ = lean_ctor_get(v___x_1639_, 1);
lean_inc_ref(v_binderType_1725_);
v_body_1726_ = lean_ctor_get(v___x_1639_, 2);
lean_inc_ref(v_body_1726_);
lean_dec_ref_known(v___x_1639_, 3);
v___x_1727_ = l_Lean_Expr_hasLooseBVars(v_body_1726_);
if (v___x_1727_ == 0)
{
v___y_1580_ = v_binderType_1725_;
v_b_1581_ = v_body_1726_;
goto v___jp_1579_;
}
else
{
lean_object* v___x_1728_; 
v___x_1728_ = l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta(v_body_1726_, v___y_1637_, v___y_1638_);
if (lean_obj_tag(v___x_1728_) == 0)
{
lean_object* v_a_1729_; 
v_a_1729_ = lean_ctor_get(v___x_1728_, 0);
lean_inc(v_a_1729_);
lean_dec_ref_known(v___x_1728_, 1);
v___y_1580_ = v_binderType_1725_;
v_b_1581_ = v_a_1729_;
goto v___jp_1579_;
}
else
{
lean_object* v_a_1730_; lean_object* v___x_1732_; uint8_t v_isShared_1733_; uint8_t v_isSharedCheck_1737_; 
lean_dec_ref(v_binderType_1725_);
v_a_1730_ = lean_ctor_get(v___x_1728_, 0);
v_isSharedCheck_1737_ = !lean_is_exclusive(v___x_1728_);
if (v_isSharedCheck_1737_ == 0)
{
v___x_1732_ = v___x_1728_;
v_isShared_1733_ = v_isSharedCheck_1737_;
goto v_resetjp_1731_;
}
else
{
lean_inc(v_a_1730_);
lean_dec(v___x_1728_);
v___x_1732_ = lean_box(0);
v_isShared_1733_ = v_isSharedCheck_1737_;
goto v_resetjp_1731_;
}
v_resetjp_1731_:
{
lean_object* v___x_1735_; 
if (v_isShared_1733_ == 0)
{
v___x_1735_ = v___x_1732_;
goto v_reusejp_1734_;
}
else
{
lean_object* v_reuseFailAlloc_1736_; 
v_reuseFailAlloc_1736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1736_, 0, v_a_1730_);
v___x_1735_ = v_reuseFailAlloc_1736_;
goto v_reusejp_1734_;
}
v_reusejp_1734_:
{
return v___x_1735_;
}
}
}
}
}
case 9:
{
lean_object* v_a_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1743_; 
lean_dec(v_a_1600_);
v_a_1738_ = lean_ctor_get(v___x_1639_, 0);
lean_inc_ref(v_a_1738_);
lean_dec_ref_known(v___x_1639_, 1);
v___x_1739_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1739_, 0, v_a_1738_);
v___x_1740_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___x_1741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1741_, 0, v___x_1739_);
lean_ctor_set(v___x_1741_, 1, v___x_1740_);
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 0, v___x_1741_);
v___x_1743_ = v___x_1602_;
goto v_reusejp_1742_;
}
else
{
lean_object* v_reuseFailAlloc_1744_; 
v_reuseFailAlloc_1744_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1744_, 0, v___x_1741_);
v___x_1743_ = v_reuseFailAlloc_1744_;
goto v_reusejp_1742_;
}
v_reusejp_1742_:
{
return v___x_1743_;
}
}
case 11:
{
lean_object* v_typeName_1745_; lean_object* v_idx_1746_; lean_object* v_struct_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; uint8_t v___x_1753_; 
lean_del_object(v___x_1602_);
v_typeName_1745_ = lean_ctor_get(v___x_1639_, 0);
lean_inc(v_typeName_1745_);
v_idx_1746_ = lean_ctor_get(v___x_1639_, 1);
lean_inc(v_idx_1746_);
v_struct_1747_ = lean_ctor_get(v___x_1639_, 2);
lean_inc_ref(v_struct_1747_);
lean_dec_ref_known(v___x_1639_, 3);
v___x_1748_ = l_Lean_Expr_getAppNumArgs(v_a_1600_);
lean_inc(v___x_1748_);
v___x_1749_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_1749_, 0, v_typeName_1745_);
lean_ctor_set(v___x_1749_, 1, v_idx_1746_);
lean_ctor_set(v___x_1749_, 2, v___x_1748_);
v___x_1750_ = lean_unsigned_to_nat(1u);
v___x_1751_ = lean_mk_empty_array_with_capacity(v___x_1750_);
v___x_1752_ = lean_array_push(v___x_1751_, v_struct_1747_);
v___x_1753_ = l_Lean_Expr_isApp(v_a_1600_);
if (v___x_1753_ == 0)
{
lean_object* v___x_1754_; 
lean_dec(v___x_1748_);
lean_dec(v_a_1600_);
v___x_1754_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___y_1593_ = v___x_1749_;
v___y_1594_ = v___x_1752_;
v___y_1595_ = v___x_1754_;
goto v___jp_1592_;
}
else
{
lean_object* v___x_1755_; lean_object* v___x_1756_; 
v___x_1755_ = lean_mk_empty_array_with_capacity(v___x_1748_);
lean_dec(v___x_1748_);
v___x_1756_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_a_1600_, v___x_1755_);
lean_dec(v_a_1600_);
v___y_1593_ = v___x_1749_;
v___y_1594_ = v___x_1752_;
v___y_1595_ = v___x_1756_;
goto v___jp_1592_;
}
}
default: 
{
lean_object* v___x_1757_; lean_object* v___x_1759_; 
lean_dec_ref(v___x_1639_);
lean_dec(v_a_1600_);
v___x_1757_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0));
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 0, v___x_1757_);
v___x_1759_ = v___x_1602_;
goto v_reusejp_1758_;
}
else
{
lean_object* v_reuseFailAlloc_1760_; 
v_reuseFailAlloc_1760_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1760_, 0, v___x_1757_);
v___x_1759_ = v_reuseFailAlloc_1760_;
goto v_reusejp_1758_;
}
v_reusejp_1758_:
{
return v___x_1759_;
}
}
}
}
}
}
else
{
lean_object* v_a_1774_; lean_object* v___x_1776_; uint8_t v_isShared_1777_; uint8_t v_isSharedCheck_1781_; 
v_a_1774_ = lean_ctor_get(v___x_1599_, 0);
v_isSharedCheck_1781_ = !lean_is_exclusive(v___x_1599_);
if (v_isSharedCheck_1781_ == 0)
{
v___x_1776_ = v___x_1599_;
v_isShared_1777_ = v_isSharedCheck_1781_;
goto v_resetjp_1775_;
}
else
{
lean_inc(v_a_1774_);
lean_dec(v___x_1599_);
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
v___jp_1569_:
{
lean_object* v___x_1572_; lean_object* v___x_1573_; 
v___x_1572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1572_, 0, v___y_1570_);
lean_ctor_set(v___x_1572_, 1, v___y_1571_);
v___x_1573_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1573_, 0, v___x_1572_);
return v___x_1573_;
}
v___jp_1574_:
{
lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1577_, 0, v___y_1575_);
lean_ctor_set(v___x_1577_, 1, v___y_1576_);
v___x_1578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1578_, 0, v___x_1577_);
return v___x_1578_;
}
v___jp_1579_:
{
uint8_t v___x_1582_; 
v___x_1582_ = l_Lean_Expr_hasLooseBVars(v_b_1581_);
if (v___x_1582_ == 0)
{
lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; 
v___x_1583_ = lean_box(5);
v___x_1584_ = lean_unsigned_to_nat(2u);
v___x_1585_ = lean_mk_empty_array_with_capacity(v___x_1584_);
v___x_1586_ = lean_array_push(v___x_1585_, v___y_1580_);
v___x_1587_ = lean_array_push(v___x_1586_, v_b_1581_);
v___x_1588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1588_, 0, v___x_1583_);
lean_ctor_set(v___x_1588_, 1, v___x_1587_);
v___x_1589_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1589_, 0, v___x_1588_);
return v___x_1589_;
}
else
{
lean_object* v___x_1590_; lean_object* v___x_1591_; 
lean_dec_ref(v_b_1581_);
lean_dec_ref(v___y_1580_);
v___x_1590_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0));
v___x_1591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1591_, 0, v___x_1590_);
return v___x_1591_;
}
}
v___jp_1592_:
{
lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; 
v___x_1596_ = l_Array_append___redArg(v___y_1594_, v___y_1595_);
lean_dec_ref(v___y_1595_);
v___x_1597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1597_, 0, v___y_1593_);
lean_ctor_set(v___x_1597_, 1, v___x_1596_);
v___x_1598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1598_, 0, v___x_1597_);
return v___x_1598_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___boxed(lean_object* v_e_1782_, lean_object* v_isMatch_1783_, lean_object* v_root_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_){
_start:
{
uint8_t v_isMatch_boxed_1790_; uint8_t v_root_boxed_1791_; lean_object* v_res_1792_; 
v_isMatch_boxed_1790_ = lean_unbox(v_isMatch_1783_);
v_root_boxed_1791_ = lean_unbox(v_root_1784_);
v_res_1792_ = l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(v_e_1782_, v_isMatch_boxed_1790_, v_root_boxed_1791_, v_a_1785_, v_a_1786_, v_a_1787_, v_a_1788_);
lean_dec(v_a_1788_);
lean_dec_ref(v_a_1787_);
lean_dec(v_a_1786_);
lean_dec_ref(v_a_1785_);
return v_res_1792_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0(lean_object* v_declName_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_){
_start:
{
lean_object* v___x_1799_; 
v___x_1799_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg(v_declName_1793_, v___y_1797_);
return v___x_1799_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___boxed(lean_object* v_declName_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_){
_start:
{
lean_object* v_res_1806_; 
v_res_1806_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0(v_declName_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
lean_dec(v___y_1804_);
lean_dec_ref(v___y_1803_);
lean_dec(v___y_1802_);
lean_dec_ref(v___y_1801_);
return v_res_1806_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1(lean_object* v_inst_1807_, lean_object* v_R_1808_, lean_object* v_a_1809_, lean_object* v_b_1810_, lean_object* v_c_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_){
_start:
{
lean_object* v___x_1817_; 
v___x_1817_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg(v_a_1809_, v_b_1810_);
return v___x_1817_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___boxed(lean_object* v_inst_1818_, lean_object* v_R_1819_, lean_object* v_a_1820_, lean_object* v_b_1821_, lean_object* v_c_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_){
_start:
{
lean_object* v_res_1828_; 
v_res_1828_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1(v_inst_1818_, v_R_1819_, v_a_1820_, v_b_1821_, v_c_1822_, v___y_1823_, v___y_1824_, v___y_1825_, v___y_1826_);
lean_dec(v___y_1826_);
lean_dec_ref(v___y_1825_);
lean_dec(v___y_1824_);
lean_dec_ref(v___y_1823_);
return v_res_1828_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getMatchKeyArgs(lean_object* v_e_1829_, uint8_t v_root_1830_, lean_object* v_a_1831_, lean_object* v_a_1832_, lean_object* v_a_1833_, lean_object* v_a_1834_){
_start:
{
uint8_t v___x_1836_; lean_object* v___x_1837_; 
v___x_1836_ = 1;
v___x_1837_ = l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(v_e_1829_, v___x_1836_, v_root_1830_, v_a_1831_, v_a_1832_, v_a_1833_, v_a_1834_);
return v___x_1837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getMatchKeyArgs___boxed(lean_object* v_e_1838_, lean_object* v_root_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_, lean_object* v_a_1843_, lean_object* v_a_1844_){
_start:
{
uint8_t v_root_boxed_1845_; lean_object* v_res_1846_; 
v_root_boxed_1845_ = lean_unbox(v_root_1839_);
v_res_1846_ = l_Lean_Meta_LazyDiscrTree_MatchClone_getMatchKeyArgs(v_e_1838_, v_root_boxed_1845_, v_a_1840_, v_a_1841_, v_a_1842_, v_a_1843_);
lean_dec(v_a_1843_);
lean_dec_ref(v_a_1842_);
lean_dec(v_a_1841_);
lean_dec_ref(v_a_1840_);
return v_res_1846_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1(void){
_start:
{
lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; 
v___x_1849_ = lean_box(0);
v___x_1850_ = lean_unsigned_to_nat(16u);
v___x_1851_ = lean_mk_array(v___x_1850_, v___x_1849_);
return v___x_1851_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2(void){
_start:
{
lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; 
v___x_1852_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1);
v___x_1853_ = lean_unsigned_to_nat(0u);
v___x_1854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1854_, 0, v___x_1853_);
lean_ctor_set(v___x_1854_, 1, v___x_1852_);
return v___x_1854_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__4(void){
_start:
{
lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; 
v___x_1857_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__3));
v___x_1858_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_1859_ = lean_unsigned_to_nat(0u);
v___x_1860_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__0));
v___x_1861_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1861_, 0, v___x_1860_);
lean_ctor_set(v___x_1861_, 1, v___x_1859_);
lean_ctor_set(v___x_1861_, 2, v___x_1858_);
lean_ctor_set(v___x_1861_, 3, v___x_1857_);
return v___x_1861_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg(){
_start:
{
lean_object* v___x_1863_; 
v___x_1863_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__4, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__4_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__4);
return v___x_1863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___boxed(lean_object* v___dummy_1864_){
_start:
{
lean_object* v_res_1865_; 
v_res_1865_ = l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg();
return v_res_1865_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0(void){
_start:
{
lean_object* v___x_1866_; 
v___x_1866_ = l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg();
return v___x_1866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default(lean_object* v_00_u03b1_1867_){
_start:
{
lean_object* v___x_1868_; 
v___x_1868_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0);
return v___x_1868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie___redArg(){
_start:
{
lean_object* v___x_1870_; 
v___x_1870_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0);
return v___x_1870_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie___redArg___boxed(lean_object* v___dummy_1871_){
_start:
{
lean_object* v_res_1872_; 
v_res_1872_ = l_Lean_Meta_LazyDiscrTree_instInhabitedTrie___redArg();
return v_res_1872_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie(lean_object* v_a_1873_){
_start:
{
lean_object* v___x_1874_; 
v___x_1874_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0);
return v___x_1874_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__1(void){
_start:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; 
v___x_1877_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_1878_ = lean_unsigned_to_nat(0u);
v___x_1879_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_1880_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1880_, 0, v___x_1879_);
lean_ctor_set(v___x_1880_, 1, v___x_1878_);
lean_ctor_set(v___x_1880_, 2, v___x_1877_);
lean_ctor_set(v___x_1880_, 3, v___x_1879_);
return v___x_1880_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg(){
_start:
{
lean_object* v___x_1882_; 
v___x_1882_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__1);
return v___x_1882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___boxed(lean_object* v___dummy_1883_){
_start:
{
lean_object* v_res_1884_; 
v_res_1884_ = l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg();
return v_res_1884_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___closed__0(void){
_start:
{
lean_object* v___x_1885_; 
v___x_1885_ = l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg();
return v___x_1885_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie(lean_object* v_00_u03b1_1886_){
_start:
{
lean_object* v___x_1887_; 
v___x_1887_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___closed__0, &l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___closed__0);
return v___x_1887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Trie_pushPending___redArg(lean_object* v_x_1888_, lean_object* v_x_1889_){
_start:
{
lean_object* v_values_1890_; lean_object* v_star_1891_; lean_object* v_children_1892_; lean_object* v_pending_1893_; lean_object* v___x_1895_; uint8_t v_isShared_1896_; uint8_t v_isSharedCheck_1901_; 
v_values_1890_ = lean_ctor_get(v_x_1888_, 0);
v_star_1891_ = lean_ctor_get(v_x_1888_, 1);
v_children_1892_ = lean_ctor_get(v_x_1888_, 2);
v_pending_1893_ = lean_ctor_get(v_x_1888_, 3);
v_isSharedCheck_1901_ = !lean_is_exclusive(v_x_1888_);
if (v_isSharedCheck_1901_ == 0)
{
v___x_1895_ = v_x_1888_;
v_isShared_1896_ = v_isSharedCheck_1901_;
goto v_resetjp_1894_;
}
else
{
lean_inc(v_pending_1893_);
lean_inc(v_children_1892_);
lean_inc(v_star_1891_);
lean_inc(v_values_1890_);
lean_dec(v_x_1888_);
v___x_1895_ = lean_box(0);
v_isShared_1896_ = v_isSharedCheck_1901_;
goto v_resetjp_1894_;
}
v_resetjp_1894_:
{
lean_object* v___x_1897_; lean_object* v___x_1899_; 
v___x_1897_ = lean_array_push(v_pending_1893_, v_x_1889_);
if (v_isShared_1896_ == 0)
{
lean_ctor_set(v___x_1895_, 3, v___x_1897_);
v___x_1899_ = v___x_1895_;
goto v_reusejp_1898_;
}
else
{
lean_object* v_reuseFailAlloc_1900_; 
v_reuseFailAlloc_1900_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1900_, 0, v_values_1890_);
lean_ctor_set(v_reuseFailAlloc_1900_, 1, v_star_1891_);
lean_ctor_set(v_reuseFailAlloc_1900_, 2, v_children_1892_);
lean_ctor_set(v_reuseFailAlloc_1900_, 3, v___x_1897_);
v___x_1899_ = v_reuseFailAlloc_1900_;
goto v_reusejp_1898_;
}
v_reusejp_1898_:
{
return v___x_1899_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Trie_pushPending(lean_object* v_00_u03b1_1902_, lean_object* v_x_1903_, lean_object* v_x_1904_){
_start:
{
lean_object* v___x_1905_; 
v___x_1905_ = l_Lean_Meta_LazyDiscrTree_Trie_pushPending___redArg(v_x_1903_, v_x_1904_);
return v___x_1905_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0(void){
_start:
{
lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; 
v___x_1906_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0);
v___x_1907_ = lean_unsigned_to_nat(1u);
v___x_1908_ = lean_mk_empty_array_with_capacity(v___x_1907_);
v___x_1909_ = lean_array_push(v___x_1908_, v___x_1906_);
return v___x_1909_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__1(void){
_start:
{
lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; 
v___x_1910_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_1911_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0);
v___x_1912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1912_, 0, v___x_1911_);
lean_ctor_set(v___x_1912_, 1, v___x_1910_);
return v___x_1912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabited___redArg(){
_start:
{
lean_object* v___x_1914_; 
v___x_1914_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__1);
return v___x_1914_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___boxed(lean_object* v___dummy_1915_){
_start:
{
lean_object* v_res_1916_; 
v_res_1916_ = l_Lean_Meta_LazyDiscrTree_instInhabited___redArg();
return v_res_1916_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_1917_; 
v___x_1917_ = l_Lean_Meta_LazyDiscrTree_instInhabited___redArg();
return v___x_1917_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabited(lean_object* v_00_u03b1_1918_){
_start:
{
lean_object* v___x_1919_; 
v___x_1919_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabited___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabited___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabited___closed__0);
return v___x_1919_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0(lean_object* v_msgData_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_){
_start:
{
lean_object* v___x_1926_; lean_object* v_env_1927_; uint8_t v___x_1928_; lean_object* v_env_1929_; lean_object* v___x_1930_; lean_object* v_toCold_1931_; lean_object* v_mctx_1932_; lean_object* v_lctx_1933_; lean_object* v_options_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; 
v___x_1926_ = lean_st_ref_get(v___y_1924_);
v_env_1927_ = lean_ctor_get(v___x_1926_, 0);
lean_inc_ref(v_env_1927_);
lean_dec(v___x_1926_);
v___x_1928_ = 0;
v_env_1929_ = l_Lean_Environment_setRecordingDeps(v_env_1927_, v___x_1928_);
v___x_1930_ = lean_st_ref_get(v___y_1922_);
v_toCold_1931_ = lean_ctor_get(v___y_1923_, 0);
v_mctx_1932_ = lean_ctor_get(v___x_1930_, 0);
lean_inc_ref(v_mctx_1932_);
lean_dec(v___x_1930_);
v_lctx_1933_ = lean_ctor_get(v___y_1921_, 2);
v_options_1934_ = lean_ctor_get(v_toCold_1931_, 2);
lean_inc_ref(v_options_1934_);
lean_inc_ref(v_lctx_1933_);
v___x_1935_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1935_, 0, v_env_1929_);
lean_ctor_set(v___x_1935_, 1, v_mctx_1932_);
lean_ctor_set(v___x_1935_, 2, v_lctx_1933_);
lean_ctor_set(v___x_1935_, 3, v_options_1934_);
v___x_1936_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1936_, 0, v___x_1935_);
lean_ctor_set(v___x_1936_, 1, v_msgData_1920_);
v___x_1937_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1937_, 0, v___x_1936_);
return v___x_1937_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0___boxed(lean_object* v_msgData_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_){
_start:
{
lean_object* v_res_1944_; 
v_res_1944_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0(v_msgData_1938_, v___y_1939_, v___y_1940_, v___y_1941_, v___y_1942_);
lean_dec(v___y_1942_);
lean_dec_ref(v___y_1941_);
lean_dec(v___y_1940_);
lean_dec_ref(v___y_1939_);
return v_res_1944_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg(lean_object* v_msg_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_){
_start:
{
lean_object* v_ref_1951_; lean_object* v___x_1952_; lean_object* v_a_1953_; lean_object* v___x_1955_; uint8_t v_isShared_1956_; uint8_t v_isSharedCheck_1961_; 
v_ref_1951_ = lean_ctor_get(v___y_1948_, 2);
v___x_1952_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0(v_msg_1945_, v___y_1946_, v___y_1947_, v___y_1948_, v___y_1949_);
v_a_1953_ = lean_ctor_get(v___x_1952_, 0);
v_isSharedCheck_1961_ = !lean_is_exclusive(v___x_1952_);
if (v_isSharedCheck_1961_ == 0)
{
v___x_1955_ = v___x_1952_;
v_isShared_1956_ = v_isSharedCheck_1961_;
goto v_resetjp_1954_;
}
else
{
lean_inc(v_a_1953_);
lean_dec(v___x_1952_);
v___x_1955_ = lean_box(0);
v_isShared_1956_ = v_isSharedCheck_1961_;
goto v_resetjp_1954_;
}
v_resetjp_1954_:
{
lean_object* v___x_1957_; lean_object* v___x_1959_; 
lean_inc(v_ref_1951_);
v___x_1957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1957_, 0, v_ref_1951_);
lean_ctor_set(v___x_1957_, 1, v_a_1953_);
if (v_isShared_1956_ == 0)
{
lean_ctor_set_tag(v___x_1955_, 1);
lean_ctor_set(v___x_1955_, 0, v___x_1957_);
v___x_1959_ = v___x_1955_;
goto v_reusejp_1958_;
}
else
{
lean_object* v_reuseFailAlloc_1960_; 
v_reuseFailAlloc_1960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1960_, 0, v___x_1957_);
v___x_1959_ = v_reuseFailAlloc_1960_;
goto v_reusejp_1958_;
}
v_reusejp_1958_:
{
return v___x_1959_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg___boxed(lean_object* v_msg_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_){
_start:
{
lean_object* v_res_1968_; 
v_res_1968_ = l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg(v_msg_1962_, v___y_1963_, v___y_1964_, v___y_1965_, v___y_1966_);
lean_dec(v___y_1966_);
lean_dec_ref(v___y_1965_);
lean_dec(v___y_1964_);
lean_dec_ref(v___y_1963_);
return v_res_1968_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_pushArgs___closed__1(void){
_start:
{
lean_object* v___x_1970_; lean_object* v___x_1971_; 
v___x_1970_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_pushArgs___closed__0));
v___x_1971_ = l_Lean_stringToMessageData(v___x_1970_);
return v___x_1971_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushArgs(uint8_t v_root_1972_, lean_object* v_todo_1973_, lean_object* v_e_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_){
_start:
{
lean_object* v_v_1981_; uint8_t v___x_1985_; 
v___x_1985_ = l_Lean_Meta_DiscrTree_hasNoindexAnnotation(v_e_1974_);
if (v___x_1985_ == 0)
{
lean_object* v___x_1986_; 
v___x_1986_ = l_Lean_Meta_DiscrTree_reduceDT(v_e_1974_, v_root_1972_, v_a_1975_, v_a_1976_, v_a_1977_, v_a_1978_);
if (lean_obj_tag(v___x_1986_) == 0)
{
lean_object* v_a_1987_; lean_object* v___x_1989_; uint8_t v_isShared_1990_; uint8_t v_isSharedCheck_2129_; 
v_a_1987_ = lean_ctor_get(v___x_1986_, 0);
v_isSharedCheck_2129_ = !lean_is_exclusive(v___x_1986_);
if (v_isSharedCheck_2129_ == 0)
{
v___x_1989_ = v___x_1986_;
v_isShared_1990_ = v_isSharedCheck_2129_;
goto v_resetjp_1988_;
}
else
{
lean_inc(v_a_1987_);
lean_dec(v___x_1986_);
v___x_1989_ = lean_box(0);
v_isShared_1990_ = v_isSharedCheck_2129_;
goto v_resetjp_1988_;
}
v_resetjp_1988_:
{
lean_object* v___x_1991_; lean_object* v_k_1993_; lean_object* v_nargs_1994_; lean_object* v_todo_1995_; lean_object* v___y_1996_; lean_object* v___y_1997_; lean_object* v___y_1998_; lean_object* v___y_1999_; 
v___x_1991_ = l_Lean_Expr_getAppFn(v_a_1987_);
switch(lean_obj_tag(v___x_1991_))
{
case 9:
{
lean_object* v_a_2038_; 
lean_del_object(v___x_1989_);
lean_dec(v_a_1987_);
v_a_2038_ = lean_ctor_get(v___x_1991_, 0);
lean_inc_ref(v_a_2038_);
lean_dec_ref_known(v___x_1991_, 1);
v_v_1981_ = v_a_2038_;
goto v___jp_1980_;
}
case 4:
{
lean_object* v_declName_2039_; lean_object* v___y_2041_; lean_object* v___y_2042_; lean_object* v___y_2043_; lean_object* v___y_2044_; 
lean_del_object(v___x_1989_);
v_declName_2039_ = lean_ctor_get(v___x_1991_, 0);
if (v_root_1972_ == 0)
{
lean_object* v___x_2047_; 
lean_inc(v_a_1987_);
v___x_2047_ = l_Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f(v_a_1987_);
if (lean_obj_tag(v___x_2047_) == 1)
{
lean_object* v_val_2048_; 
lean_dec_ref_known(v___x_1991_, 2);
lean_dec(v_a_1987_);
v_val_2048_ = lean_ctor_get(v___x_2047_, 0);
lean_inc(v_val_2048_);
lean_dec_ref_known(v___x_2047_, 1);
v_v_1981_ = v_val_2048_;
goto v___jp_1980_;
}
else
{
lean_object* v___x_2049_; 
lean_dec(v___x_2047_);
v___x_2049_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset(v_declName_2039_, v_a_1987_, v_a_1975_, v_a_1976_, v_a_1977_, v_a_1978_);
if (lean_obj_tag(v___x_2049_) == 0)
{
lean_object* v_a_2050_; lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2060_; 
v_a_2050_ = lean_ctor_get(v___x_2049_, 0);
v_isSharedCheck_2060_ = !lean_is_exclusive(v___x_2049_);
if (v_isSharedCheck_2060_ == 0)
{
v___x_2052_ = v___x_2049_;
v_isShared_2053_ = v_isSharedCheck_2060_;
goto v_resetjp_2051_;
}
else
{
lean_inc(v_a_2050_);
lean_dec(v___x_2049_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2060_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
uint8_t v___x_2054_; 
v___x_2054_ = lean_unbox(v_a_2050_);
lean_dec(v_a_2050_);
if (v___x_2054_ == 0)
{
lean_del_object(v___x_2052_);
v___y_2041_ = v_a_1975_;
v___y_2042_ = v_a_1976_;
v___y_2043_ = v_a_1977_;
v___y_2044_ = v_a_1978_;
goto v___jp_2040_;
}
else
{
lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2058_; 
lean_dec_ref_known(v___x_1991_, 2);
lean_dec(v_a_1987_);
v___x_2055_ = lean_box(3);
v___x_2056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2056_, 0, v___x_2055_);
lean_ctor_set(v___x_2056_, 1, v_todo_1973_);
if (v_isShared_2053_ == 0)
{
lean_ctor_set(v___x_2052_, 0, v___x_2056_);
v___x_2058_ = v___x_2052_;
goto v_reusejp_2057_;
}
else
{
lean_object* v_reuseFailAlloc_2059_; 
v_reuseFailAlloc_2059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2059_, 0, v___x_2056_);
v___x_2058_ = v_reuseFailAlloc_2059_;
goto v_reusejp_2057_;
}
v_reusejp_2057_:
{
return v___x_2058_;
}
}
}
}
else
{
lean_object* v_a_2061_; lean_object* v___x_2063_; uint8_t v_isShared_2064_; uint8_t v_isSharedCheck_2068_; 
lean_dec_ref_known(v___x_1991_, 2);
lean_dec(v_a_1987_);
lean_dec_ref(v_todo_1973_);
v_a_2061_ = lean_ctor_get(v___x_2049_, 0);
v_isSharedCheck_2068_ = !lean_is_exclusive(v___x_2049_);
if (v_isSharedCheck_2068_ == 0)
{
v___x_2063_ = v___x_2049_;
v_isShared_2064_ = v_isSharedCheck_2068_;
goto v_resetjp_2062_;
}
else
{
lean_inc(v_a_2061_);
lean_dec(v___x_2049_);
v___x_2063_ = lean_box(0);
v_isShared_2064_ = v_isSharedCheck_2068_;
goto v_resetjp_2062_;
}
v_resetjp_2062_:
{
lean_object* v___x_2066_; 
if (v_isShared_2064_ == 0)
{
v___x_2066_ = v___x_2063_;
goto v_reusejp_2065_;
}
else
{
lean_object* v_reuseFailAlloc_2067_; 
v_reuseFailAlloc_2067_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2067_, 0, v_a_2061_);
v___x_2066_ = v_reuseFailAlloc_2067_;
goto v_reusejp_2065_;
}
v_reusejp_2065_:
{
return v___x_2066_;
}
}
}
}
}
else
{
v___y_2041_ = v_a_1975_;
v___y_2042_ = v_a_1976_;
v___y_2043_ = v_a_1977_;
v___y_2044_ = v_a_1978_;
goto v___jp_2040_;
}
v___jp_2040_:
{
lean_object* v___x_2045_; lean_object* v___x_2046_; 
v___x_2045_ = l_Lean_Expr_getAppNumArgs(v_a_1987_);
lean_inc(v___x_2045_);
lean_inc(v_declName_2039_);
v___x_2046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2046_, 0, v_declName_2039_);
lean_ctor_set(v___x_2046_, 1, v___x_2045_);
v_k_1993_ = v___x_2046_;
v_nargs_1994_ = v___x_2045_;
v_todo_1995_ = v_todo_1973_;
v___y_1996_ = v___y_2041_;
v___y_1997_ = v___y_2042_;
v___y_1998_ = v___y_2043_;
v___y_1999_ = v___y_2044_;
goto v___jp_1992_;
}
}
case 11:
{
lean_object* v_typeName_2069_; lean_object* v_idx_2070_; lean_object* v_struct_2071_; lean_object* v___x_2072_; lean_object* v___y_2074_; lean_object* v_env_2078_; uint8_t v___x_2079_; 
lean_del_object(v___x_1989_);
v_typeName_2069_ = lean_ctor_get(v___x_1991_, 0);
v_idx_2070_ = lean_ctor_get(v___x_1991_, 1);
v_struct_2071_ = lean_ctor_get(v___x_1991_, 2);
v___x_2072_ = lean_st_ref_get(v_a_1978_);
v_env_2078_ = lean_ctor_get(v___x_2072_, 0);
lean_inc_ref(v_env_2078_);
lean_dec(v___x_2072_);
v___x_2079_ = l_Lean_isClass(v_env_2078_, v_typeName_2069_);
lean_dec_ref(v_env_2078_);
if (v___x_2079_ == 0)
{
lean_inc_ref(v_struct_2071_);
v___y_2074_ = v_struct_2071_;
goto v___jp_2073_;
}
else
{
lean_object* v___x_2080_; 
lean_inc_ref(v_struct_2071_);
v___x_2080_ = l_Lean_Meta_DiscrTree_mkNoindexAnnotation(v_struct_2071_);
v___y_2074_ = v___x_2080_;
goto v___jp_2073_;
}
v___jp_2073_:
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; 
v___x_2075_ = l_Lean_Expr_getAppNumArgs(v_a_1987_);
lean_inc(v___x_2075_);
lean_inc(v_idx_2070_);
lean_inc(v_typeName_2069_);
v___x_2076_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_2076_, 0, v_typeName_2069_);
lean_ctor_set(v___x_2076_, 1, v_idx_2070_);
lean_ctor_set(v___x_2076_, 2, v___x_2075_);
v___x_2077_ = lean_array_push(v_todo_1973_, v___y_2074_);
v_k_1993_ = v___x_2076_;
v_nargs_1994_ = v___x_2075_;
v_todo_1995_ = v___x_2077_;
v___y_1996_ = v_a_1975_;
v___y_1997_ = v_a_1976_;
v___y_1998_ = v_a_1977_;
v___y_1999_ = v_a_1978_;
goto v___jp_1992_;
}
}
case 1:
{
lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2084_; 
lean_dec_ref_known(v___x_1991_, 1);
lean_dec(v_a_1987_);
v___x_2081_ = lean_box(3);
v___x_2082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2082_, 0, v___x_2081_);
lean_ctor_set(v___x_2082_, 1, v_todo_1973_);
if (v_isShared_1990_ == 0)
{
lean_ctor_set(v___x_1989_, 0, v___x_2082_);
v___x_2084_ = v___x_1989_;
goto v_reusejp_2083_;
}
else
{
lean_object* v_reuseFailAlloc_2085_; 
v_reuseFailAlloc_2085_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2085_, 0, v___x_2082_);
v___x_2084_ = v_reuseFailAlloc_2085_;
goto v_reusejp_2083_;
}
v_reusejp_2083_:
{
return v___x_2084_;
}
}
case 2:
{
lean_object* v_mvarId_2086_; lean_object* v___x_2087_; uint8_t v___x_2088_; 
lean_dec(v_a_1987_);
v_mvarId_2086_ = lean_ctor_get(v___x_1991_, 0);
lean_inc(v_mvarId_2086_);
lean_dec_ref_known(v___x_1991_, 1);
v___x_2087_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_tmpMVarId));
v___x_2088_ = l_Lean_instBEqMVarId_beq(v_mvarId_2086_, v___x_2087_);
lean_dec(v_mvarId_2086_);
if (v___x_2088_ == 0)
{
lean_object* v___x_2089_; lean_object* v___x_2090_; 
lean_del_object(v___x_1989_);
lean_dec_ref(v_todo_1973_);
v___x_2089_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_pushArgs___closed__1, &l_Lean_Meta_LazyDiscrTree_pushArgs___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_pushArgs___closed__1);
v___x_2090_ = l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg(v___x_2089_, v_a_1975_, v_a_1976_, v_a_1977_, v_a_1978_);
return v___x_2090_;
}
else
{
lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2094_; 
v___x_2091_ = lean_box(3);
v___x_2092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2091_);
lean_ctor_set(v___x_2092_, 1, v_todo_1973_);
if (v_isShared_1990_ == 0)
{
lean_ctor_set(v___x_1989_, 0, v___x_2092_);
v___x_2094_ = v___x_1989_;
goto v_reusejp_2093_;
}
else
{
lean_object* v_reuseFailAlloc_2095_; 
v_reuseFailAlloc_2095_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2095_, 0, v___x_2092_);
v___x_2094_ = v_reuseFailAlloc_2095_;
goto v_reusejp_2093_;
}
v_reusejp_2093_:
{
return v___x_2094_;
}
}
}
case 7:
{
lean_object* v_binderType_2096_; lean_object* v_body_2097_; lean_object* v_b_2099_; uint8_t v___x_2113_; 
lean_dec(v_a_1987_);
v_binderType_2096_ = lean_ctor_get(v___x_1991_, 1);
lean_inc_ref(v_binderType_2096_);
v_body_2097_ = lean_ctor_get(v___x_1991_, 2);
lean_inc_ref(v_body_2097_);
lean_dec_ref_known(v___x_1991_, 3);
v___x_2113_ = l_Lean_Expr_hasLooseBVars(v_body_2097_);
if (v___x_2113_ == 0)
{
v_b_2099_ = v_body_2097_;
goto v___jp_2098_;
}
else
{
lean_object* v___x_2114_; 
v___x_2114_ = l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta(v_body_2097_, v_a_1977_, v_a_1978_);
if (lean_obj_tag(v___x_2114_) == 0)
{
lean_object* v_a_2115_; 
v_a_2115_ = lean_ctor_get(v___x_2114_, 0);
lean_inc(v_a_2115_);
lean_dec_ref_known(v___x_2114_, 1);
v_b_2099_ = v_a_2115_;
goto v___jp_2098_;
}
else
{
lean_object* v_a_2116_; lean_object* v___x_2118_; uint8_t v_isShared_2119_; uint8_t v_isSharedCheck_2123_; 
lean_dec_ref(v_binderType_2096_);
lean_del_object(v___x_1989_);
lean_dec_ref(v_todo_1973_);
v_a_2116_ = lean_ctor_get(v___x_2114_, 0);
v_isSharedCheck_2123_ = !lean_is_exclusive(v___x_2114_);
if (v_isSharedCheck_2123_ == 0)
{
v___x_2118_ = v___x_2114_;
v_isShared_2119_ = v_isSharedCheck_2123_;
goto v_resetjp_2117_;
}
else
{
lean_inc(v_a_2116_);
lean_dec(v___x_2114_);
v___x_2118_ = lean_box(0);
v_isShared_2119_ = v_isSharedCheck_2123_;
goto v_resetjp_2117_;
}
v_resetjp_2117_:
{
lean_object* v___x_2121_; 
if (v_isShared_2119_ == 0)
{
v___x_2121_ = v___x_2118_;
goto v_reusejp_2120_;
}
else
{
lean_object* v_reuseFailAlloc_2122_; 
v_reuseFailAlloc_2122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2122_, 0, v_a_2116_);
v___x_2121_ = v_reuseFailAlloc_2122_;
goto v_reusejp_2120_;
}
v_reusejp_2120_:
{
return v___x_2121_;
}
}
}
}
v___jp_2098_:
{
uint8_t v___x_2100_; 
v___x_2100_ = l_Lean_Expr_hasLooseBVars(v_b_2099_);
if (v___x_2100_ == 0)
{
lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2106_; 
v___x_2101_ = lean_box(5);
v___x_2102_ = lean_array_push(v_todo_1973_, v_binderType_2096_);
v___x_2103_ = lean_array_push(v___x_2102_, v_b_2099_);
v___x_2104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2104_, 0, v___x_2101_);
lean_ctor_set(v___x_2104_, 1, v___x_2103_);
if (v_isShared_1990_ == 0)
{
lean_ctor_set(v___x_1989_, 0, v___x_2104_);
v___x_2106_ = v___x_1989_;
goto v_reusejp_2105_;
}
else
{
lean_object* v_reuseFailAlloc_2107_; 
v_reuseFailAlloc_2107_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2107_, 0, v___x_2104_);
v___x_2106_ = v_reuseFailAlloc_2107_;
goto v_reusejp_2105_;
}
v_reusejp_2105_:
{
return v___x_2106_;
}
}
else
{
lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2111_; 
lean_dec_ref(v_b_2099_);
lean_dec_ref(v_binderType_2096_);
v___x_2108_ = lean_box(4);
v___x_2109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2109_, 0, v___x_2108_);
lean_ctor_set(v___x_2109_, 1, v_todo_1973_);
if (v_isShared_1990_ == 0)
{
lean_ctor_set(v___x_1989_, 0, v___x_2109_);
v___x_2111_ = v___x_1989_;
goto v_reusejp_2110_;
}
else
{
lean_object* v_reuseFailAlloc_2112_; 
v_reuseFailAlloc_2112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2112_, 0, v___x_2109_);
v___x_2111_ = v_reuseFailAlloc_2112_;
goto v_reusejp_2110_;
}
v_reusejp_2110_:
{
return v___x_2111_;
}
}
}
}
default: 
{
lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2127_; 
lean_dec_ref(v___x_1991_);
lean_dec(v_a_1987_);
v___x_2124_ = lean_box(4);
v___x_2125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2124_);
lean_ctor_set(v___x_2125_, 1, v_todo_1973_);
if (v_isShared_1990_ == 0)
{
lean_ctor_set(v___x_1989_, 0, v___x_2125_);
v___x_2127_ = v___x_1989_;
goto v_reusejp_2126_;
}
else
{
lean_object* v_reuseFailAlloc_2128_; 
v_reuseFailAlloc_2128_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2128_, 0, v___x_2125_);
v___x_2127_ = v_reuseFailAlloc_2128_;
goto v_reusejp_2126_;
}
v_reusejp_2126_:
{
return v___x_2127_;
}
}
}
v___jp_1992_:
{
lean_object* v___x_2000_; 
lean_inc(v_nargs_1994_);
v___x_2000_ = l_Lean_Meta_getFunInfoNArgs(v___x_1991_, v_nargs_1994_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_);
if (lean_obj_tag(v___x_2000_) == 0)
{
lean_object* v_a_2001_; lean_object* v_paramInfo_2002_; lean_object* v___x_2004_; uint8_t v_isShared_2005_; uint8_t v_isSharedCheck_2028_; 
v_a_2001_ = lean_ctor_get(v___x_2000_, 0);
lean_inc(v_a_2001_);
lean_dec_ref_known(v___x_2000_, 1);
v_paramInfo_2002_ = lean_ctor_get(v_a_2001_, 0);
v_isSharedCheck_2028_ = !lean_is_exclusive(v_a_2001_);
if (v_isSharedCheck_2028_ == 0)
{
lean_object* v_unused_2029_; 
v_unused_2029_ = lean_ctor_get(v_a_2001_, 1);
lean_dec(v_unused_2029_);
v___x_2004_ = v_a_2001_;
v_isShared_2005_ = v_isSharedCheck_2028_;
goto v_resetjp_2003_;
}
else
{
lean_inc(v_paramInfo_2002_);
lean_dec(v_a_2001_);
v___x_2004_ = lean_box(0);
v_isShared_2005_ = v_isSharedCheck_2028_;
goto v_resetjp_2003_;
}
v_resetjp_2003_:
{
lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; 
v___x_2006_ = lean_unsigned_to_nat(1u);
v___x_2007_ = lean_nat_sub(v_nargs_1994_, v___x_2006_);
lean_dec(v_nargs_1994_);
v___x_2008_ = l_Lean_Meta_LazyDiscrTree_MatchClone_pushArgsAux(v_paramInfo_2002_, v___x_2007_, v_a_1987_, v_todo_1995_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_);
lean_dec_ref(v_paramInfo_2002_);
if (lean_obj_tag(v___x_2008_) == 0)
{
lean_object* v_a_2009_; lean_object* v___x_2011_; uint8_t v_isShared_2012_; uint8_t v_isSharedCheck_2019_; 
v_a_2009_ = lean_ctor_get(v___x_2008_, 0);
v_isSharedCheck_2019_ = !lean_is_exclusive(v___x_2008_);
if (v_isSharedCheck_2019_ == 0)
{
v___x_2011_ = v___x_2008_;
v_isShared_2012_ = v_isSharedCheck_2019_;
goto v_resetjp_2010_;
}
else
{
lean_inc(v_a_2009_);
lean_dec(v___x_2008_);
v___x_2011_ = lean_box(0);
v_isShared_2012_ = v_isSharedCheck_2019_;
goto v_resetjp_2010_;
}
v_resetjp_2010_:
{
lean_object* v___x_2014_; 
if (v_isShared_2005_ == 0)
{
lean_ctor_set(v___x_2004_, 1, v_a_2009_);
lean_ctor_set(v___x_2004_, 0, v_k_1993_);
v___x_2014_ = v___x_2004_;
goto v_reusejp_2013_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v_k_1993_);
lean_ctor_set(v_reuseFailAlloc_2018_, 1, v_a_2009_);
v___x_2014_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2013_;
}
v_reusejp_2013_:
{
lean_object* v___x_2016_; 
if (v_isShared_2012_ == 0)
{
lean_ctor_set(v___x_2011_, 0, v___x_2014_);
v___x_2016_ = v___x_2011_;
goto v_reusejp_2015_;
}
else
{
lean_object* v_reuseFailAlloc_2017_; 
v_reuseFailAlloc_2017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2017_, 0, v___x_2014_);
v___x_2016_ = v_reuseFailAlloc_2017_;
goto v_reusejp_2015_;
}
v_reusejp_2015_:
{
return v___x_2016_;
}
}
}
}
else
{
lean_object* v_a_2020_; lean_object* v___x_2022_; uint8_t v_isShared_2023_; uint8_t v_isSharedCheck_2027_; 
lean_del_object(v___x_2004_);
lean_dec(v_k_1993_);
v_a_2020_ = lean_ctor_get(v___x_2008_, 0);
v_isSharedCheck_2027_ = !lean_is_exclusive(v___x_2008_);
if (v_isSharedCheck_2027_ == 0)
{
v___x_2022_ = v___x_2008_;
v_isShared_2023_ = v_isSharedCheck_2027_;
goto v_resetjp_2021_;
}
else
{
lean_inc(v_a_2020_);
lean_dec(v___x_2008_);
v___x_2022_ = lean_box(0);
v_isShared_2023_ = v_isSharedCheck_2027_;
goto v_resetjp_2021_;
}
v_resetjp_2021_:
{
lean_object* v___x_2025_; 
if (v_isShared_2023_ == 0)
{
v___x_2025_ = v___x_2022_;
goto v_reusejp_2024_;
}
else
{
lean_object* v_reuseFailAlloc_2026_; 
v_reuseFailAlloc_2026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2026_, 0, v_a_2020_);
v___x_2025_ = v_reuseFailAlloc_2026_;
goto v_reusejp_2024_;
}
v_reusejp_2024_:
{
return v___x_2025_;
}
}
}
}
}
else
{
lean_object* v_a_2030_; lean_object* v___x_2032_; uint8_t v_isShared_2033_; uint8_t v_isSharedCheck_2037_; 
lean_dec_ref(v_todo_1995_);
lean_dec(v_nargs_1994_);
lean_dec(v_k_1993_);
lean_dec(v_a_1987_);
v_a_2030_ = lean_ctor_get(v___x_2000_, 0);
v_isSharedCheck_2037_ = !lean_is_exclusive(v___x_2000_);
if (v_isSharedCheck_2037_ == 0)
{
v___x_2032_ = v___x_2000_;
v_isShared_2033_ = v_isSharedCheck_2037_;
goto v_resetjp_2031_;
}
else
{
lean_inc(v_a_2030_);
lean_dec(v___x_2000_);
v___x_2032_ = lean_box(0);
v_isShared_2033_ = v_isSharedCheck_2037_;
goto v_resetjp_2031_;
}
v_resetjp_2031_:
{
lean_object* v___x_2035_; 
if (v_isShared_2033_ == 0)
{
v___x_2035_ = v___x_2032_;
goto v_reusejp_2034_;
}
else
{
lean_object* v_reuseFailAlloc_2036_; 
v_reuseFailAlloc_2036_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2036_, 0, v_a_2030_);
v___x_2035_ = v_reuseFailAlloc_2036_;
goto v_reusejp_2034_;
}
v_reusejp_2034_:
{
return v___x_2035_;
}
}
}
}
}
}
else
{
lean_object* v_a_2130_; lean_object* v___x_2132_; uint8_t v_isShared_2133_; uint8_t v_isSharedCheck_2137_; 
lean_dec_ref(v_todo_1973_);
v_a_2130_ = lean_ctor_get(v___x_1986_, 0);
v_isSharedCheck_2137_ = !lean_is_exclusive(v___x_1986_);
if (v_isSharedCheck_2137_ == 0)
{
v___x_2132_ = v___x_1986_;
v_isShared_2133_ = v_isSharedCheck_2137_;
goto v_resetjp_2131_;
}
else
{
lean_inc(v_a_2130_);
lean_dec(v___x_1986_);
v___x_2132_ = lean_box(0);
v_isShared_2133_ = v_isSharedCheck_2137_;
goto v_resetjp_2131_;
}
v_resetjp_2131_:
{
lean_object* v___x_2135_; 
if (v_isShared_2133_ == 0)
{
v___x_2135_ = v___x_2132_;
goto v_reusejp_2134_;
}
else
{
lean_object* v_reuseFailAlloc_2136_; 
v_reuseFailAlloc_2136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2136_, 0, v_a_2130_);
v___x_2135_ = v_reuseFailAlloc_2136_;
goto v_reusejp_2134_;
}
v_reusejp_2134_:
{
return v___x_2135_;
}
}
}
}
else
{
lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; 
lean_dec_ref(v_e_1974_);
v___x_2138_ = lean_box(3);
v___x_2139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2139_, 0, v___x_2138_);
lean_ctor_set(v___x_2139_, 1, v_todo_1973_);
v___x_2140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2140_, 0, v___x_2139_);
return v___x_2140_;
}
v___jp_1980_:
{
lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; 
v___x_1982_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1982_, 0, v_v_1981_);
v___x_1983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1983_, 0, v___x_1982_);
lean_ctor_set(v___x_1983_, 1, v_todo_1973_);
v___x_1984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1984_, 0, v___x_1983_);
return v___x_1984_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushArgs___boxed(lean_object* v_root_2141_, lean_object* v_todo_2142_, lean_object* v_e_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_, lean_object* v_a_2148_){
_start:
{
uint8_t v_root_boxed_2149_; lean_object* v_res_2150_; 
v_root_boxed_2149_ = lean_unbox(v_root_2141_);
v_res_2150_ = l_Lean_Meta_LazyDiscrTree_pushArgs(v_root_boxed_2149_, v_todo_2142_, v_e_2143_, v_a_2144_, v_a_2145_, v_a_2146_, v_a_2147_);
lean_dec(v_a_2147_);
lean_dec_ref(v_a_2146_);
lean_dec(v_a_2145_);
lean_dec_ref(v_a_2144_);
return v_res_2150_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0(lean_object* v_00_u03b1_2151_, lean_object* v_msg_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_){
_start:
{
lean_object* v___x_2158_; 
v___x_2158_ = l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg(v_msg_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_);
return v___x_2158_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___boxed(lean_object* v_00_u03b1_2159_, lean_object* v_msg_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_){
_start:
{
lean_object* v_res_2166_; 
v_res_2166_ = l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0(v_00_u03b1_2159_, v_msg_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_);
lean_dec(v___y_2164_);
lean_dec_ref(v___y_2163_);
lean_dec(v___y_2162_);
lean_dec_ref(v___y_2161_);
return v_res_2166_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_initCapacity(void){
_start:
{
lean_object* v___x_2167_; 
v___x_2167_ = lean_unsigned_to_nat(8u);
return v___x_2167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_rootKey(lean_object* v_e_2168_, lean_object* v_a_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_, lean_object* v_a_2172_){
_start:
{
uint8_t v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; 
v___x_2174_ = 1;
v___x_2175_ = lean_unsigned_to_nat(8u);
v___x_2176_ = lean_mk_empty_array_with_capacity(v___x_2175_);
v___x_2177_ = l_Lean_Meta_LazyDiscrTree_pushArgs(v___x_2174_, v___x_2176_, v_e_2168_, v_a_2169_, v_a_2170_, v_a_2171_, v_a_2172_);
return v___x_2177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_rootKey___boxed(lean_object* v_e_2178_, lean_object* v_a_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_){
_start:
{
lean_object* v_res_2184_; 
v_res_2184_ = l_Lean_Meta_LazyDiscrTree_rootKey(v_e_2178_, v_a_2179_, v_a_2180_, v_a_2181_, v_a_2182_);
lean_dec(v_a_2182_);
lean_dec_ref(v_a_2181_);
lean_dec(v_a_2180_);
lean_dec_ref(v_a_2179_);
return v_res_2184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_buildPath(lean_object* v_op_2185_, uint8_t v_root_2186_, lean_object* v_todo_2187_, lean_object* v_keys_2188_, lean_object* v_a_2189_, lean_object* v_a_2190_, lean_object* v_a_2191_, lean_object* v_a_2192_){
_start:
{
lean_object* v___x_2194_; lean_object* v___x_2195_; uint8_t v___x_2196_; 
v___x_2194_ = lean_array_get_size(v_todo_2187_);
v___x_2195_ = lean_unsigned_to_nat(0u);
v___x_2196_ = lean_nat_dec_eq(v___x_2194_, v___x_2195_);
if (v___x_2196_ == 0)
{
lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v_e_2200_; lean_object* v_todo_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; 
v___x_2197_ = l_Lean_instInhabitedExpr;
v___x_2198_ = lean_unsigned_to_nat(1u);
v___x_2199_ = lean_nat_sub(v___x_2194_, v___x_2198_);
v_e_2200_ = lean_array_get(v___x_2197_, v_todo_2187_, v___x_2199_);
lean_dec(v___x_2199_);
v_todo_2201_ = lean_array_pop(v_todo_2187_);
v___x_2202_ = lean_box(v_root_2186_);
lean_inc_ref(v_op_2185_);
lean_inc(v_a_2192_);
lean_inc_ref(v_a_2191_);
lean_inc(v_a_2190_);
lean_inc_ref(v_a_2189_);
v___x_2203_ = lean_apply_8(v_op_2185_, v___x_2202_, v_todo_2201_, v_e_2200_, v_a_2189_, v_a_2190_, v_a_2191_, v_a_2192_, lean_box(0));
if (lean_obj_tag(v___x_2203_) == 0)
{
lean_object* v_a_2204_; lean_object* v_fst_2205_; lean_object* v_snd_2206_; lean_object* v___x_2207_; 
v_a_2204_ = lean_ctor_get(v___x_2203_, 0);
lean_inc(v_a_2204_);
lean_dec_ref_known(v___x_2203_, 1);
v_fst_2205_ = lean_ctor_get(v_a_2204_, 0);
lean_inc(v_fst_2205_);
v_snd_2206_ = lean_ctor_get(v_a_2204_, 1);
lean_inc(v_snd_2206_);
lean_dec(v_a_2204_);
v___x_2207_ = lean_array_push(v_keys_2188_, v_fst_2205_);
v_root_2186_ = v___x_2196_;
v_todo_2187_ = v_snd_2206_;
v_keys_2188_ = v___x_2207_;
goto _start;
}
else
{
lean_object* v_a_2209_; lean_object* v___x_2211_; uint8_t v_isShared_2212_; uint8_t v_isSharedCheck_2216_; 
lean_dec_ref(v_keys_2188_);
lean_dec_ref(v_op_2185_);
v_a_2209_ = lean_ctor_get(v___x_2203_, 0);
v_isSharedCheck_2216_ = !lean_is_exclusive(v___x_2203_);
if (v_isSharedCheck_2216_ == 0)
{
v___x_2211_ = v___x_2203_;
v_isShared_2212_ = v_isSharedCheck_2216_;
goto v_resetjp_2210_;
}
else
{
lean_inc(v_a_2209_);
lean_dec(v___x_2203_);
v___x_2211_ = lean_box(0);
v_isShared_2212_ = v_isSharedCheck_2216_;
goto v_resetjp_2210_;
}
v_resetjp_2210_:
{
lean_object* v___x_2214_; 
if (v_isShared_2212_ == 0)
{
v___x_2214_ = v___x_2211_;
goto v_reusejp_2213_;
}
else
{
lean_object* v_reuseFailAlloc_2215_; 
v_reuseFailAlloc_2215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2215_, 0, v_a_2209_);
v___x_2214_ = v_reuseFailAlloc_2215_;
goto v_reusejp_2213_;
}
v_reusejp_2213_:
{
return v___x_2214_;
}
}
}
}
else
{
lean_object* v___x_2217_; 
lean_dec_ref(v_todo_2187_);
lean_dec_ref(v_op_2185_);
v___x_2217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2217_, 0, v_keys_2188_);
return v___x_2217_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_buildPath___boxed(lean_object* v_op_2218_, lean_object* v_root_2219_, lean_object* v_todo_2220_, lean_object* v_keys_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_, lean_object* v_a_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_){
_start:
{
uint8_t v_root_boxed_2227_; lean_object* v_res_2228_; 
v_root_boxed_2227_ = lean_unbox(v_root_2219_);
v_res_2228_ = l_Lean_Meta_LazyDiscrTree_buildPath(v_op_2218_, v_root_boxed_2227_, v_todo_2220_, v_keys_2221_, v_a_2222_, v_a_2223_, v_a_2224_, v_a_2225_);
lean_dec(v_a_2225_);
lean_dec_ref(v_a_2224_);
lean_dec(v_a_2223_);
lean_dec_ref(v_a_2222_);
return v_res_2228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_patternPath(lean_object* v_e_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_, lean_object* v_a_2233_, lean_object* v_a_2234_){
_start:
{
lean_object* v_op_2236_; lean_object* v___x_2237_; lean_object* v_todo_2238_; uint8_t v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; 
v_op_2236_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_patternPath___closed__0));
v___x_2237_ = lean_unsigned_to_nat(8u);
v_todo_2238_ = lean_mk_empty_array_with_capacity(v___x_2237_);
v___x_2239_ = 1;
lean_inc_ref(v_todo_2238_);
v___x_2240_ = lean_array_push(v_todo_2238_, v_e_2230_);
v___x_2241_ = l_Lean_Meta_LazyDiscrTree_buildPath(v_op_2236_, v___x_2239_, v___x_2240_, v_todo_2238_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_);
return v___x_2241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_patternPath___boxed(lean_object* v_e_2242_, lean_object* v_a_2243_, lean_object* v_a_2244_, lean_object* v_a_2245_, lean_object* v_a_2246_, lean_object* v_a_2247_){
_start:
{
lean_object* v_res_2248_; 
v_res_2248_ = l_Lean_Meta_LazyDiscrTree_patternPath(v_e_2242_, v_a_2243_, v_a_2244_, v_a_2245_, v_a_2246_);
lean_dec(v_a_2246_);
lean_dec_ref(v_a_2245_);
lean_dec(v_a_2244_);
lean_dec_ref(v_a_2243_);
return v_res_2248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_targetPath___lam__0(uint8_t v_root_2249_, lean_object* v_todo_2250_, lean_object* v_e_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_){
_start:
{
uint8_t v___x_2257_; lean_object* v___x_2258_; 
v___x_2257_ = 1;
v___x_2258_ = l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(v_e_2251_, v___x_2257_, v_root_2249_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_);
if (lean_obj_tag(v___x_2258_) == 0)
{
lean_object* v_a_2259_; lean_object* v___x_2261_; uint8_t v_isShared_2262_; uint8_t v_isSharedCheck_2276_; 
v_a_2259_ = lean_ctor_get(v___x_2258_, 0);
v_isSharedCheck_2276_ = !lean_is_exclusive(v___x_2258_);
if (v_isSharedCheck_2276_ == 0)
{
v___x_2261_ = v___x_2258_;
v_isShared_2262_ = v_isSharedCheck_2276_;
goto v_resetjp_2260_;
}
else
{
lean_inc(v_a_2259_);
lean_dec(v___x_2258_);
v___x_2261_ = lean_box(0);
v_isShared_2262_ = v_isSharedCheck_2276_;
goto v_resetjp_2260_;
}
v_resetjp_2260_:
{
lean_object* v_fst_2263_; lean_object* v_snd_2264_; lean_object* v___x_2266_; uint8_t v_isShared_2267_; uint8_t v_isSharedCheck_2275_; 
v_fst_2263_ = lean_ctor_get(v_a_2259_, 0);
v_snd_2264_ = lean_ctor_get(v_a_2259_, 1);
v_isSharedCheck_2275_ = !lean_is_exclusive(v_a_2259_);
if (v_isSharedCheck_2275_ == 0)
{
v___x_2266_ = v_a_2259_;
v_isShared_2267_ = v_isSharedCheck_2275_;
goto v_resetjp_2265_;
}
else
{
lean_inc(v_snd_2264_);
lean_inc(v_fst_2263_);
lean_dec(v_a_2259_);
v___x_2266_ = lean_box(0);
v_isShared_2267_ = v_isSharedCheck_2275_;
goto v_resetjp_2265_;
}
v_resetjp_2265_:
{
lean_object* v___x_2268_; lean_object* v___x_2270_; 
v___x_2268_ = l_Array_append___redArg(v_todo_2250_, v_snd_2264_);
lean_dec(v_snd_2264_);
if (v_isShared_2267_ == 0)
{
lean_ctor_set(v___x_2266_, 1, v___x_2268_);
v___x_2270_ = v___x_2266_;
goto v_reusejp_2269_;
}
else
{
lean_object* v_reuseFailAlloc_2274_; 
v_reuseFailAlloc_2274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2274_, 0, v_fst_2263_);
lean_ctor_set(v_reuseFailAlloc_2274_, 1, v___x_2268_);
v___x_2270_ = v_reuseFailAlloc_2274_;
goto v_reusejp_2269_;
}
v_reusejp_2269_:
{
lean_object* v___x_2272_; 
if (v_isShared_2262_ == 0)
{
lean_ctor_set(v___x_2261_, 0, v___x_2270_);
v___x_2272_ = v___x_2261_;
goto v_reusejp_2271_;
}
else
{
lean_object* v_reuseFailAlloc_2273_; 
v_reuseFailAlloc_2273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2273_, 0, v___x_2270_);
v___x_2272_ = v_reuseFailAlloc_2273_;
goto v_reusejp_2271_;
}
v_reusejp_2271_:
{
return v___x_2272_;
}
}
}
}
}
else
{
lean_dec_ref(v_todo_2250_);
return v___x_2258_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_targetPath___lam__0___boxed(lean_object* v_root_2277_, lean_object* v_todo_2278_, lean_object* v_e_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_){
_start:
{
uint8_t v_root_boxed_2285_; lean_object* v_res_2286_; 
v_root_boxed_2285_ = lean_unbox(v_root_2277_);
v_res_2286_ = l_Lean_Meta_LazyDiscrTree_targetPath___lam__0(v_root_boxed_2285_, v_todo_2278_, v_e_2279_, v___y_2280_, v___y_2281_, v___y_2282_, v___y_2283_);
lean_dec(v___y_2283_);
lean_dec_ref(v___y_2282_);
lean_dec(v___y_2281_);
lean_dec_ref(v___y_2280_);
return v_res_2286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_targetPath(lean_object* v_e_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_){
_start:
{
lean_object* v_op_2294_; lean_object* v___x_2295_; lean_object* v_todo_2296_; uint8_t v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; 
v_op_2294_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_targetPath___closed__0));
v___x_2295_ = lean_unsigned_to_nat(8u);
v_todo_2296_ = lean_mk_empty_array_with_capacity(v___x_2295_);
v___x_2297_ = 1;
lean_inc_ref(v_todo_2296_);
v___x_2298_ = lean_array_push(v_todo_2296_, v_e_2288_);
v___x_2299_ = l_Lean_Meta_LazyDiscrTree_buildPath(v_op_2294_, v___x_2297_, v___x_2298_, v_todo_2296_, v_a_2289_, v_a_2290_, v_a_2291_, v_a_2292_);
return v___x_2299_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_targetPath___boxed(lean_object* v_e_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_){
_start:
{
lean_object* v_res_2306_; 
v_res_2306_ = l_Lean_Meta_LazyDiscrTree_targetPath(v_e_2300_, v_a_2301_, v_a_2302_, v_a_2303_, v_a_2304_);
lean_dec(v_a_2304_);
lean_dec_ref(v_a_2303_);
lean_dec(v_a_2302_);
lean_dec_ref(v_a_2301_);
return v_res_2306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0(lean_object* v_tries_2307_, lean_object* v_m_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_){
_start:
{
lean_object* v___x_2314_; lean_object* v___x_2315_; 
v___x_2314_ = lean_st_mk_ref(v_tries_2307_);
lean_inc(v___x_2314_);
v___x_2315_ = lean_apply_6(v_m_2308_, v___x_2314_, v___y_2309_, v___y_2310_, v___y_2311_, v___y_2312_, lean_box(0));
if (lean_obj_tag(v___x_2315_) == 0)
{
lean_object* v_a_2316_; lean_object* v___x_2318_; uint8_t v_isShared_2319_; uint8_t v_isSharedCheck_2325_; 
v_a_2316_ = lean_ctor_get(v___x_2315_, 0);
v_isSharedCheck_2325_ = !lean_is_exclusive(v___x_2315_);
if (v_isSharedCheck_2325_ == 0)
{
v___x_2318_ = v___x_2315_;
v_isShared_2319_ = v_isSharedCheck_2325_;
goto v_resetjp_2317_;
}
else
{
lean_inc(v_a_2316_);
lean_dec(v___x_2315_);
v___x_2318_ = lean_box(0);
v_isShared_2319_ = v_isSharedCheck_2325_;
goto v_resetjp_2317_;
}
v_resetjp_2317_:
{
lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2323_; 
v___x_2320_ = lean_st_ref_get(v___x_2314_);
lean_dec(v___x_2314_);
v___x_2321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2321_, 0, v_a_2316_);
lean_ctor_set(v___x_2321_, 1, v___x_2320_);
if (v_isShared_2319_ == 0)
{
lean_ctor_set(v___x_2318_, 0, v___x_2321_);
v___x_2323_ = v___x_2318_;
goto v_reusejp_2322_;
}
else
{
lean_object* v_reuseFailAlloc_2324_; 
v_reuseFailAlloc_2324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2324_, 0, v___x_2321_);
v___x_2323_ = v_reuseFailAlloc_2324_;
goto v_reusejp_2322_;
}
v_reusejp_2322_:
{
return v___x_2323_;
}
}
}
else
{
lean_object* v_a_2326_; lean_object* v___x_2328_; uint8_t v_isShared_2329_; uint8_t v_isSharedCheck_2333_; 
lean_dec(v___x_2314_);
v_a_2326_ = lean_ctor_get(v___x_2315_, 0);
v_isSharedCheck_2333_ = !lean_is_exclusive(v___x_2315_);
if (v_isSharedCheck_2333_ == 0)
{
v___x_2328_ = v___x_2315_;
v_isShared_2329_ = v_isSharedCheck_2333_;
goto v_resetjp_2327_;
}
else
{
lean_inc(v_a_2326_);
lean_dec(v___x_2315_);
v___x_2328_ = lean_box(0);
v_isShared_2329_ = v_isSharedCheck_2333_;
goto v_resetjp_2327_;
}
v_resetjp_2327_:
{
lean_object* v___x_2331_; 
if (v_isShared_2329_ == 0)
{
v___x_2331_ = v___x_2328_;
goto v_reusejp_2330_;
}
else
{
lean_object* v_reuseFailAlloc_2332_; 
v_reuseFailAlloc_2332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2332_, 0, v_a_2326_);
v___x_2331_ = v_reuseFailAlloc_2332_;
goto v_reusejp_2330_;
}
v_reusejp_2330_:
{
return v___x_2331_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0___boxed(lean_object* v_tries_2334_, lean_object* v_m_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_){
_start:
{
lean_object* v_res_2341_; 
v_res_2341_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0(v_tries_2334_, v_m_2335_, v___y_2336_, v___y_2337_, v___y_2338_, v___y_2339_);
return v_res_2341_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___redArg(lean_object* v_d_2342_, lean_object* v_m_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_){
_start:
{
lean_object* v_tries_2349_; lean_object* v_roots_2350_; lean_object* v___x_2352_; uint8_t v_isShared_2353_; uint8_t v_isSharedCheck_2403_; 
v_tries_2349_ = lean_ctor_get(v_d_2342_, 0);
v_roots_2350_ = lean_ctor_get(v_d_2342_, 1);
v_isSharedCheck_2403_ = !lean_is_exclusive(v_d_2342_);
if (v_isSharedCheck_2403_ == 0)
{
v___x_2352_ = v_d_2342_;
v_isShared_2353_ = v_isSharedCheck_2403_;
goto v_resetjp_2351_;
}
else
{
lean_inc(v_roots_2350_);
lean_inc(v_tries_2349_);
lean_dec(v_d_2342_);
v___x_2352_ = lean_box(0);
v_isShared_2353_ = v_isSharedCheck_2403_;
goto v_resetjp_2351_;
}
v_resetjp_2351_:
{
lean_object* v___y_2355_; lean_object* v___x_2384_; uint8_t v_transparency_2385_; uint8_t v___x_2386_; uint8_t v___x_2387_; 
v___x_2384_ = l_Lean_Meta_Context_config(v_a_2344_);
v_transparency_2385_ = lean_ctor_get_uint8(v___x_2384_, 9);
lean_dec_ref(v___x_2384_);
v___x_2386_ = 2;
v___x_2387_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2385_, v___x_2386_);
if (v___x_2387_ == 0)
{
lean_object* v_keyedConfig_2388_; uint8_t v_trackZetaDelta_2389_; lean_object* v_zetaDeltaSet_2390_; lean_object* v_lctx_2391_; lean_object* v_localInstances_2392_; lean_object* v_defEqCtx_x3f_2393_; lean_object* v_synthPendingDepth_2394_; lean_object* v_customCanUnfoldPredicate_x3f_2395_; uint8_t v_univApprox_2396_; uint8_t v_inTypeClassResolution_2397_; uint8_t v_cacheInferType_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; 
v_keyedConfig_2388_ = lean_ctor_get(v_a_2344_, 0);
v_trackZetaDelta_2389_ = lean_ctor_get_uint8(v_a_2344_, sizeof(void*)*7);
v_zetaDeltaSet_2390_ = lean_ctor_get(v_a_2344_, 1);
v_lctx_2391_ = lean_ctor_get(v_a_2344_, 2);
v_localInstances_2392_ = lean_ctor_get(v_a_2344_, 3);
v_defEqCtx_x3f_2393_ = lean_ctor_get(v_a_2344_, 4);
v_synthPendingDepth_2394_ = lean_ctor_get(v_a_2344_, 5);
v_customCanUnfoldPredicate_x3f_2395_ = lean_ctor_get(v_a_2344_, 6);
v_univApprox_2396_ = lean_ctor_get_uint8(v_a_2344_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2397_ = lean_ctor_get_uint8(v_a_2344_, sizeof(void*)*7 + 2);
v_cacheInferType_2398_ = lean_ctor_get_uint8(v_a_2344_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2388_);
v___x_2399_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2386_, v_keyedConfig_2388_);
lean_inc(v_customCanUnfoldPredicate_x3f_2395_);
lean_inc(v_synthPendingDepth_2394_);
lean_inc(v_defEqCtx_x3f_2393_);
lean_inc_ref(v_localInstances_2392_);
lean_inc_ref(v_lctx_2391_);
lean_inc(v_zetaDeltaSet_2390_);
v___x_2400_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2400_, 0, v___x_2399_);
lean_ctor_set(v___x_2400_, 1, v_zetaDeltaSet_2390_);
lean_ctor_set(v___x_2400_, 2, v_lctx_2391_);
lean_ctor_set(v___x_2400_, 3, v_localInstances_2392_);
lean_ctor_set(v___x_2400_, 4, v_defEqCtx_x3f_2393_);
lean_ctor_set(v___x_2400_, 5, v_synthPendingDepth_2394_);
lean_ctor_set(v___x_2400_, 6, v_customCanUnfoldPredicate_x3f_2395_);
lean_ctor_set_uint8(v___x_2400_, sizeof(void*)*7, v_trackZetaDelta_2389_);
lean_ctor_set_uint8(v___x_2400_, sizeof(void*)*7 + 1, v_univApprox_2396_);
lean_ctor_set_uint8(v___x_2400_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2397_);
lean_ctor_set_uint8(v___x_2400_, sizeof(void*)*7 + 3, v_cacheInferType_2398_);
lean_inc(v_a_2347_);
lean_inc_ref(v_a_2346_);
lean_inc(v_a_2345_);
v___x_2401_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0(v_tries_2349_, v_m_2343_, v___x_2400_, v_a_2345_, v_a_2346_, v_a_2347_);
v___y_2355_ = v___x_2401_;
goto v___jp_2354_;
}
else
{
lean_object* v___x_2402_; 
lean_inc(v_a_2347_);
lean_inc_ref(v_a_2346_);
lean_inc(v_a_2345_);
lean_inc_ref(v_a_2344_);
v___x_2402_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0(v_tries_2349_, v_m_2343_, v_a_2344_, v_a_2345_, v_a_2346_, v_a_2347_);
v___y_2355_ = v___x_2402_;
goto v___jp_2354_;
}
v___jp_2354_:
{
if (lean_obj_tag(v___y_2355_) == 0)
{
lean_object* v_a_2356_; lean_object* v___x_2358_; uint8_t v_isShared_2359_; uint8_t v_isSharedCheck_2375_; 
v_a_2356_ = lean_ctor_get(v___y_2355_, 0);
v_isSharedCheck_2375_ = !lean_is_exclusive(v___y_2355_);
if (v_isSharedCheck_2375_ == 0)
{
v___x_2358_ = v___y_2355_;
v_isShared_2359_ = v_isSharedCheck_2375_;
goto v_resetjp_2357_;
}
else
{
lean_inc(v_a_2356_);
lean_dec(v___y_2355_);
v___x_2358_ = lean_box(0);
v_isShared_2359_ = v_isSharedCheck_2375_;
goto v_resetjp_2357_;
}
v_resetjp_2357_:
{
lean_object* v_fst_2360_; lean_object* v_snd_2361_; lean_object* v___x_2363_; uint8_t v_isShared_2364_; uint8_t v_isSharedCheck_2374_; 
v_fst_2360_ = lean_ctor_get(v_a_2356_, 0);
v_snd_2361_ = lean_ctor_get(v_a_2356_, 1);
v_isSharedCheck_2374_ = !lean_is_exclusive(v_a_2356_);
if (v_isSharedCheck_2374_ == 0)
{
v___x_2363_ = v_a_2356_;
v_isShared_2364_ = v_isSharedCheck_2374_;
goto v_resetjp_2362_;
}
else
{
lean_inc(v_snd_2361_);
lean_inc(v_fst_2360_);
lean_dec(v_a_2356_);
v___x_2363_ = lean_box(0);
v_isShared_2364_ = v_isSharedCheck_2374_;
goto v_resetjp_2362_;
}
v_resetjp_2362_:
{
lean_object* v___x_2366_; 
if (v_isShared_2353_ == 0)
{
lean_ctor_set(v___x_2352_, 0, v_snd_2361_);
v___x_2366_ = v___x_2352_;
goto v_reusejp_2365_;
}
else
{
lean_object* v_reuseFailAlloc_2373_; 
v_reuseFailAlloc_2373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2373_, 0, v_snd_2361_);
lean_ctor_set(v_reuseFailAlloc_2373_, 1, v_roots_2350_);
v___x_2366_ = v_reuseFailAlloc_2373_;
goto v_reusejp_2365_;
}
v_reusejp_2365_:
{
lean_object* v___x_2368_; 
if (v_isShared_2364_ == 0)
{
lean_ctor_set(v___x_2363_, 1, v___x_2366_);
v___x_2368_ = v___x_2363_;
goto v_reusejp_2367_;
}
else
{
lean_object* v_reuseFailAlloc_2372_; 
v_reuseFailAlloc_2372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2372_, 0, v_fst_2360_);
lean_ctor_set(v_reuseFailAlloc_2372_, 1, v___x_2366_);
v___x_2368_ = v_reuseFailAlloc_2372_;
goto v_reusejp_2367_;
}
v_reusejp_2367_:
{
lean_object* v___x_2370_; 
if (v_isShared_2359_ == 0)
{
lean_ctor_set(v___x_2358_, 0, v___x_2368_);
v___x_2370_ = v___x_2358_;
goto v_reusejp_2369_;
}
else
{
lean_object* v_reuseFailAlloc_2371_; 
v_reuseFailAlloc_2371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2371_, 0, v___x_2368_);
v___x_2370_ = v_reuseFailAlloc_2371_;
goto v_reusejp_2369_;
}
v_reusejp_2369_:
{
return v___x_2370_;
}
}
}
}
}
}
else
{
lean_object* v_a_2376_; lean_object* v___x_2378_; uint8_t v_isShared_2379_; uint8_t v_isSharedCheck_2383_; 
lean_del_object(v___x_2352_);
lean_dec_ref(v_roots_2350_);
v_a_2376_ = lean_ctor_get(v___y_2355_, 0);
v_isSharedCheck_2383_ = !lean_is_exclusive(v___y_2355_);
if (v_isSharedCheck_2383_ == 0)
{
v___x_2378_ = v___y_2355_;
v_isShared_2379_ = v_isSharedCheck_2383_;
goto v_resetjp_2377_;
}
else
{
lean_inc(v_a_2376_);
lean_dec(v___y_2355_);
v___x_2378_ = lean_box(0);
v_isShared_2379_ = v_isSharedCheck_2383_;
goto v_resetjp_2377_;
}
v_resetjp_2377_:
{
lean_object* v___x_2381_; 
if (v_isShared_2379_ == 0)
{
v___x_2381_ = v___x_2378_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v_a_2376_);
v___x_2381_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
return v___x_2381_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___redArg___boxed(lean_object* v_d_2404_, lean_object* v_m_2405_, lean_object* v_a_2406_, lean_object* v_a_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_){
_start:
{
lean_object* v_res_2411_; 
v_res_2411_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_d_2404_, v_m_2405_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
lean_dec(v_a_2409_);
lean_dec_ref(v_a_2408_);
lean_dec(v_a_2407_);
lean_dec_ref(v_a_2406_);
return v_res_2411_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch(lean_object* v_00_u03b1_2412_, lean_object* v_00_u03b2_2413_, lean_object* v_d_2414_, lean_object* v_m_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_, lean_object* v_a_2419_){
_start:
{
lean_object* v___x_2421_; 
v___x_2421_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_d_2414_, v_m_2415_, v_a_2416_, v_a_2417_, v_a_2418_, v_a_2419_);
return v___x_2421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___boxed(lean_object* v_00_u03b1_2422_, lean_object* v_00_u03b2_2423_, lean_object* v_d_2424_, lean_object* v_m_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_){
_start:
{
lean_object* v_res_2431_; 
v_res_2431_ = l_Lean_Meta_LazyDiscrTree_runMatch(v_00_u03b1_2422_, v_00_u03b2_2423_, v_d_2424_, v_m_2425_, v_a_2426_, v_a_2427_, v_a_2428_, v_a_2429_);
lean_dec(v_a_2429_);
lean_dec_ref(v_a_2428_);
lean_dec(v_a_2427_);
lean_dec_ref(v_a_2426_);
return v_res_2431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_setTrie___redArg(lean_object* v_i_2432_, lean_object* v_v_2433_, lean_object* v_a_2434_){
_start:
{
lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; 
v___x_2436_ = lean_st_ref_take(v_a_2434_);
v___x_2437_ = lean_box(0);
v___x_2438_ = lean_array_set(v___x_2436_, v_i_2432_, v_v_2433_);
v___x_2439_ = lean_st_ref_put(v_a_2434_, v___x_2438_);
v___x_2440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2440_, 0, v___x_2437_);
return v___x_2440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_setTrie___redArg___boxed(lean_object* v_i_2441_, lean_object* v_v_2442_, lean_object* v_a_2443_, lean_object* v_a_2444_){
_start:
{
lean_object* v_res_2445_; 
v_res_2445_ = l_Lean_Meta_LazyDiscrTree_setTrie___redArg(v_i_2441_, v_v_2442_, v_a_2443_);
lean_dec(v_a_2443_);
lean_dec(v_i_2441_);
return v_res_2445_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_setTrie(lean_object* v_00_u03b1_2446_, lean_object* v_i_2447_, lean_object* v_v_2448_, lean_object* v_a_2449_, lean_object* v_a_2450_, lean_object* v_a_2451_, lean_object* v_a_2452_, lean_object* v_a_2453_){
_start:
{
lean_object* v___x_2455_; 
v___x_2455_ = l_Lean_Meta_LazyDiscrTree_setTrie___redArg(v_i_2447_, v_v_2448_, v_a_2449_);
return v___x_2455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_setTrie___boxed(lean_object* v_00_u03b1_2456_, lean_object* v_i_2457_, lean_object* v_v_2458_, lean_object* v_a_2459_, lean_object* v_a_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_, lean_object* v_a_2463_, lean_object* v_a_2464_){
_start:
{
lean_object* v_res_2465_; 
v_res_2465_ = l_Lean_Meta_LazyDiscrTree_setTrie(v_00_u03b1_2456_, v_i_2457_, v_v_2458_, v_a_2459_, v_a_2460_, v_a_2461_, v_a_2462_, v_a_2463_);
lean_dec(v_a_2463_);
lean_dec_ref(v_a_2462_);
lean_dec(v_a_2461_);
lean_dec_ref(v_a_2460_);
lean_dec(v_a_2459_);
lean_dec(v_i_2457_);
return v_res_2465_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___redArg___lam__0(lean_object* v_e_2466_, lean_object* v_a_2467_){
_start:
{
lean_object* v_sz_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; 
v_sz_2468_ = lean_array_get_size(v_a_2467_);
v___x_2469_ = lean_unsigned_to_nat(0u);
v___x_2470_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_2471_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_2472_ = lean_unsigned_to_nat(1u);
v___x_2473_ = lean_mk_empty_array_with_capacity(v___x_2472_);
v___x_2474_ = lean_array_push(v___x_2473_, v_e_2466_);
v___x_2475_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2475_, 0, v___x_2470_);
lean_ctor_set(v___x_2475_, 1, v___x_2469_);
lean_ctor_set(v___x_2475_, 2, v___x_2471_);
lean_ctor_set(v___x_2475_, 3, v___x_2474_);
v___x_2476_ = lean_array_push(v_a_2467_, v___x_2475_);
v___x_2477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2477_, 0, v_sz_2468_);
lean_ctor_set(v___x_2477_, 1, v___x_2476_);
return v___x_2477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___redArg(lean_object* v_inst_2478_, lean_object* v_e_2479_){
_start:
{
lean_object* v_modifyGet_2480_; lean_object* v___f_2481_; lean_object* v___x_2482_; 
v_modifyGet_2480_ = lean_ctor_get(v_inst_2478_, 2);
lean_inc(v_modifyGet_2480_);
lean_dec_ref(v_inst_2478_);
v___f_2481_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_newTrie___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2481_, 0, v_e_2479_);
v___x_2482_ = lean_apply_2(v_modifyGet_2480_, lean_box(0), v___f_2481_);
return v___x_2482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie(lean_object* v_m_2483_, lean_object* v_00_u03b1_2484_, lean_object* v_inst_2485_, lean_object* v_inst_2486_, lean_object* v_e_2487_){
_start:
{
lean_object* v___x_2488_; 
v___x_2488_ = l_Lean_Meta_LazyDiscrTree_newTrie___redArg(v_inst_2486_, v_e_2487_);
return v___x_2488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___boxed(lean_object* v_m_2489_, lean_object* v_00_u03b1_2490_, lean_object* v_inst_2491_, lean_object* v_inst_2492_, lean_object* v_e_2493_){
_start:
{
lean_object* v_res_2494_; 
v_res_2494_ = l_Lean_Meta_LazyDiscrTree_newTrie(v_m_2489_, v_00_u03b1_2490_, v_inst_2491_, v_inst_2492_, v_e_2493_);
lean_dec_ref(v_inst_2491_);
return v_res_2494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(lean_object* v_i_2495_, lean_object* v_e_2496_, lean_object* v_a_2497_){
_start:
{
lean_object* v___x_2499_; lean_object* v_fst_2501_; lean_object* v_snd_2502_; lean_object* v___x_2505_; lean_object* v___x_2506_; uint8_t v___x_2507_; 
v___x_2499_ = lean_st_ref_take(v_a_2497_);
v___x_2505_ = lean_box(0);
v___x_2506_ = lean_array_get_size(v___x_2499_);
v___x_2507_ = lean_nat_dec_lt(v_i_2495_, v___x_2506_);
if (v___x_2507_ == 0)
{
lean_dec_ref(v_e_2496_);
v_fst_2501_ = v___x_2505_;
v_snd_2502_ = v___x_2499_;
goto v___jp_2500_;
}
else
{
lean_object* v_v_2508_; lean_object* v_xs_x27_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; 
v_v_2508_ = lean_array_fget(v___x_2499_, v_i_2495_);
v_xs_x27_2509_ = lean_array_fset(v___x_2499_, v_i_2495_, v___x_2505_);
v___x_2510_ = l_Lean_Meta_LazyDiscrTree_Trie_pushPending___redArg(v_v_2508_, v_e_2496_);
v___x_2511_ = lean_array_fset(v_xs_x27_2509_, v_i_2495_, v___x_2510_);
v_fst_2501_ = v___x_2505_;
v_snd_2502_ = v___x_2511_;
goto v___jp_2500_;
}
v___jp_2500_:
{
lean_object* v___x_2503_; lean_object* v___x_2504_; 
v___x_2503_ = lean_st_ref_put(v_a_2497_, v_snd_2502_);
v___x_2504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2504_, 0, v_fst_2501_);
return v___x_2504_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg___boxed(lean_object* v_i_2512_, lean_object* v_e_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_){
_start:
{
lean_object* v_res_2516_; 
v_res_2516_ = l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(v_i_2512_, v_e_2513_, v_a_2514_);
lean_dec(v_a_2514_);
lean_dec(v_i_2512_);
return v_res_2516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie(lean_object* v_00_u03b1_2517_, lean_object* v_i_2518_, lean_object* v_e_2519_, lean_object* v_a_2520_, lean_object* v_a_2521_, lean_object* v_a_2522_, lean_object* v_a_2523_, lean_object* v_a_2524_){
_start:
{
lean_object* v___x_2526_; 
v___x_2526_ = l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(v_i_2518_, v_e_2519_, v_a_2520_);
return v___x_2526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___boxed(lean_object* v_00_u03b1_2527_, lean_object* v_i_2528_, lean_object* v_e_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_){
_start:
{
lean_object* v_res_2536_; 
v_res_2536_ = l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie(v_00_u03b1_2527_, v_i_2528_, v_e_2529_, v_a_2530_, v_a_2531_, v_a_2532_, v_a_2533_, v_a_2534_);
lean_dec(v_a_2534_);
lean_dec_ref(v_a_2533_);
lean_dec(v_a_2532_);
lean_dec_ref(v_a_2531_);
lean_dec(v_a_2530_);
lean_dec(v_i_2528_);
return v_res_2536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___lam__0(lean_object* v_x_2537_, lean_object* v___y_2538_, lean_object* v___y_2539_, lean_object* v___y_2540_, lean_object* v___y_2541_, lean_object* v___y_2542_){
_start:
{
lean_object* v___x_2544_; 
lean_inc(v___y_2538_);
v___x_2544_ = lean_apply_6(v_x_2537_, v___y_2538_, v___y_2539_, v___y_2540_, v___y_2541_, v___y_2542_, lean_box(0));
return v___x_2544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___lam__0___boxed(lean_object* v_x_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_){
_start:
{
lean_object* v_res_2552_; 
v_res_2552_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___lam__0(v_x_2545_, v___y_2546_, v___y_2547_, v___y_2548_, v___y_2549_, v___y_2550_);
lean_dec(v___y_2546_);
return v_res_2552_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg(lean_object* v_lctx_2553_, lean_object* v_localInsts_2554_, lean_object* v_x_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_){
_start:
{
lean_object* v___f_2562_; lean_object* v___x_2563_; 
lean_inc(v___y_2556_);
v___f_2562_ = lean_alloc_closure((void*)(l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2562_, 0, v_x_2555_);
lean_closure_set(v___f_2562_, 1, v___y_2556_);
v___x_2563_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_2553_, v_localInsts_2554_, v___f_2562_, v___y_2557_, v___y_2558_, v___y_2559_, v___y_2560_);
if (lean_obj_tag(v___x_2563_) == 0)
{
return v___x_2563_;
}
else
{
lean_object* v_a_2564_; lean_object* v___x_2566_; uint8_t v_isShared_2567_; uint8_t v_isSharedCheck_2571_; 
v_a_2564_ = lean_ctor_get(v___x_2563_, 0);
v_isSharedCheck_2571_ = !lean_is_exclusive(v___x_2563_);
if (v_isSharedCheck_2571_ == 0)
{
v___x_2566_ = v___x_2563_;
v_isShared_2567_ = v_isSharedCheck_2571_;
goto v_resetjp_2565_;
}
else
{
lean_inc(v_a_2564_);
lean_dec(v___x_2563_);
v___x_2566_ = lean_box(0);
v_isShared_2567_ = v_isSharedCheck_2571_;
goto v_resetjp_2565_;
}
v_resetjp_2565_:
{
lean_object* v___x_2569_; 
if (v_isShared_2567_ == 0)
{
v___x_2569_ = v___x_2566_;
goto v_reusejp_2568_;
}
else
{
lean_object* v_reuseFailAlloc_2570_; 
v_reuseFailAlloc_2570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2570_, 0, v_a_2564_);
v___x_2569_ = v_reuseFailAlloc_2570_;
goto v_reusejp_2568_;
}
v_reusejp_2568_:
{
return v___x_2569_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___boxed(lean_object* v_lctx_2572_, lean_object* v_localInsts_2573_, lean_object* v_x_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_){
_start:
{
lean_object* v_res_2581_; 
v_res_2581_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg(v_lctx_2572_, v_localInsts_2573_, v_x_2574_, v___y_2575_, v___y_2576_, v___y_2577_, v___y_2578_, v___y_2579_);
lean_dec(v___y_2579_);
lean_dec_ref(v___y_2578_);
lean_dec(v___y_2577_);
lean_dec_ref(v___y_2576_);
lean_dec(v___y_2575_);
return v_res_2581_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0(lean_object* v_00_u03b1_2582_, lean_object* v_00_u03b1_2583_, lean_object* v_lctx_2584_, lean_object* v_localInsts_2585_, lean_object* v_x_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_){
_start:
{
lean_object* v___x_2593_; 
v___x_2593_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg(v_lctx_2584_, v_localInsts_2585_, v_x_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_);
return v___x_2593_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___boxed(lean_object* v_00_u03b1_2594_, lean_object* v_00_u03b1_2595_, lean_object* v_lctx_2596_, lean_object* v_localInsts_2597_, lean_object* v_x_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_){
_start:
{
lean_object* v_res_2605_; 
v_res_2605_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0(v_00_u03b1_2594_, v_00_u03b1_2595_, v_lctx_2596_, v_localInsts_2597_, v_x_2598_, v___y_2599_, v___y_2600_, v___y_2601_, v___y_2602_, v___y_2603_);
lean_dec(v___y_2603_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec_ref(v___y_2600_);
lean_dec(v___y_2599_);
return v_res_2605_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(lean_object* v_e_2606_, lean_object* v___y_2607_){
_start:
{
lean_object* v___x_2609_; lean_object* v_sz_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; 
v___x_2609_ = lean_st_ref_take(v___y_2607_);
v_sz_2610_ = lean_array_get_size(v___x_2609_);
v___x_2611_ = lean_unsigned_to_nat(0u);
v___x_2612_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_2613_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_2614_ = lean_unsigned_to_nat(1u);
v___x_2615_ = lean_mk_empty_array_with_capacity(v___x_2614_);
v___x_2616_ = lean_array_push(v___x_2615_, v_e_2606_);
v___x_2617_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2617_, 0, v___x_2612_);
lean_ctor_set(v___x_2617_, 1, v___x_2611_);
lean_ctor_set(v___x_2617_, 2, v___x_2613_);
lean_ctor_set(v___x_2617_, 3, v___x_2616_);
v___x_2618_ = lean_array_push(v___x_2609_, v___x_2617_);
v___x_2619_ = lean_st_ref_put(v___y_2607_, v___x_2618_);
v___x_2620_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2620_, 0, v_sz_2610_);
return v___x_2620_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg___boxed(lean_object* v_e_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_){
_start:
{
lean_object* v_res_2624_; 
v_res_2624_ = l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(v_e_2621_, v___y_2622_);
lean_dec(v___y_2622_);
return v_res_2624_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2(lean_object* v_00_u03b1_2625_, lean_object* v_e_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_){
_start:
{
lean_object* v___x_2633_; 
v___x_2633_ = l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(v_e_2626_, v___y_2627_);
return v___x_2633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___boxed(lean_object* v_00_u03b1_2634_, lean_object* v_e_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_){
_start:
{
lean_object* v_res_2642_; 
v_res_2642_ = l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2(v_00_u03b1_2634_, v_e_2635_, v___y_2636_, v___y_2637_, v___y_2638_, v___y_2639_, v___y_2640_);
lean_dec(v___y_2640_);
lean_dec_ref(v___y_2639_);
lean_dec(v___y_2638_);
lean_dec_ref(v___y_2637_);
lean_dec(v___y_2636_);
return v_res_2642_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___lam__0(uint8_t v___x_2643_, lean_object* v_todo_2644_, lean_object* v_e_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_){
_start:
{
lean_object* v___x_2652_; 
v___x_2652_ = l_Lean_Meta_LazyDiscrTree_pushArgs(v___x_2643_, v_todo_2644_, v_e_2645_, v___y_2647_, v___y_2648_, v___y_2649_, v___y_2650_);
return v___x_2652_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___lam__0___boxed(lean_object* v___x_2653_, lean_object* v_todo_2654_, lean_object* v_e_2655_, lean_object* v___y_2656_, lean_object* v___y_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_){
_start:
{
uint8_t v___x_3423__boxed_2662_; lean_object* v_res_2663_; 
v___x_3423__boxed_2662_ = lean_unbox(v___x_2653_);
v_res_2663_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___lam__0(v___x_3423__boxed_2662_, v_todo_2654_, v_e_2655_, v___y_2656_, v___y_2657_, v___y_2658_, v___y_2659_, v___y_2660_);
lean_dec(v___y_2660_);
lean_dec_ref(v___y_2659_);
lean_dec(v___y_2658_);
lean_dec_ref(v___y_2657_);
lean_dec(v___y_2656_);
return v_res_2663_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6___redArg(lean_object* v_a_2664_, lean_object* v_b_2665_, lean_object* v_x_2666_){
_start:
{
if (lean_obj_tag(v_x_2666_) == 0)
{
lean_dec(v_b_2665_);
lean_dec(v_a_2664_);
return v_x_2666_;
}
else
{
lean_object* v_key_2667_; lean_object* v_value_2668_; lean_object* v_tail_2669_; lean_object* v___x_2671_; uint8_t v_isShared_2672_; uint8_t v_isSharedCheck_2681_; 
v_key_2667_ = lean_ctor_get(v_x_2666_, 0);
v_value_2668_ = lean_ctor_get(v_x_2666_, 1);
v_tail_2669_ = lean_ctor_get(v_x_2666_, 2);
v_isSharedCheck_2681_ = !lean_is_exclusive(v_x_2666_);
if (v_isSharedCheck_2681_ == 0)
{
v___x_2671_ = v_x_2666_;
v_isShared_2672_ = v_isSharedCheck_2681_;
goto v_resetjp_2670_;
}
else
{
lean_inc(v_tail_2669_);
lean_inc(v_value_2668_);
lean_inc(v_key_2667_);
lean_dec(v_x_2666_);
v___x_2671_ = lean_box(0);
v_isShared_2672_ = v_isSharedCheck_2681_;
goto v_resetjp_2670_;
}
v_resetjp_2670_:
{
uint8_t v___x_2673_; 
v___x_2673_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_key_2667_, v_a_2664_);
if (v___x_2673_ == 0)
{
lean_object* v___x_2674_; lean_object* v___x_2676_; 
v___x_2674_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6___redArg(v_a_2664_, v_b_2665_, v_tail_2669_);
if (v_isShared_2672_ == 0)
{
lean_ctor_set(v___x_2671_, 2, v___x_2674_);
v___x_2676_ = v___x_2671_;
goto v_reusejp_2675_;
}
else
{
lean_object* v_reuseFailAlloc_2677_; 
v_reuseFailAlloc_2677_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2677_, 0, v_key_2667_);
lean_ctor_set(v_reuseFailAlloc_2677_, 1, v_value_2668_);
lean_ctor_set(v_reuseFailAlloc_2677_, 2, v___x_2674_);
v___x_2676_ = v_reuseFailAlloc_2677_;
goto v_reusejp_2675_;
}
v_reusejp_2675_:
{
return v___x_2676_;
}
}
else
{
lean_object* v___x_2679_; 
lean_dec(v_value_2668_);
lean_dec(v_key_2667_);
if (v_isShared_2672_ == 0)
{
lean_ctor_set(v___x_2671_, 1, v_b_2665_);
lean_ctor_set(v___x_2671_, 0, v_a_2664_);
v___x_2679_ = v___x_2671_;
goto v_reusejp_2678_;
}
else
{
lean_object* v_reuseFailAlloc_2680_; 
v_reuseFailAlloc_2680_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2680_, 0, v_a_2664_);
lean_ctor_set(v_reuseFailAlloc_2680_, 1, v_b_2665_);
lean_ctor_set(v_reuseFailAlloc_2680_, 2, v_tail_2669_);
v___x_2679_ = v_reuseFailAlloc_2680_;
goto v_reusejp_2678_;
}
v_reusejp_2678_:
{
return v___x_2679_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg(lean_object* v_a_2682_, lean_object* v_x_2683_){
_start:
{
if (lean_obj_tag(v_x_2683_) == 0)
{
uint8_t v___x_2684_; 
v___x_2684_ = 0;
return v___x_2684_;
}
else
{
lean_object* v_key_2685_; lean_object* v_tail_2686_; uint8_t v___x_2687_; 
v_key_2685_ = lean_ctor_get(v_x_2683_, 0);
v_tail_2686_ = lean_ctor_get(v_x_2683_, 2);
v___x_2687_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_key_2685_, v_a_2682_);
if (v___x_2687_ == 0)
{
v_x_2683_ = v_tail_2686_;
goto _start;
}
else
{
return v___x_2687_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg___boxed(lean_object* v_a_2689_, lean_object* v_x_2690_){
_start:
{
uint8_t v_res_2691_; lean_object* v_r_2692_; 
v_res_2691_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg(v_a_2689_, v_x_2690_);
lean_dec(v_x_2690_);
lean_dec(v_a_2689_);
v_r_2692_ = lean_box(v_res_2691_);
return v_r_2692_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6_spec__7___redArg(lean_object* v_x_2693_, lean_object* v_x_2694_){
_start:
{
if (lean_obj_tag(v_x_2694_) == 0)
{
return v_x_2693_;
}
else
{
lean_object* v_key_2695_; lean_object* v_value_2696_; lean_object* v_tail_2697_; lean_object* v___x_2699_; uint8_t v_isShared_2700_; uint8_t v_isSharedCheck_2720_; 
v_key_2695_ = lean_ctor_get(v_x_2694_, 0);
v_value_2696_ = lean_ctor_get(v_x_2694_, 1);
v_tail_2697_ = lean_ctor_get(v_x_2694_, 2);
v_isSharedCheck_2720_ = !lean_is_exclusive(v_x_2694_);
if (v_isSharedCheck_2720_ == 0)
{
v___x_2699_ = v_x_2694_;
v_isShared_2700_ = v_isSharedCheck_2720_;
goto v_resetjp_2698_;
}
else
{
lean_inc(v_tail_2697_);
lean_inc(v_value_2696_);
lean_inc(v_key_2695_);
lean_dec(v_x_2694_);
v___x_2699_ = lean_box(0);
v_isShared_2700_ = v_isSharedCheck_2720_;
goto v_resetjp_2698_;
}
v_resetjp_2698_:
{
lean_object* v___x_2701_; uint64_t v___x_2702_; uint64_t v___x_2703_; uint64_t v___x_2704_; uint64_t v_fold_2705_; uint64_t v___x_2706_; uint64_t v___x_2707_; uint64_t v___x_2708_; size_t v___x_2709_; size_t v___x_2710_; size_t v___x_2711_; size_t v___x_2712_; size_t v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2716_; 
v___x_2701_ = lean_array_get_size(v_x_2693_);
v___x_2702_ = l_Lean_Meta_LazyDiscrTree_Key_hash(v_key_2695_);
v___x_2703_ = 32ULL;
v___x_2704_ = lean_uint64_shift_right(v___x_2702_, v___x_2703_);
v_fold_2705_ = lean_uint64_xor(v___x_2702_, v___x_2704_);
v___x_2706_ = 16ULL;
v___x_2707_ = lean_uint64_shift_right(v_fold_2705_, v___x_2706_);
v___x_2708_ = lean_uint64_xor(v_fold_2705_, v___x_2707_);
v___x_2709_ = lean_uint64_to_usize(v___x_2708_);
v___x_2710_ = lean_usize_of_nat(v___x_2701_);
v___x_2711_ = ((size_t)1ULL);
v___x_2712_ = lean_usize_sub(v___x_2710_, v___x_2711_);
v___x_2713_ = lean_usize_land(v___x_2709_, v___x_2712_);
v___x_2714_ = lean_array_uget_borrowed(v_x_2693_, v___x_2713_);
lean_inc(v___x_2714_);
if (v_isShared_2700_ == 0)
{
lean_ctor_set(v___x_2699_, 2, v___x_2714_);
v___x_2716_ = v___x_2699_;
goto v_reusejp_2715_;
}
else
{
lean_object* v_reuseFailAlloc_2719_; 
v_reuseFailAlloc_2719_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2719_, 0, v_key_2695_);
lean_ctor_set(v_reuseFailAlloc_2719_, 1, v_value_2696_);
lean_ctor_set(v_reuseFailAlloc_2719_, 2, v___x_2714_);
v___x_2716_ = v_reuseFailAlloc_2719_;
goto v_reusejp_2715_;
}
v_reusejp_2715_:
{
lean_object* v___x_2717_; 
v___x_2717_ = lean_array_uset(v_x_2693_, v___x_2713_, v___x_2716_);
v_x_2693_ = v___x_2717_;
v_x_2694_ = v_tail_2697_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6___redArg(lean_object* v_i_2721_, lean_object* v_source_2722_, lean_object* v_target_2723_){
_start:
{
lean_object* v___x_2724_; uint8_t v___x_2725_; 
v___x_2724_ = lean_array_get_size(v_source_2722_);
v___x_2725_ = lean_nat_dec_lt(v_i_2721_, v___x_2724_);
if (v___x_2725_ == 0)
{
lean_dec_ref(v_source_2722_);
lean_dec(v_i_2721_);
return v_target_2723_;
}
else
{
lean_object* v_es_2726_; lean_object* v___x_2727_; lean_object* v_source_2728_; lean_object* v_target_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; 
v_es_2726_ = lean_array_fget(v_source_2722_, v_i_2721_);
v___x_2727_ = lean_box(0);
v_source_2728_ = lean_array_fset(v_source_2722_, v_i_2721_, v___x_2727_);
v_target_2729_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6_spec__7___redArg(v_target_2723_, v_es_2726_);
v___x_2730_ = lean_unsigned_to_nat(1u);
v___x_2731_ = lean_nat_add(v_i_2721_, v___x_2730_);
lean_dec(v_i_2721_);
v_i_2721_ = v___x_2731_;
v_source_2722_ = v_source_2728_;
v_target_2723_ = v_target_2729_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5___redArg(lean_object* v_data_2733_){
_start:
{
lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v_nbuckets_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; 
v___x_2734_ = lean_array_get_size(v_data_2733_);
v___x_2735_ = lean_unsigned_to_nat(2u);
v_nbuckets_2736_ = lean_nat_mul(v___x_2734_, v___x_2735_);
v___x_2737_ = lean_unsigned_to_nat(0u);
v___x_2738_ = lean_box(0);
v___x_2739_ = lean_mk_array(v_nbuckets_2736_, v___x_2738_);
v___x_2740_ = lean_array_propagate_mark(v_data_2733_, v___x_2739_);
v___x_2741_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6___redArg(v___x_2737_, v_data_2733_, v___x_2740_);
return v___x_2741_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3___redArg(lean_object* v_m_2742_, lean_object* v_a_2743_, lean_object* v_b_2744_){
_start:
{
lean_object* v_size_2745_; lean_object* v_buckets_2746_; lean_object* v___x_2748_; uint8_t v_isShared_2749_; uint8_t v_isSharedCheck_2789_; 
v_size_2745_ = lean_ctor_get(v_m_2742_, 0);
v_buckets_2746_ = lean_ctor_get(v_m_2742_, 1);
v_isSharedCheck_2789_ = !lean_is_exclusive(v_m_2742_);
if (v_isSharedCheck_2789_ == 0)
{
v___x_2748_ = v_m_2742_;
v_isShared_2749_ = v_isSharedCheck_2789_;
goto v_resetjp_2747_;
}
else
{
lean_inc(v_buckets_2746_);
lean_inc(v_size_2745_);
lean_dec(v_m_2742_);
v___x_2748_ = lean_box(0);
v_isShared_2749_ = v_isSharedCheck_2789_;
goto v_resetjp_2747_;
}
v_resetjp_2747_:
{
lean_object* v___x_2750_; uint64_t v___x_2751_; uint64_t v___x_2752_; uint64_t v___x_2753_; uint64_t v_fold_2754_; uint64_t v___x_2755_; uint64_t v___x_2756_; uint64_t v___x_2757_; size_t v___x_2758_; size_t v___x_2759_; size_t v___x_2760_; size_t v___x_2761_; size_t v___x_2762_; lean_object* v_bkt_2763_; uint8_t v___x_2764_; 
v___x_2750_ = lean_array_get_size(v_buckets_2746_);
v___x_2751_ = l_Lean_Meta_LazyDiscrTree_Key_hash(v_a_2743_);
v___x_2752_ = 32ULL;
v___x_2753_ = lean_uint64_shift_right(v___x_2751_, v___x_2752_);
v_fold_2754_ = lean_uint64_xor(v___x_2751_, v___x_2753_);
v___x_2755_ = 16ULL;
v___x_2756_ = lean_uint64_shift_right(v_fold_2754_, v___x_2755_);
v___x_2757_ = lean_uint64_xor(v_fold_2754_, v___x_2756_);
v___x_2758_ = lean_uint64_to_usize(v___x_2757_);
v___x_2759_ = lean_usize_of_nat(v___x_2750_);
v___x_2760_ = ((size_t)1ULL);
v___x_2761_ = lean_usize_sub(v___x_2759_, v___x_2760_);
v___x_2762_ = lean_usize_land(v___x_2758_, v___x_2761_);
v_bkt_2763_ = lean_array_uget_borrowed(v_buckets_2746_, v___x_2762_);
v___x_2764_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg(v_a_2743_, v_bkt_2763_);
if (v___x_2764_ == 0)
{
lean_object* v___x_2765_; lean_object* v_size_x27_2766_; lean_object* v___x_2767_; lean_object* v_buckets_x27_2768_; lean_object* v___x_2769_; lean_object* v___x_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; uint8_t v___x_2774_; 
v___x_2765_ = lean_unsigned_to_nat(1u);
v_size_x27_2766_ = lean_nat_add(v_size_2745_, v___x_2765_);
lean_dec(v_size_2745_);
lean_inc(v_bkt_2763_);
v___x_2767_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2767_, 0, v_a_2743_);
lean_ctor_set(v___x_2767_, 1, v_b_2744_);
lean_ctor_set(v___x_2767_, 2, v_bkt_2763_);
v_buckets_x27_2768_ = lean_array_uset(v_buckets_2746_, v___x_2762_, v___x_2767_);
v___x_2769_ = lean_unsigned_to_nat(4u);
v___x_2770_ = lean_nat_mul(v_size_x27_2766_, v___x_2769_);
v___x_2771_ = lean_unsigned_to_nat(3u);
v___x_2772_ = lean_nat_div(v___x_2770_, v___x_2771_);
lean_dec(v___x_2770_);
v___x_2773_ = lean_array_get_size(v_buckets_x27_2768_);
v___x_2774_ = lean_nat_dec_le(v___x_2772_, v___x_2773_);
lean_dec(v___x_2772_);
if (v___x_2774_ == 0)
{
lean_object* v_val_2775_; lean_object* v___x_2777_; 
v_val_2775_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5___redArg(v_buckets_x27_2768_);
if (v_isShared_2749_ == 0)
{
lean_ctor_set(v___x_2748_, 1, v_val_2775_);
lean_ctor_set(v___x_2748_, 0, v_size_x27_2766_);
v___x_2777_ = v___x_2748_;
goto v_reusejp_2776_;
}
else
{
lean_object* v_reuseFailAlloc_2778_; 
v_reuseFailAlloc_2778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2778_, 0, v_size_x27_2766_);
lean_ctor_set(v_reuseFailAlloc_2778_, 1, v_val_2775_);
v___x_2777_ = v_reuseFailAlloc_2778_;
goto v_reusejp_2776_;
}
v_reusejp_2776_:
{
return v___x_2777_;
}
}
else
{
lean_object* v___x_2780_; 
if (v_isShared_2749_ == 0)
{
lean_ctor_set(v___x_2748_, 1, v_buckets_x27_2768_);
lean_ctor_set(v___x_2748_, 0, v_size_x27_2766_);
v___x_2780_ = v___x_2748_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2781_; 
v_reuseFailAlloc_2781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2781_, 0, v_size_x27_2766_);
lean_ctor_set(v_reuseFailAlloc_2781_, 1, v_buckets_x27_2768_);
v___x_2780_ = v_reuseFailAlloc_2781_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
return v___x_2780_;
}
}
}
else
{
lean_object* v___x_2782_; lean_object* v_buckets_x27_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2787_; 
lean_inc(v_bkt_2763_);
v___x_2782_ = lean_box(0);
v_buckets_x27_2783_ = lean_array_uset(v_buckets_2746_, v___x_2762_, v___x_2782_);
v___x_2784_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6___redArg(v_a_2743_, v_b_2744_, v_bkt_2763_);
v___x_2785_ = lean_array_uset(v_buckets_x27_2783_, v___x_2762_, v___x_2784_);
if (v_isShared_2749_ == 0)
{
lean_ctor_set(v___x_2748_, 1, v___x_2785_);
v___x_2787_ = v___x_2748_;
goto v_reusejp_2786_;
}
else
{
lean_object* v_reuseFailAlloc_2788_; 
v_reuseFailAlloc_2788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2788_, 0, v_size_2745_);
lean_ctor_set(v_reuseFailAlloc_2788_, 1, v___x_2785_);
v___x_2787_ = v_reuseFailAlloc_2788_;
goto v_reusejp_2786_;
}
v_reusejp_2786_:
{
return v___x_2787_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg(lean_object* v_a_2790_, lean_object* v_x_2791_){
_start:
{
if (lean_obj_tag(v_x_2791_) == 0)
{
lean_object* v___x_2792_; 
v___x_2792_ = lean_box(0);
return v___x_2792_;
}
else
{
lean_object* v_key_2793_; lean_object* v_value_2794_; lean_object* v_tail_2795_; uint8_t v___x_2796_; 
v_key_2793_ = lean_ctor_get(v_x_2791_, 0);
v_value_2794_ = lean_ctor_get(v_x_2791_, 1);
v_tail_2795_ = lean_ctor_get(v_x_2791_, 2);
v___x_2796_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_key_2793_, v_a_2790_);
if (v___x_2796_ == 0)
{
v_x_2791_ = v_tail_2795_;
goto _start;
}
else
{
lean_object* v___x_2798_; 
lean_inc(v_value_2794_);
v___x_2798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2798_, 0, v_value_2794_);
return v___x_2798_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg___boxed(lean_object* v_a_2799_, lean_object* v_x_2800_){
_start:
{
lean_object* v_res_2801_; 
v_res_2801_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg(v_a_2799_, v_x_2800_);
lean_dec(v_x_2800_);
lean_dec(v_a_2799_);
return v_res_2801_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(lean_object* v_m_2802_, lean_object* v_a_2803_){
_start:
{
lean_object* v_buckets_2804_; lean_object* v___x_2805_; uint64_t v___x_2806_; uint64_t v___x_2807_; uint64_t v___x_2808_; uint64_t v_fold_2809_; uint64_t v___x_2810_; uint64_t v___x_2811_; uint64_t v___x_2812_; size_t v___x_2813_; size_t v___x_2814_; size_t v___x_2815_; size_t v___x_2816_; size_t v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; 
v_buckets_2804_ = lean_ctor_get(v_m_2802_, 1);
v___x_2805_ = lean_array_get_size(v_buckets_2804_);
v___x_2806_ = l_Lean_Meta_LazyDiscrTree_Key_hash(v_a_2803_);
v___x_2807_ = 32ULL;
v___x_2808_ = lean_uint64_shift_right(v___x_2806_, v___x_2807_);
v_fold_2809_ = lean_uint64_xor(v___x_2806_, v___x_2808_);
v___x_2810_ = 16ULL;
v___x_2811_ = lean_uint64_shift_right(v_fold_2809_, v___x_2810_);
v___x_2812_ = lean_uint64_xor(v_fold_2809_, v___x_2811_);
v___x_2813_ = lean_uint64_to_usize(v___x_2812_);
v___x_2814_ = lean_usize_of_nat(v___x_2805_);
v___x_2815_ = ((size_t)1ULL);
v___x_2816_ = lean_usize_sub(v___x_2814_, v___x_2815_);
v___x_2817_ = lean_usize_land(v___x_2813_, v___x_2816_);
v___x_2818_ = lean_array_uget_borrowed(v_buckets_2804_, v___x_2817_);
v___x_2819_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg(v_a_2803_, v___x_2818_);
return v___x_2819_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg___boxed(lean_object* v_m_2820_, lean_object* v_a_2821_){
_start:
{
lean_object* v_res_2822_; 
v_res_2822_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_m_2820_, v_a_2821_);
lean_dec(v_a_2821_);
lean_dec_ref(v_m_2820_);
return v_res_2822_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg(lean_object* v_p_2823_, lean_object* v_entry_2824_, lean_object* v_a_2825_, lean_object* v_a_2826_, lean_object* v_a_2827_, lean_object* v_a_2828_, lean_object* v_a_2829_){
_start:
{
lean_object* v_snd_2831_; lean_object* v_snd_2832_; lean_object* v_fst_2833_; lean_object* v_fst_2834_; lean_object* v_snd_2835_; lean_object* v_fst_2836_; lean_object* v_fst_2837_; lean_object* v_snd_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; uint8_t v___x_2841_; 
v_snd_2831_ = lean_ctor_get(v_p_2823_, 1);
v_snd_2832_ = lean_ctor_get(v_entry_2824_, 1);
lean_inc(v_snd_2832_);
v_fst_2833_ = lean_ctor_get(v_p_2823_, 0);
v_fst_2834_ = lean_ctor_get(v_snd_2831_, 0);
v_snd_2835_ = lean_ctor_get(v_snd_2831_, 1);
v_fst_2836_ = lean_ctor_get(v_entry_2824_, 0);
lean_inc(v_fst_2836_);
lean_dec_ref(v_entry_2824_);
v_fst_2837_ = lean_ctor_get(v_snd_2832_, 0);
lean_inc(v_fst_2837_);
v_snd_2838_ = lean_ctor_get(v_snd_2832_, 1);
v___x_2839_ = lean_array_get_size(v_fst_2836_);
v___x_2840_ = lean_unsigned_to_nat(0u);
v___x_2841_ = lean_nat_dec_eq(v___x_2839_, v___x_2840_);
if (v___x_2841_ == 0)
{
lean_object* v_fst_2842_; lean_object* v_snd_2843_; lean_object* v___x_2845_; uint8_t v_isShared_2846_; uint8_t v_isSharedCheck_2948_; 
v_fst_2842_ = lean_ctor_get(v_fst_2837_, 0);
v_snd_2843_ = lean_ctor_get(v_fst_2837_, 1);
v_isSharedCheck_2948_ = !lean_is_exclusive(v_fst_2837_);
if (v_isSharedCheck_2948_ == 0)
{
v___x_2845_ = v_fst_2837_;
v_isShared_2846_ = v_isSharedCheck_2948_;
goto v_resetjp_2844_;
}
else
{
lean_inc(v_snd_2843_);
lean_inc(v_fst_2842_);
lean_dec(v_fst_2837_);
v___x_2845_ = lean_box(0);
v_isShared_2846_ = v_isSharedCheck_2948_;
goto v_resetjp_2844_;
}
v_resetjp_2844_:
{
lean_object* v___x_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v_e_2850_; lean_object* v_todo_2851_; lean_object* v___x_2852_; lean_object* v___f_2853_; lean_object* v___x_2854_; 
v___x_2847_ = l_Lean_instInhabitedExpr;
v___x_2848_ = lean_unsigned_to_nat(1u);
v___x_2849_ = lean_nat_sub(v___x_2839_, v___x_2848_);
v_e_2850_ = lean_array_get(v___x_2847_, v_fst_2836_, v___x_2849_);
lean_dec(v___x_2849_);
v_todo_2851_ = lean_array_pop(v_fst_2836_);
v___x_2852_ = lean_box(v___x_2841_);
v___f_2853_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_2853_, 0, v___x_2852_);
lean_closure_set(v___f_2853_, 1, v_todo_2851_);
lean_closure_set(v___f_2853_, 2, v_e_2850_);
v___x_2854_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg(v_fst_2842_, v_snd_2843_, v___f_2853_, v_a_2825_, v_a_2826_, v_a_2827_, v_a_2828_, v_a_2829_);
if (lean_obj_tag(v___x_2854_) == 0)
{
lean_object* v_a_2855_; lean_object* v_fst_2856_; lean_object* v_snd_2857_; lean_object* v___x_2859_; uint8_t v_isShared_2860_; uint8_t v_isSharedCheck_2939_; 
v_a_2855_ = lean_ctor_get(v___x_2854_, 0);
lean_inc(v_a_2855_);
lean_dec_ref_known(v___x_2854_, 1);
v_fst_2856_ = lean_ctor_get(v_a_2855_, 0);
v_snd_2857_ = lean_ctor_get(v_a_2855_, 1);
v_isSharedCheck_2939_ = !lean_is_exclusive(v_a_2855_);
if (v_isSharedCheck_2939_ == 0)
{
v___x_2859_ = v_a_2855_;
v_isShared_2860_ = v_isSharedCheck_2939_;
goto v_resetjp_2858_;
}
else
{
lean_inc(v_snd_2857_);
lean_inc(v_fst_2856_);
lean_dec(v_a_2855_);
v___x_2859_ = lean_box(0);
v_isShared_2860_ = v_isSharedCheck_2939_;
goto v_resetjp_2858_;
}
v_resetjp_2858_:
{
lean_object* v___x_2861_; uint8_t v___x_2862_; 
v___x_2861_ = lean_box(3);
v___x_2862_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_fst_2856_, v___x_2861_);
if (v___x_2862_ == 0)
{
lean_object* v___x_2863_; 
v___x_2863_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_snd_2835_, v_fst_2856_);
if (lean_obj_tag(v___x_2863_) == 0)
{
lean_object* v___x_2865_; 
lean_inc(v_snd_2835_);
lean_inc(v_fst_2834_);
lean_inc(v_fst_2833_);
lean_dec_ref(v_p_2823_);
lean_inc(v_snd_2832_);
if (v_isShared_2860_ == 0)
{
lean_ctor_set(v___x_2859_, 1, v_snd_2832_);
lean_ctor_set(v___x_2859_, 0, v_snd_2857_);
v___x_2865_ = v___x_2859_;
goto v_reusejp_2864_;
}
else
{
lean_object* v_reuseFailAlloc_2888_; 
v_reuseFailAlloc_2888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2888_, 0, v_snd_2857_);
lean_ctor_set(v_reuseFailAlloc_2888_, 1, v_snd_2832_);
v___x_2865_ = v_reuseFailAlloc_2888_;
goto v_reusejp_2864_;
}
v_reusejp_2864_:
{
lean_object* v___x_2867_; uint8_t v_isShared_2868_; uint8_t v_isSharedCheck_2885_; 
v_isSharedCheck_2885_ = !lean_is_exclusive(v_snd_2832_);
if (v_isSharedCheck_2885_ == 0)
{
lean_object* v_unused_2886_; lean_object* v_unused_2887_; 
v_unused_2886_ = lean_ctor_get(v_snd_2832_, 1);
lean_dec(v_unused_2886_);
v_unused_2887_ = lean_ctor_get(v_snd_2832_, 0);
lean_dec(v_unused_2887_);
v___x_2867_ = v_snd_2832_;
v_isShared_2868_ = v_isSharedCheck_2885_;
goto v_resetjp_2866_;
}
else
{
lean_dec(v_snd_2832_);
v___x_2867_ = lean_box(0);
v_isShared_2868_ = v_isSharedCheck_2885_;
goto v_resetjp_2866_;
}
v_resetjp_2866_:
{
lean_object* v___x_2869_; lean_object* v_a_2870_; lean_object* v___x_2872_; uint8_t v_isShared_2873_; uint8_t v_isSharedCheck_2884_; 
v___x_2869_ = l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(v___x_2865_, v_a_2825_);
v_a_2870_ = lean_ctor_get(v___x_2869_, 0);
v_isSharedCheck_2884_ = !lean_is_exclusive(v___x_2869_);
if (v_isSharedCheck_2884_ == 0)
{
v___x_2872_ = v___x_2869_;
v_isShared_2873_ = v_isSharedCheck_2884_;
goto v_resetjp_2871_;
}
else
{
lean_inc(v_a_2870_);
lean_dec(v___x_2869_);
v___x_2872_ = lean_box(0);
v_isShared_2873_ = v_isSharedCheck_2884_;
goto v_resetjp_2871_;
}
v_resetjp_2871_:
{
lean_object* v___x_2874_; lean_object* v___x_2876_; 
v___x_2874_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3___redArg(v_snd_2835_, v_fst_2856_, v_a_2870_);
if (v_isShared_2846_ == 0)
{
lean_ctor_set(v___x_2845_, 1, v___x_2874_);
lean_ctor_set(v___x_2845_, 0, v_fst_2834_);
v___x_2876_ = v___x_2845_;
goto v_reusejp_2875_;
}
else
{
lean_object* v_reuseFailAlloc_2883_; 
v_reuseFailAlloc_2883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2883_, 0, v_fst_2834_);
lean_ctor_set(v_reuseFailAlloc_2883_, 1, v___x_2874_);
v___x_2876_ = v_reuseFailAlloc_2883_;
goto v_reusejp_2875_;
}
v_reusejp_2875_:
{
lean_object* v___x_2878_; 
if (v_isShared_2868_ == 0)
{
lean_ctor_set(v___x_2867_, 1, v___x_2876_);
lean_ctor_set(v___x_2867_, 0, v_fst_2833_);
v___x_2878_ = v___x_2867_;
goto v_reusejp_2877_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v_fst_2833_);
lean_ctor_set(v_reuseFailAlloc_2882_, 1, v___x_2876_);
v___x_2878_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2877_;
}
v_reusejp_2877_:
{
lean_object* v___x_2880_; 
if (v_isShared_2873_ == 0)
{
lean_ctor_set(v___x_2872_, 0, v___x_2878_);
v___x_2880_ = v___x_2872_;
goto v_reusejp_2879_;
}
else
{
lean_object* v_reuseFailAlloc_2881_; 
v_reuseFailAlloc_2881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2881_, 0, v___x_2878_);
v___x_2880_ = v_reuseFailAlloc_2881_;
goto v_reusejp_2879_;
}
v_reusejp_2879_:
{
return v___x_2880_;
}
}
}
}
}
}
}
else
{
lean_object* v_val_2889_; lean_object* v___x_2891_; 
lean_dec(v_fst_2856_);
lean_del_object(v___x_2845_);
v_val_2889_ = lean_ctor_get(v___x_2863_, 0);
lean_inc(v_val_2889_);
lean_dec_ref_known(v___x_2863_, 1);
if (v_isShared_2860_ == 0)
{
lean_ctor_set(v___x_2859_, 1, v_snd_2832_);
lean_ctor_set(v___x_2859_, 0, v_snd_2857_);
v___x_2891_ = v___x_2859_;
goto v_reusejp_2890_;
}
else
{
lean_object* v_reuseFailAlloc_2901_; 
v_reuseFailAlloc_2901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2901_, 0, v_snd_2857_);
lean_ctor_set(v_reuseFailAlloc_2901_, 1, v_snd_2832_);
v___x_2891_ = v_reuseFailAlloc_2901_;
goto v_reusejp_2890_;
}
v_reusejp_2890_:
{
lean_object* v___x_2892_; lean_object* v___x_2894_; uint8_t v_isShared_2895_; uint8_t v_isSharedCheck_2899_; 
v___x_2892_ = l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(v_val_2889_, v___x_2891_, v_a_2825_);
lean_dec(v_val_2889_);
v_isSharedCheck_2899_ = !lean_is_exclusive(v___x_2892_);
if (v_isSharedCheck_2899_ == 0)
{
lean_object* v_unused_2900_; 
v_unused_2900_ = lean_ctor_get(v___x_2892_, 0);
lean_dec(v_unused_2900_);
v___x_2894_ = v___x_2892_;
v_isShared_2895_ = v_isSharedCheck_2899_;
goto v_resetjp_2893_;
}
else
{
lean_dec(v___x_2892_);
v___x_2894_ = lean_box(0);
v_isShared_2895_ = v_isSharedCheck_2899_;
goto v_resetjp_2893_;
}
v_resetjp_2893_:
{
lean_object* v___x_2897_; 
if (v_isShared_2895_ == 0)
{
lean_ctor_set(v___x_2894_, 0, v_p_2823_);
v___x_2897_ = v___x_2894_;
goto v_reusejp_2896_;
}
else
{
lean_object* v_reuseFailAlloc_2898_; 
v_reuseFailAlloc_2898_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2898_, 0, v_p_2823_);
v___x_2897_ = v_reuseFailAlloc_2898_;
goto v_reusejp_2896_;
}
v_reusejp_2896_:
{
return v___x_2897_;
}
}
}
}
}
else
{
uint8_t v___x_2902_; 
lean_dec(v_fst_2856_);
v___x_2902_ = lean_nat_dec_eq(v_fst_2834_, v___x_2840_);
if (v___x_2902_ == 0)
{
lean_object* v___x_2904_; 
lean_del_object(v___x_2845_);
if (v_isShared_2860_ == 0)
{
lean_ctor_set(v___x_2859_, 1, v_snd_2832_);
lean_ctor_set(v___x_2859_, 0, v_snd_2857_);
v___x_2904_ = v___x_2859_;
goto v_reusejp_2903_;
}
else
{
lean_object* v_reuseFailAlloc_2914_; 
v_reuseFailAlloc_2914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2914_, 0, v_snd_2857_);
lean_ctor_set(v_reuseFailAlloc_2914_, 1, v_snd_2832_);
v___x_2904_ = v_reuseFailAlloc_2914_;
goto v_reusejp_2903_;
}
v_reusejp_2903_:
{
lean_object* v___x_2905_; lean_object* v___x_2907_; uint8_t v_isShared_2908_; uint8_t v_isSharedCheck_2912_; 
v___x_2905_ = l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(v_fst_2834_, v___x_2904_, v_a_2825_);
v_isSharedCheck_2912_ = !lean_is_exclusive(v___x_2905_);
if (v_isSharedCheck_2912_ == 0)
{
lean_object* v_unused_2913_; 
v_unused_2913_ = lean_ctor_get(v___x_2905_, 0);
lean_dec(v_unused_2913_);
v___x_2907_ = v___x_2905_;
v_isShared_2908_ = v_isSharedCheck_2912_;
goto v_resetjp_2906_;
}
else
{
lean_dec(v___x_2905_);
v___x_2907_ = lean_box(0);
v_isShared_2908_ = v_isSharedCheck_2912_;
goto v_resetjp_2906_;
}
v_resetjp_2906_:
{
lean_object* v___x_2910_; 
if (v_isShared_2908_ == 0)
{
lean_ctor_set(v___x_2907_, 0, v_p_2823_);
v___x_2910_ = v___x_2907_;
goto v_reusejp_2909_;
}
else
{
lean_object* v_reuseFailAlloc_2911_; 
v_reuseFailAlloc_2911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2911_, 0, v_p_2823_);
v___x_2910_ = v_reuseFailAlloc_2911_;
goto v_reusejp_2909_;
}
v_reusejp_2909_:
{
return v___x_2910_;
}
}
}
}
else
{
lean_object* v___x_2916_; 
lean_inc(v_snd_2835_);
lean_inc(v_fst_2833_);
lean_dec_ref(v_p_2823_);
lean_inc(v_snd_2832_);
if (v_isShared_2860_ == 0)
{
lean_ctor_set(v___x_2859_, 1, v_snd_2832_);
lean_ctor_set(v___x_2859_, 0, v_snd_2857_);
v___x_2916_ = v___x_2859_;
goto v_reusejp_2915_;
}
else
{
lean_object* v_reuseFailAlloc_2938_; 
v_reuseFailAlloc_2938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2938_, 0, v_snd_2857_);
lean_ctor_set(v_reuseFailAlloc_2938_, 1, v_snd_2832_);
v___x_2916_ = v_reuseFailAlloc_2938_;
goto v_reusejp_2915_;
}
v_reusejp_2915_:
{
lean_object* v___x_2918_; uint8_t v_isShared_2919_; uint8_t v_isSharedCheck_2935_; 
v_isSharedCheck_2935_ = !lean_is_exclusive(v_snd_2832_);
if (v_isSharedCheck_2935_ == 0)
{
lean_object* v_unused_2936_; lean_object* v_unused_2937_; 
v_unused_2936_ = lean_ctor_get(v_snd_2832_, 1);
lean_dec(v_unused_2936_);
v_unused_2937_ = lean_ctor_get(v_snd_2832_, 0);
lean_dec(v_unused_2937_);
v___x_2918_ = v_snd_2832_;
v_isShared_2919_ = v_isSharedCheck_2935_;
goto v_resetjp_2917_;
}
else
{
lean_dec(v_snd_2832_);
v___x_2918_ = lean_box(0);
v_isShared_2919_ = v_isSharedCheck_2935_;
goto v_resetjp_2917_;
}
v_resetjp_2917_:
{
lean_object* v___x_2920_; lean_object* v_a_2921_; lean_object* v___x_2923_; uint8_t v_isShared_2924_; uint8_t v_isSharedCheck_2934_; 
v___x_2920_ = l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(v___x_2916_, v_a_2825_);
v_a_2921_ = lean_ctor_get(v___x_2920_, 0);
v_isSharedCheck_2934_ = !lean_is_exclusive(v___x_2920_);
if (v_isSharedCheck_2934_ == 0)
{
v___x_2923_ = v___x_2920_;
v_isShared_2924_ = v_isSharedCheck_2934_;
goto v_resetjp_2922_;
}
else
{
lean_inc(v_a_2921_);
lean_dec(v___x_2920_);
v___x_2923_ = lean_box(0);
v_isShared_2924_ = v_isSharedCheck_2934_;
goto v_resetjp_2922_;
}
v_resetjp_2922_:
{
lean_object* v___x_2926_; 
if (v_isShared_2846_ == 0)
{
lean_ctor_set(v___x_2845_, 1, v_snd_2835_);
lean_ctor_set(v___x_2845_, 0, v_a_2921_);
v___x_2926_ = v___x_2845_;
goto v_reusejp_2925_;
}
else
{
lean_object* v_reuseFailAlloc_2933_; 
v_reuseFailAlloc_2933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2933_, 0, v_a_2921_);
lean_ctor_set(v_reuseFailAlloc_2933_, 1, v_snd_2835_);
v___x_2926_ = v_reuseFailAlloc_2933_;
goto v_reusejp_2925_;
}
v_reusejp_2925_:
{
lean_object* v___x_2928_; 
if (v_isShared_2919_ == 0)
{
lean_ctor_set(v___x_2918_, 1, v___x_2926_);
lean_ctor_set(v___x_2918_, 0, v_fst_2833_);
v___x_2928_ = v___x_2918_;
goto v_reusejp_2927_;
}
else
{
lean_object* v_reuseFailAlloc_2932_; 
v_reuseFailAlloc_2932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2932_, 0, v_fst_2833_);
lean_ctor_set(v_reuseFailAlloc_2932_, 1, v___x_2926_);
v___x_2928_ = v_reuseFailAlloc_2932_;
goto v_reusejp_2927_;
}
v_reusejp_2927_:
{
lean_object* v___x_2930_; 
if (v_isShared_2924_ == 0)
{
lean_ctor_set(v___x_2923_, 0, v___x_2928_);
v___x_2930_ = v___x_2923_;
goto v_reusejp_2929_;
}
else
{
lean_object* v_reuseFailAlloc_2931_; 
v_reuseFailAlloc_2931_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2931_, 0, v___x_2928_);
v___x_2930_ = v_reuseFailAlloc_2931_;
goto v_reusejp_2929_;
}
v_reusejp_2929_:
{
return v___x_2930_;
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
else
{
lean_object* v_a_2940_; lean_object* v___x_2942_; uint8_t v_isShared_2943_; uint8_t v_isSharedCheck_2947_; 
lean_del_object(v___x_2845_);
lean_dec(v_snd_2832_);
lean_dec_ref(v_p_2823_);
v_a_2940_ = lean_ctor_get(v___x_2854_, 0);
v_isSharedCheck_2947_ = !lean_is_exclusive(v___x_2854_);
if (v_isSharedCheck_2947_ == 0)
{
v___x_2942_ = v___x_2854_;
v_isShared_2943_ = v_isSharedCheck_2947_;
goto v_resetjp_2941_;
}
else
{
lean_inc(v_a_2940_);
lean_dec(v___x_2854_);
v___x_2942_ = lean_box(0);
v_isShared_2943_ = v_isSharedCheck_2947_;
goto v_resetjp_2941_;
}
v_resetjp_2941_:
{
lean_object* v___x_2945_; 
if (v_isShared_2943_ == 0)
{
v___x_2945_ = v___x_2942_;
goto v_reusejp_2944_;
}
else
{
lean_object* v_reuseFailAlloc_2946_; 
v_reuseFailAlloc_2946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2946_, 0, v_a_2940_);
v___x_2945_ = v_reuseFailAlloc_2946_;
goto v_reusejp_2944_;
}
v_reusejp_2944_:
{
return v___x_2945_;
}
}
}
}
}
else
{
lean_object* v___x_2950_; uint8_t v_isShared_2951_; uint8_t v_isSharedCheck_2957_; 
lean_inc(v_snd_2838_);
lean_inc(v_fst_2833_);
lean_inc(v_snd_2831_);
lean_dec(v_fst_2837_);
lean_dec(v_fst_2836_);
lean_dec_ref(v_p_2823_);
v_isSharedCheck_2957_ = !lean_is_exclusive(v_snd_2832_);
if (v_isSharedCheck_2957_ == 0)
{
lean_object* v_unused_2958_; lean_object* v_unused_2959_; 
v_unused_2958_ = lean_ctor_get(v_snd_2832_, 1);
lean_dec(v_unused_2958_);
v_unused_2959_ = lean_ctor_get(v_snd_2832_, 0);
lean_dec(v_unused_2959_);
v___x_2950_ = v_snd_2832_;
v_isShared_2951_ = v_isSharedCheck_2957_;
goto v_resetjp_2949_;
}
else
{
lean_dec(v_snd_2832_);
v___x_2950_ = lean_box(0);
v_isShared_2951_ = v_isSharedCheck_2957_;
goto v_resetjp_2949_;
}
v_resetjp_2949_:
{
lean_object* v_values_2952_; lean_object* v___x_2954_; 
v_values_2952_ = lean_array_push(v_fst_2833_, v_snd_2838_);
if (v_isShared_2951_ == 0)
{
lean_ctor_set(v___x_2950_, 1, v_snd_2831_);
lean_ctor_set(v___x_2950_, 0, v_values_2952_);
v___x_2954_ = v___x_2950_;
goto v_reusejp_2953_;
}
else
{
lean_object* v_reuseFailAlloc_2956_; 
v_reuseFailAlloc_2956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2956_, 0, v_values_2952_);
lean_ctor_set(v_reuseFailAlloc_2956_, 1, v_snd_2831_);
v___x_2954_ = v_reuseFailAlloc_2956_;
goto v_reusejp_2953_;
}
v_reusejp_2953_:
{
lean_object* v___x_2955_; 
v___x_2955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2955_, 0, v___x_2954_);
return v___x_2955_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___boxed(lean_object* v_p_2960_, lean_object* v_entry_2961_, lean_object* v_a_2962_, lean_object* v_a_2963_, lean_object* v_a_2964_, lean_object* v_a_2965_, lean_object* v_a_2966_, lean_object* v_a_2967_){
_start:
{
lean_object* v_res_2968_; 
v_res_2968_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg(v_p_2960_, v_entry_2961_, v_a_2962_, v_a_2963_, v_a_2964_, v_a_2965_, v_a_2966_);
lean_dec(v_a_2966_);
lean_dec_ref(v_a_2965_);
lean_dec(v_a_2964_);
lean_dec_ref(v_a_2963_);
lean_dec(v_a_2962_);
return v_res_2968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry(lean_object* v_00_u03b1_2969_, lean_object* v_p_2970_, lean_object* v_entry_2971_, lean_object* v_a_2972_, lean_object* v_a_2973_, lean_object* v_a_2974_, lean_object* v_a_2975_, lean_object* v_a_2976_){
_start:
{
lean_object* v___x_2978_; 
v___x_2978_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg(v_p_2970_, v_entry_2971_, v_a_2972_, v_a_2973_, v_a_2974_, v_a_2975_, v_a_2976_);
return v___x_2978_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___boxed(lean_object* v_00_u03b1_2979_, lean_object* v_p_2980_, lean_object* v_entry_2981_, lean_object* v_a_2982_, lean_object* v_a_2983_, lean_object* v_a_2984_, lean_object* v_a_2985_, lean_object* v_a_2986_, lean_object* v_a_2987_){
_start:
{
lean_object* v_res_2988_; 
v_res_2988_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntry(v_00_u03b1_2979_, v_p_2980_, v_entry_2981_, v_a_2982_, v_a_2983_, v_a_2984_, v_a_2985_, v_a_2986_);
lean_dec(v_a_2986_);
lean_dec_ref(v_a_2985_);
lean_dec(v_a_2984_);
lean_dec_ref(v_a_2983_);
lean_dec(v_a_2982_);
return v_res_2988_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1(lean_object* v_00_u03b2_2989_, lean_object* v_m_2990_, lean_object* v_a_2991_){
_start:
{
lean_object* v___x_2992_; 
v___x_2992_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_m_2990_, v_a_2991_);
return v___x_2992_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___boxed(lean_object* v_00_u03b2_2993_, lean_object* v_m_2994_, lean_object* v_a_2995_){
_start:
{
lean_object* v_res_2996_; 
v_res_2996_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1(v_00_u03b2_2993_, v_m_2994_, v_a_2995_);
lean_dec(v_a_2995_);
lean_dec_ref(v_m_2994_);
return v_res_2996_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3(lean_object* v_00_u03b2_2997_, lean_object* v_m_2998_, lean_object* v_a_2999_, lean_object* v_b_3000_){
_start:
{
lean_object* v___x_3001_; 
v___x_3001_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3___redArg(v_m_2998_, v_a_2999_, v_b_3000_);
return v___x_3001_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1(lean_object* v_00_u03b2_3002_, lean_object* v_a_3003_, lean_object* v_x_3004_){
_start:
{
lean_object* v___x_3005_; 
v___x_3005_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg(v_a_3003_, v_x_3004_);
return v___x_3005_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___boxed(lean_object* v_00_u03b2_3006_, lean_object* v_a_3007_, lean_object* v_x_3008_){
_start:
{
lean_object* v_res_3009_; 
v_res_3009_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1(v_00_u03b2_3006_, v_a_3007_, v_x_3008_);
lean_dec(v_x_3008_);
lean_dec(v_a_3007_);
return v_res_3009_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4(lean_object* v_00_u03b2_3010_, lean_object* v_a_3011_, lean_object* v_x_3012_){
_start:
{
uint8_t v___x_3013_; 
v___x_3013_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg(v_a_3011_, v_x_3012_);
return v___x_3013_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___boxed(lean_object* v_00_u03b2_3014_, lean_object* v_a_3015_, lean_object* v_x_3016_){
_start:
{
uint8_t v_res_3017_; lean_object* v_r_3018_; 
v_res_3017_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4(v_00_u03b2_3014_, v_a_3015_, v_x_3016_);
lean_dec(v_x_3016_);
lean_dec(v_a_3015_);
v_r_3018_ = lean_box(v_res_3017_);
return v_r_3018_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5(lean_object* v_00_u03b2_3019_, lean_object* v_data_3020_){
_start:
{
lean_object* v___x_3021_; 
v___x_3021_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5___redArg(v_data_3020_);
return v___x_3021_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6(lean_object* v_00_u03b2_3022_, lean_object* v_a_3023_, lean_object* v_b_3024_, lean_object* v_x_3025_){
_start:
{
lean_object* v___x_3026_; 
v___x_3026_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6___redArg(v_a_3023_, v_b_3024_, v_x_3025_);
return v___x_3026_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6(lean_object* v_00_u03b2_3027_, lean_object* v_i_3028_, lean_object* v_source_3029_, lean_object* v_target_3030_){
_start:
{
lean_object* v___x_3031_; 
v___x_3031_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6___redArg(v_i_3028_, v_source_3029_, v_target_3030_);
return v___x_3031_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6_spec__7(lean_object* v_00_u03b2_3032_, lean_object* v_x_3033_, lean_object* v_x_3034_){
_start:
{
lean_object* v___x_3035_; 
v___x_3035_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6_spec__7___redArg(v_x_3033_, v_x_3034_);
return v___x_3035_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg(lean_object* v_as_3036_, size_t v_i_3037_, size_t v_stop_3038_, lean_object* v_b_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_, lean_object* v___y_3043_, lean_object* v___y_3044_){
_start:
{
uint8_t v___x_3046_; 
v___x_3046_ = lean_usize_dec_eq(v_i_3037_, v_stop_3038_);
if (v___x_3046_ == 0)
{
lean_object* v___x_3047_; lean_object* v___x_3048_; 
v___x_3047_ = lean_array_uget_borrowed(v_as_3036_, v_i_3037_);
lean_inc(v___x_3047_);
v___x_3048_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg(v_b_3039_, v___x_3047_, v___y_3040_, v___y_3041_, v___y_3042_, v___y_3043_, v___y_3044_);
if (lean_obj_tag(v___x_3048_) == 0)
{
lean_object* v_a_3049_; size_t v___x_3050_; size_t v___x_3051_; 
v_a_3049_ = lean_ctor_get(v___x_3048_, 0);
lean_inc(v_a_3049_);
lean_dec_ref_known(v___x_3048_, 1);
v___x_3050_ = ((size_t)1ULL);
v___x_3051_ = lean_usize_add(v_i_3037_, v___x_3050_);
v_i_3037_ = v___x_3051_;
v_b_3039_ = v_a_3049_;
goto _start;
}
else
{
return v___x_3048_;
}
}
else
{
lean_object* v___x_3053_; 
v___x_3053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3053_, 0, v_b_3039_);
return v___x_3053_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg___boxed(lean_object* v_as_3054_, lean_object* v_i_3055_, lean_object* v_stop_3056_, lean_object* v_b_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_, lean_object* v___y_3060_, lean_object* v___y_3061_, lean_object* v___y_3062_, lean_object* v___y_3063_){
_start:
{
size_t v_i_boxed_3064_; size_t v_stop_boxed_3065_; lean_object* v_res_3066_; 
v_i_boxed_3064_ = lean_unbox_usize(v_i_3055_);
lean_dec(v_i_3055_);
v_stop_boxed_3065_ = lean_unbox_usize(v_stop_3056_);
lean_dec(v_stop_3056_);
v_res_3066_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg(v_as_3054_, v_i_boxed_3064_, v_stop_boxed_3065_, v_b_3057_, v___y_3058_, v___y_3059_, v___y_3060_, v___y_3061_, v___y_3062_);
lean_dec(v___y_3062_);
lean_dec_ref(v___y_3061_);
lean_dec(v___y_3060_);
lean_dec_ref(v___y_3059_);
lean_dec(v___y_3058_);
lean_dec_ref(v_as_3054_);
return v_res_3066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg(lean_object* v_values_3067_, lean_object* v_starIdx_3068_, lean_object* v_children_3069_, lean_object* v_entries_3070_, lean_object* v_a_3071_, lean_object* v_a_3072_, lean_object* v_a_3073_, lean_object* v_a_3074_, lean_object* v_a_3075_){
_start:
{
lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; uint8_t v___x_3081_; 
v___x_3077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3077_, 0, v_starIdx_3068_);
lean_ctor_set(v___x_3077_, 1, v_children_3069_);
v___x_3078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3078_, 0, v_values_3067_);
lean_ctor_set(v___x_3078_, 1, v___x_3077_);
v___x_3079_ = lean_unsigned_to_nat(0u);
v___x_3080_ = lean_array_get_size(v_entries_3070_);
v___x_3081_ = lean_nat_dec_lt(v___x_3079_, v___x_3080_);
if (v___x_3081_ == 0)
{
lean_object* v___x_3082_; 
v___x_3082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3082_, 0, v___x_3078_);
return v___x_3082_;
}
else
{
size_t v___x_3083_; size_t v___x_3084_; lean_object* v___x_3085_; 
v___x_3083_ = ((size_t)0ULL);
v___x_3084_ = lean_usize_of_nat(v___x_3080_);
v___x_3085_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg(v_entries_3070_, v___x_3083_, v___x_3084_, v___x_3078_, v_a_3071_, v_a_3072_, v_a_3073_, v_a_3074_, v_a_3075_);
return v___x_3085_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg___boxed(lean_object* v_values_3086_, lean_object* v_starIdx_3087_, lean_object* v_children_3088_, lean_object* v_entries_3089_, lean_object* v_a_3090_, lean_object* v_a_3091_, lean_object* v_a_3092_, lean_object* v_a_3093_, lean_object* v_a_3094_, lean_object* v_a_3095_){
_start:
{
lean_object* v_res_3096_; 
v_res_3096_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg(v_values_3086_, v_starIdx_3087_, v_children_3088_, v_entries_3089_, v_a_3090_, v_a_3091_, v_a_3092_, v_a_3093_, v_a_3094_);
lean_dec(v_a_3094_);
lean_dec_ref(v_a_3093_);
lean_dec(v_a_3092_);
lean_dec_ref(v_a_3091_);
lean_dec(v_a_3090_);
lean_dec_ref(v_entries_3089_);
return v_res_3096_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntries(lean_object* v_00_u03b1_3097_, lean_object* v_values_3098_, lean_object* v_starIdx_3099_, lean_object* v_children_3100_, lean_object* v_entries_3101_, lean_object* v_a_3102_, lean_object* v_a_3103_, lean_object* v_a_3104_, lean_object* v_a_3105_, lean_object* v_a_3106_){
_start:
{
lean_object* v___x_3108_; 
v___x_3108_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg(v_values_3098_, v_starIdx_3099_, v_children_3100_, v_entries_3101_, v_a_3102_, v_a_3103_, v_a_3104_, v_a_3105_, v_a_3106_);
return v___x_3108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntries___boxed(lean_object* v_00_u03b1_3109_, lean_object* v_values_3110_, lean_object* v_starIdx_3111_, lean_object* v_children_3112_, lean_object* v_entries_3113_, lean_object* v_a_3114_, lean_object* v_a_3115_, lean_object* v_a_3116_, lean_object* v_a_3117_, lean_object* v_a_3118_, lean_object* v_a_3119_){
_start:
{
lean_object* v_res_3120_; 
v_res_3120_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntries(v_00_u03b1_3109_, v_values_3110_, v_starIdx_3111_, v_children_3112_, v_entries_3113_, v_a_3114_, v_a_3115_, v_a_3116_, v_a_3117_, v_a_3118_);
lean_dec(v_a_3118_);
lean_dec_ref(v_a_3117_);
lean_dec(v_a_3116_);
lean_dec_ref(v_a_3115_);
lean_dec(v_a_3114_);
lean_dec_ref(v_entries_3113_);
return v_res_3120_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0(lean_object* v_00_u03b1_3121_, lean_object* v_as_3122_, size_t v_i_3123_, size_t v_stop_3124_, lean_object* v_b_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_){
_start:
{
lean_object* v___x_3132_; 
v___x_3132_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg(v_as_3122_, v_i_3123_, v_stop_3124_, v_b_3125_, v___y_3126_, v___y_3127_, v___y_3128_, v___y_3129_, v___y_3130_);
return v___x_3132_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___boxed(lean_object* v_00_u03b1_3133_, lean_object* v_as_3134_, lean_object* v_i_3135_, lean_object* v_stop_3136_, lean_object* v_b_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_, lean_object* v___y_3140_, lean_object* v___y_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_){
_start:
{
size_t v_i_boxed_3144_; size_t v_stop_boxed_3145_; lean_object* v_res_3146_; 
v_i_boxed_3144_ = lean_unbox_usize(v_i_3135_);
lean_dec(v_i_3135_);
v_stop_boxed_3145_ = lean_unbox_usize(v_stop_3136_);
lean_dec(v_stop_3136_);
v_res_3146_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0(v_00_u03b1_3133_, v_as_3134_, v_i_boxed_3144_, v_stop_boxed_3145_, v_b_3137_, v___y_3138_, v___y_3139_, v___y_3140_, v___y_3141_, v___y_3142_);
lean_dec(v___y_3142_);
lean_dec_ref(v___y_3141_);
lean_dec(v___y_3140_);
lean_dec_ref(v___y_3139_);
lean_dec(v___y_3138_);
lean_dec_ref(v_as_3134_);
return v_res_3146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalNode___redArg(lean_object* v_c_3147_, lean_object* v_a_3148_, lean_object* v_a_3149_, lean_object* v_a_3150_, lean_object* v_a_3151_, lean_object* v_a_3152_){
_start:
{
lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v_values_3157_; lean_object* v_star_3158_; lean_object* v_children_3159_; lean_object* v_pending_3160_; lean_object* v___x_3162_; uint8_t v_isShared_3163_; uint8_t v_isSharedCheck_3190_; 
v___x_3154_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0);
v___x_3155_ = lean_st_ref_get(v_a_3148_);
v___x_3156_ = lean_array_get(v___x_3154_, v___x_3155_, v_c_3147_);
lean_dec(v___x_3155_);
v_values_3157_ = lean_ctor_get(v___x_3156_, 0);
v_star_3158_ = lean_ctor_get(v___x_3156_, 1);
v_children_3159_ = lean_ctor_get(v___x_3156_, 2);
v_pending_3160_ = lean_ctor_get(v___x_3156_, 3);
v_isSharedCheck_3190_ = !lean_is_exclusive(v___x_3156_);
if (v_isSharedCheck_3190_ == 0)
{
v___x_3162_ = v___x_3156_;
v_isShared_3163_ = v_isSharedCheck_3190_;
goto v_resetjp_3161_;
}
else
{
lean_inc(v_pending_3160_);
lean_inc(v_children_3159_);
lean_inc(v_star_3158_);
lean_inc(v_values_3157_);
lean_dec(v___x_3156_);
v___x_3162_ = lean_box(0);
v_isShared_3163_ = v_isSharedCheck_3190_;
goto v_resetjp_3161_;
}
v_resetjp_3161_:
{
lean_object* v___x_3164_; lean_object* v___x_3165_; uint8_t v___x_3166_; 
v___x_3164_ = lean_array_get_size(v_pending_3160_);
v___x_3165_ = lean_unsigned_to_nat(0u);
v___x_3166_ = lean_nat_dec_eq(v___x_3164_, v___x_3165_);
if (v___x_3166_ == 0)
{
lean_object* v___x_3167_; lean_object* v___x_3168_; 
v___x_3167_ = l_Lean_Meta_LazyDiscrTree_setTrie___redArg(v_c_3147_, v___x_3154_, v_a_3148_);
lean_dec_ref(v___x_3167_);
v___x_3168_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg(v_values_3157_, v_star_3158_, v_children_3159_, v_pending_3160_, v_a_3148_, v_a_3149_, v_a_3150_, v_a_3151_, v_a_3152_);
lean_dec_ref(v_pending_3160_);
if (lean_obj_tag(v___x_3168_) == 0)
{
lean_object* v_a_3169_; lean_object* v_snd_3170_; lean_object* v_fst_3171_; lean_object* v_fst_3172_; lean_object* v_snd_3173_; lean_object* v___x_3174_; lean_object* v___x_3176_; 
v_a_3169_ = lean_ctor_get(v___x_3168_, 0);
lean_inc(v_a_3169_);
lean_dec_ref_known(v___x_3168_, 1);
v_snd_3170_ = lean_ctor_get(v_a_3169_, 1);
v_fst_3171_ = lean_ctor_get(v_a_3169_, 0);
v_fst_3172_ = lean_ctor_get(v_snd_3170_, 0);
v_snd_3173_ = lean_ctor_get(v_snd_3170_, 1);
v___x_3174_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__3));
lean_inc(v_snd_3173_);
lean_inc(v_fst_3172_);
lean_inc(v_fst_3171_);
if (v_isShared_3163_ == 0)
{
lean_ctor_set(v___x_3162_, 3, v___x_3174_);
lean_ctor_set(v___x_3162_, 2, v_snd_3173_);
lean_ctor_set(v___x_3162_, 1, v_fst_3172_);
lean_ctor_set(v___x_3162_, 0, v_fst_3171_);
v___x_3176_ = v___x_3162_;
goto v_reusejp_3175_;
}
else
{
lean_object* v_reuseFailAlloc_3186_; 
v_reuseFailAlloc_3186_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3186_, 0, v_fst_3171_);
lean_ctor_set(v_reuseFailAlloc_3186_, 1, v_fst_3172_);
lean_ctor_set(v_reuseFailAlloc_3186_, 2, v_snd_3173_);
lean_ctor_set(v_reuseFailAlloc_3186_, 3, v___x_3174_);
v___x_3176_ = v_reuseFailAlloc_3186_;
goto v_reusejp_3175_;
}
v_reusejp_3175_:
{
lean_object* v___x_3177_; lean_object* v___x_3179_; uint8_t v_isShared_3180_; uint8_t v_isSharedCheck_3184_; 
v___x_3177_ = l_Lean_Meta_LazyDiscrTree_setTrie___redArg(v_c_3147_, v___x_3176_, v_a_3148_);
v_isSharedCheck_3184_ = !lean_is_exclusive(v___x_3177_);
if (v_isSharedCheck_3184_ == 0)
{
lean_object* v_unused_3185_; 
v_unused_3185_ = lean_ctor_get(v___x_3177_, 0);
lean_dec(v_unused_3185_);
v___x_3179_ = v___x_3177_;
v_isShared_3180_ = v_isSharedCheck_3184_;
goto v_resetjp_3178_;
}
else
{
lean_dec(v___x_3177_);
v___x_3179_ = lean_box(0);
v_isShared_3180_ = v_isSharedCheck_3184_;
goto v_resetjp_3178_;
}
v_resetjp_3178_:
{
lean_object* v___x_3182_; 
if (v_isShared_3180_ == 0)
{
lean_ctor_set(v___x_3179_, 0, v_a_3169_);
v___x_3182_ = v___x_3179_;
goto v_reusejp_3181_;
}
else
{
lean_object* v_reuseFailAlloc_3183_; 
v_reuseFailAlloc_3183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3183_, 0, v_a_3169_);
v___x_3182_ = v_reuseFailAlloc_3183_;
goto v_reusejp_3181_;
}
v_reusejp_3181_:
{
return v___x_3182_;
}
}
}
}
else
{
lean_del_object(v___x_3162_);
return v___x_3168_;
}
}
else
{
lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; 
lean_del_object(v___x_3162_);
lean_dec_ref(v_pending_3160_);
v___x_3187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3187_, 0, v_star_3158_);
lean_ctor_set(v___x_3187_, 1, v_children_3159_);
v___x_3188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3188_, 0, v_values_3157_);
lean_ctor_set(v___x_3188_, 1, v___x_3187_);
v___x_3189_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3189_, 0, v___x_3188_);
return v___x_3189_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalNode___redArg___boxed(lean_object* v_c_3191_, lean_object* v_a_3192_, lean_object* v_a_3193_, lean_object* v_a_3194_, lean_object* v_a_3195_, lean_object* v_a_3196_, lean_object* v_a_3197_){
_start:
{
lean_object* v_res_3198_; 
v_res_3198_ = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_c_3191_, v_a_3192_, v_a_3193_, v_a_3194_, v_a_3195_, v_a_3196_);
lean_dec(v_a_3196_);
lean_dec_ref(v_a_3195_);
lean_dec(v_a_3194_);
lean_dec_ref(v_a_3193_);
lean_dec(v_a_3192_);
lean_dec(v_c_3191_);
return v_res_3198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalNode(lean_object* v_00_u03b1_3199_, lean_object* v_c_3200_, lean_object* v_a_3201_, lean_object* v_a_3202_, lean_object* v_a_3203_, lean_object* v_a_3204_, lean_object* v_a_3205_){
_start:
{
lean_object* v___x_3207_; 
v___x_3207_ = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_c_3200_, v_a_3201_, v_a_3202_, v_a_3203_, v_a_3204_, v_a_3205_);
return v___x_3207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalNode___boxed(lean_object* v_00_u03b1_3208_, lean_object* v_c_3209_, lean_object* v_a_3210_, lean_object* v_a_3211_, lean_object* v_a_3212_, lean_object* v_a_3213_, lean_object* v_a_3214_, lean_object* v_a_3215_){
_start:
{
lean_object* v_res_3216_; 
v_res_3216_ = l_Lean_Meta_LazyDiscrTree_evalNode(v_00_u03b1_3208_, v_c_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_);
lean_dec(v_a_3214_);
lean_dec_ref(v_a_3213_);
lean_dec(v_a_3212_);
lean_dec_ref(v_a_3211_);
lean_dec(v_a_3210_);
lean_dec(v_c_3209_);
return v_res_3216_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg(lean_object* v_a_3217_, lean_object* v_fallback_3218_, lean_object* v_x_3219_){
_start:
{
if (lean_obj_tag(v_x_3219_) == 0)
{
lean_inc(v_fallback_3218_);
return v_fallback_3218_;
}
else
{
lean_object* v_key_3220_; lean_object* v_value_3221_; lean_object* v_tail_3222_; uint8_t v___x_3223_; 
v_key_3220_ = lean_ctor_get(v_x_3219_, 0);
v_value_3221_ = lean_ctor_get(v_x_3219_, 1);
v_tail_3222_ = lean_ctor_get(v_x_3219_, 2);
v___x_3223_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_key_3220_, v_a_3217_);
if (v___x_3223_ == 0)
{
v_x_3219_ = v_tail_3222_;
goto _start;
}
else
{
lean_inc(v_value_3221_);
return v_value_3221_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg___boxed(lean_object* v_a_3225_, lean_object* v_fallback_3226_, lean_object* v_x_3227_){
_start:
{
lean_object* v_res_3228_; 
v_res_3228_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg(v_a_3225_, v_fallback_3226_, v_x_3227_);
lean_dec(v_x_3227_);
lean_dec(v_fallback_3226_);
lean_dec(v_a_3225_);
return v_res_3228_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(lean_object* v_m_3229_, lean_object* v_a_3230_, lean_object* v_fallback_3231_){
_start:
{
lean_object* v_buckets_3232_; lean_object* v___x_3233_; uint64_t v___x_3234_; uint64_t v___x_3235_; uint64_t v___x_3236_; uint64_t v_fold_3237_; uint64_t v___x_3238_; uint64_t v___x_3239_; uint64_t v___x_3240_; size_t v___x_3241_; size_t v___x_3242_; size_t v___x_3243_; size_t v___x_3244_; size_t v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; 
v_buckets_3232_ = lean_ctor_get(v_m_3229_, 1);
v___x_3233_ = lean_array_get_size(v_buckets_3232_);
v___x_3234_ = l_Lean_Meta_LazyDiscrTree_Key_hash(v_a_3230_);
v___x_3235_ = 32ULL;
v___x_3236_ = lean_uint64_shift_right(v___x_3234_, v___x_3235_);
v_fold_3237_ = lean_uint64_xor(v___x_3234_, v___x_3236_);
v___x_3238_ = 16ULL;
v___x_3239_ = lean_uint64_shift_right(v_fold_3237_, v___x_3238_);
v___x_3240_ = lean_uint64_xor(v_fold_3237_, v___x_3239_);
v___x_3241_ = lean_uint64_to_usize(v___x_3240_);
v___x_3242_ = lean_usize_of_nat(v___x_3233_);
v___x_3243_ = ((size_t)1ULL);
v___x_3244_ = lean_usize_sub(v___x_3242_, v___x_3243_);
v___x_3245_ = lean_usize_land(v___x_3241_, v___x_3244_);
v___x_3246_ = lean_array_uget_borrowed(v_buckets_3232_, v___x_3245_);
v___x_3247_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg(v_a_3230_, v_fallback_3231_, v___x_3246_);
return v___x_3247_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg___boxed(lean_object* v_m_3248_, lean_object* v_a_3249_, lean_object* v_fallback_3250_){
_start:
{
lean_object* v_res_3251_; 
v_res_3251_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_m_3248_, v_a_3249_, v_fallback_3250_);
lean_dec(v_fallback_3250_);
lean_dec(v_a_3249_);
lean_dec_ref(v_m_3248_);
return v_res_3251_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeyAux___redArg(lean_object* v_next_3252_, lean_object* v_rest_3253_, lean_object* v_a_3254_, lean_object* v_a_3255_, lean_object* v_a_3256_, lean_object* v_a_3257_, lean_object* v_a_3258_){
_start:
{
lean_object* v___x_3260_; uint8_t v___x_3261_; 
v___x_3260_ = lean_unsigned_to_nat(0u);
v___x_3261_ = lean_nat_dec_eq(v_next_3252_, v___x_3260_);
if (v___x_3261_ == 0)
{
lean_object* v___x_3262_; 
v___x_3262_ = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_next_3252_, v_a_3254_, v_a_3255_, v_a_3256_, v_a_3257_, v_a_3258_);
if (lean_obj_tag(v___x_3262_) == 0)
{
lean_object* v_a_3263_; lean_object* v___x_3265_; uint8_t v_isShared_3266_; uint8_t v_isSharedCheck_3288_; 
v_a_3263_ = lean_ctor_get(v___x_3262_, 0);
v_isSharedCheck_3288_ = !lean_is_exclusive(v___x_3262_);
if (v_isSharedCheck_3288_ == 0)
{
v___x_3265_ = v___x_3262_;
v_isShared_3266_ = v_isSharedCheck_3288_;
goto v_resetjp_3264_;
}
else
{
lean_inc(v_a_3263_);
lean_dec(v___x_3262_);
v___x_3265_ = lean_box(0);
v_isShared_3266_ = v_isSharedCheck_3288_;
goto v_resetjp_3264_;
}
v_resetjp_3264_:
{
lean_object* v_snd_3267_; 
v_snd_3267_ = lean_ctor_get(v_a_3263_, 1);
lean_inc(v_snd_3267_);
lean_dec(v_a_3263_);
if (lean_obj_tag(v_rest_3253_) == 0)
{
lean_object* v_fst_3268_; lean_object* v_snd_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3277_; 
v_fst_3268_ = lean_ctor_get(v_snd_3267_, 0);
lean_inc(v_fst_3268_);
v_snd_3269_ = lean_ctor_get(v_snd_3267_, 1);
lean_inc(v_snd_3269_);
lean_dec(v_snd_3267_);
v___x_3270_ = lean_st_ref_take(v_a_3254_);
v___x_3271_ = lean_box(0);
v___x_3272_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_3273_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3273_, 0, v___x_3272_);
lean_ctor_set(v___x_3273_, 1, v_fst_3268_);
lean_ctor_set(v___x_3273_, 2, v_snd_3269_);
lean_ctor_set(v___x_3273_, 3, v___x_3272_);
v___x_3274_ = lean_array_set(v___x_3270_, v_next_3252_, v___x_3273_);
lean_dec(v_next_3252_);
v___x_3275_ = lean_st_ref_put(v_a_3254_, v___x_3274_);
if (v_isShared_3266_ == 0)
{
lean_ctor_set(v___x_3265_, 0, v___x_3271_);
v___x_3277_ = v___x_3265_;
goto v_reusejp_3276_;
}
else
{
lean_object* v_reuseFailAlloc_3278_; 
v_reuseFailAlloc_3278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3278_, 0, v___x_3271_);
v___x_3277_ = v_reuseFailAlloc_3278_;
goto v_reusejp_3276_;
}
v_reusejp_3276_:
{
return v___x_3277_;
}
}
else
{
lean_object* v_fst_3279_; lean_object* v_snd_3280_; lean_object* v_head_3281_; lean_object* v_tail_3282_; lean_object* v___x_3283_; uint8_t v___x_3284_; 
lean_del_object(v___x_3265_);
lean_dec(v_next_3252_);
v_fst_3279_ = lean_ctor_get(v_snd_3267_, 0);
lean_inc(v_fst_3279_);
v_snd_3280_ = lean_ctor_get(v_snd_3267_, 1);
lean_inc(v_snd_3280_);
lean_dec(v_snd_3267_);
v_head_3281_ = lean_ctor_get(v_rest_3253_, 0);
v_tail_3282_ = lean_ctor_get(v_rest_3253_, 1);
v___x_3283_ = lean_box(3);
v___x_3284_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_head_3281_, v___x_3283_);
if (v___x_3284_ == 0)
{
lean_object* v___x_3285_; 
lean_dec(v_fst_3279_);
v___x_3285_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_snd_3280_, v_head_3281_, v___x_3260_);
lean_dec(v_snd_3280_);
v_next_3252_ = v___x_3285_;
v_rest_3253_ = v_tail_3282_;
goto _start;
}
else
{
lean_dec(v_snd_3280_);
v_next_3252_ = v_fst_3279_;
v_rest_3253_ = v_tail_3282_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_3289_; lean_object* v___x_3291_; uint8_t v_isShared_3292_; uint8_t v_isSharedCheck_3296_; 
lean_dec(v_next_3252_);
v_a_3289_ = lean_ctor_get(v___x_3262_, 0);
v_isSharedCheck_3296_ = !lean_is_exclusive(v___x_3262_);
if (v_isSharedCheck_3296_ == 0)
{
v___x_3291_ = v___x_3262_;
v_isShared_3292_ = v_isSharedCheck_3296_;
goto v_resetjp_3290_;
}
else
{
lean_inc(v_a_3289_);
lean_dec(v___x_3262_);
v___x_3291_ = lean_box(0);
v_isShared_3292_ = v_isSharedCheck_3296_;
goto v_resetjp_3290_;
}
v_resetjp_3290_:
{
lean_object* v___x_3294_; 
if (v_isShared_3292_ == 0)
{
v___x_3294_ = v___x_3291_;
goto v_reusejp_3293_;
}
else
{
lean_object* v_reuseFailAlloc_3295_; 
v_reuseFailAlloc_3295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3295_, 0, v_a_3289_);
v___x_3294_ = v_reuseFailAlloc_3295_;
goto v_reusejp_3293_;
}
v_reusejp_3293_:
{
return v___x_3294_;
}
}
}
}
else
{
lean_object* v___x_3297_; lean_object* v___x_3298_; 
lean_dec(v_next_3252_);
v___x_3297_ = lean_box(0);
v___x_3298_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3298_, 0, v___x_3297_);
return v___x_3298_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeyAux___redArg___boxed(lean_object* v_next_3299_, lean_object* v_rest_3300_, lean_object* v_a_3301_, lean_object* v_a_3302_, lean_object* v_a_3303_, lean_object* v_a_3304_, lean_object* v_a_3305_, lean_object* v_a_3306_){
_start:
{
lean_object* v_res_3307_; 
v_res_3307_ = l_Lean_Meta_LazyDiscrTree_dropKeyAux___redArg(v_next_3299_, v_rest_3300_, v_a_3301_, v_a_3302_, v_a_3303_, v_a_3304_, v_a_3305_);
lean_dec(v_a_3305_);
lean_dec_ref(v_a_3304_);
lean_dec(v_a_3303_);
lean_dec_ref(v_a_3302_);
lean_dec(v_a_3301_);
lean_dec(v_rest_3300_);
return v_res_3307_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeyAux(lean_object* v_00_u03b1_3308_, lean_object* v_next_3309_, lean_object* v_rest_3310_, lean_object* v_a_3311_, lean_object* v_a_3312_, lean_object* v_a_3313_, lean_object* v_a_3314_, lean_object* v_a_3315_){
_start:
{
lean_object* v___x_3317_; 
v___x_3317_ = l_Lean_Meta_LazyDiscrTree_dropKeyAux___redArg(v_next_3309_, v_rest_3310_, v_a_3311_, v_a_3312_, v_a_3313_, v_a_3314_, v_a_3315_);
return v___x_3317_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeyAux___boxed(lean_object* v_00_u03b1_3318_, lean_object* v_next_3319_, lean_object* v_rest_3320_, lean_object* v_a_3321_, lean_object* v_a_3322_, lean_object* v_a_3323_, lean_object* v_a_3324_, lean_object* v_a_3325_, lean_object* v_a_3326_){
_start:
{
lean_object* v_res_3327_; 
v_res_3327_ = l_Lean_Meta_LazyDiscrTree_dropKeyAux(v_00_u03b1_3318_, v_next_3319_, v_rest_3320_, v_a_3321_, v_a_3322_, v_a_3323_, v_a_3324_, v_a_3325_);
lean_dec(v_a_3325_);
lean_dec_ref(v_a_3324_);
lean_dec(v_a_3323_);
lean_dec_ref(v_a_3322_);
lean_dec(v_a_3321_);
lean_dec(v_rest_3320_);
return v_res_3327_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0(lean_object* v_00_u03b2_3328_, lean_object* v_m_3329_, lean_object* v_a_3330_, lean_object* v_fallback_3331_){
_start:
{
lean_object* v___x_3332_; 
v___x_3332_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_m_3329_, v_a_3330_, v_fallback_3331_);
return v___x_3332_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___boxed(lean_object* v_00_u03b2_3333_, lean_object* v_m_3334_, lean_object* v_a_3335_, lean_object* v_fallback_3336_){
_start:
{
lean_object* v_res_3337_; 
v_res_3337_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0(v_00_u03b2_3333_, v_m_3334_, v_a_3335_, v_fallback_3336_);
lean_dec(v_fallback_3336_);
lean_dec(v_a_3335_);
lean_dec_ref(v_m_3334_);
return v_res_3337_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0(lean_object* v_00_u03b2_3338_, lean_object* v_a_3339_, lean_object* v_fallback_3340_, lean_object* v_x_3341_){
_start:
{
lean_object* v___x_3342_; 
v___x_3342_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg(v_a_3339_, v_fallback_3340_, v_x_3341_);
return v___x_3342_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3343_, lean_object* v_a_3344_, lean_object* v_fallback_3345_, lean_object* v_x_3346_){
_start:
{
lean_object* v_res_3347_; 
v_res_3347_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0(v_00_u03b2_3343_, v_a_3344_, v_fallback_3345_, v_x_3346_);
lean_dec(v_x_3346_);
lean_dec(v_fallback_3345_);
lean_dec(v_a_3344_);
return v_res_3347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKey___redArg(lean_object* v_t_3348_, lean_object* v_path_3349_, lean_object* v_a_3350_, lean_object* v_a_3351_, lean_object* v_a_3352_, lean_object* v_a_3353_){
_start:
{
if (lean_obj_tag(v_path_3349_) == 0)
{
lean_object* v___x_3355_; 
v___x_3355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3355_, 0, v_t_3348_);
return v___x_3355_;
}
else
{
lean_object* v_head_3356_; lean_object* v_tail_3357_; lean_object* v_roots_3358_; lean_object* v___x_3359_; lean_object* v_idx_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; 
v_head_3356_ = lean_ctor_get(v_path_3349_, 0);
lean_inc(v_head_3356_);
v_tail_3357_ = lean_ctor_get(v_path_3349_, 1);
lean_inc(v_tail_3357_);
lean_dec_ref_known(v_path_3349_, 2);
v_roots_3358_ = lean_ctor_get(v_t_3348_, 1);
v___x_3359_ = lean_unsigned_to_nat(0u);
v_idx_3360_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_roots_3358_, v_head_3356_, v___x_3359_);
lean_dec(v_head_3356_);
v___x_3361_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_dropKeyAux___boxed), 9, 3);
lean_closure_set(v___x_3361_, 0, lean_box(0));
lean_closure_set(v___x_3361_, 1, v_idx_3360_);
lean_closure_set(v___x_3361_, 2, v_tail_3357_);
v___x_3362_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_t_3348_, v___x_3361_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_);
if (lean_obj_tag(v___x_3362_) == 0)
{
lean_object* v_a_3363_; lean_object* v___x_3365_; uint8_t v_isShared_3366_; uint8_t v_isSharedCheck_3371_; 
v_a_3363_ = lean_ctor_get(v___x_3362_, 0);
v_isSharedCheck_3371_ = !lean_is_exclusive(v___x_3362_);
if (v_isSharedCheck_3371_ == 0)
{
v___x_3365_ = v___x_3362_;
v_isShared_3366_ = v_isSharedCheck_3371_;
goto v_resetjp_3364_;
}
else
{
lean_inc(v_a_3363_);
lean_dec(v___x_3362_);
v___x_3365_ = lean_box(0);
v_isShared_3366_ = v_isSharedCheck_3371_;
goto v_resetjp_3364_;
}
v_resetjp_3364_:
{
lean_object* v_snd_3367_; lean_object* v___x_3369_; 
v_snd_3367_ = lean_ctor_get(v_a_3363_, 1);
lean_inc(v_snd_3367_);
lean_dec(v_a_3363_);
if (v_isShared_3366_ == 0)
{
lean_ctor_set(v___x_3365_, 0, v_snd_3367_);
v___x_3369_ = v___x_3365_;
goto v_reusejp_3368_;
}
else
{
lean_object* v_reuseFailAlloc_3370_; 
v_reuseFailAlloc_3370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3370_, 0, v_snd_3367_);
v___x_3369_ = v_reuseFailAlloc_3370_;
goto v_reusejp_3368_;
}
v_reusejp_3368_:
{
return v___x_3369_;
}
}
}
else
{
lean_object* v_a_3372_; lean_object* v___x_3374_; uint8_t v_isShared_3375_; uint8_t v_isSharedCheck_3379_; 
v_a_3372_ = lean_ctor_get(v___x_3362_, 0);
v_isSharedCheck_3379_ = !lean_is_exclusive(v___x_3362_);
if (v_isSharedCheck_3379_ == 0)
{
v___x_3374_ = v___x_3362_;
v_isShared_3375_ = v_isSharedCheck_3379_;
goto v_resetjp_3373_;
}
else
{
lean_inc(v_a_3372_);
lean_dec(v___x_3362_);
v___x_3374_ = lean_box(0);
v_isShared_3375_ = v_isSharedCheck_3379_;
goto v_resetjp_3373_;
}
v_resetjp_3373_:
{
lean_object* v___x_3377_; 
if (v_isShared_3375_ == 0)
{
v___x_3377_ = v___x_3374_;
goto v_reusejp_3376_;
}
else
{
lean_object* v_reuseFailAlloc_3378_; 
v_reuseFailAlloc_3378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3378_, 0, v_a_3372_);
v___x_3377_ = v_reuseFailAlloc_3378_;
goto v_reusejp_3376_;
}
v_reusejp_3376_:
{
return v___x_3377_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKey___redArg___boxed(lean_object* v_t_3380_, lean_object* v_path_3381_, lean_object* v_a_3382_, lean_object* v_a_3383_, lean_object* v_a_3384_, lean_object* v_a_3385_, lean_object* v_a_3386_){
_start:
{
lean_object* v_res_3387_; 
v_res_3387_ = l_Lean_Meta_LazyDiscrTree_dropKey___redArg(v_t_3380_, v_path_3381_, v_a_3382_, v_a_3383_, v_a_3384_, v_a_3385_);
lean_dec(v_a_3385_);
lean_dec_ref(v_a_3384_);
lean_dec(v_a_3383_);
lean_dec_ref(v_a_3382_);
return v_res_3387_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKey(lean_object* v_00_u03b1_3388_, lean_object* v_t_3389_, lean_object* v_path_3390_, lean_object* v_a_3391_, lean_object* v_a_3392_, lean_object* v_a_3393_, lean_object* v_a_3394_){
_start:
{
lean_object* v___x_3396_; 
v___x_3396_ = l_Lean_Meta_LazyDiscrTree_dropKey___redArg(v_t_3389_, v_path_3390_, v_a_3391_, v_a_3392_, v_a_3393_, v_a_3394_);
return v___x_3396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKey___boxed(lean_object* v_00_u03b1_3397_, lean_object* v_t_3398_, lean_object* v_path_3399_, lean_object* v_a_3400_, lean_object* v_a_3401_, lean_object* v_a_3402_, lean_object* v_a_3403_, lean_object* v_a_3404_){
_start:
{
lean_object* v_res_3405_; 
v_res_3405_ = l_Lean_Meta_LazyDiscrTree_dropKey(v_00_u03b1_3397_, v_t_3398_, v_path_3399_, v_a_3400_, v_a_3401_, v_a_3402_, v_a_3403_);
lean_dec(v_a_3403_);
lean_dec_ref(v_a_3402_);
lean_dec(v_a_3401_);
lean_dec_ref(v_a_3400_);
return v_res_3405_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg(lean_object* v_score_3408_, lean_object* v_e_3409_, lean_object* v_a_3410_){
_start:
{
lean_object* v___x_3411_; uint8_t v___x_3412_; 
v___x_3411_ = lean_array_get_size(v_a_3410_);
v___x_3412_ = lean_nat_dec_lt(v___x_3411_, v_score_3408_);
if (v___x_3412_ == 0)
{
lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; 
v___x_3413_ = lean_unsigned_to_nat(1u);
v___x_3414_ = lean_mk_empty_array_with_capacity(v___x_3413_);
v___x_3415_ = lean_array_push(v___x_3414_, v_e_3409_);
v___x_3416_ = lean_array_push(v_a_3410_, v___x_3415_);
return v___x_3416_;
}
else
{
lean_object* v___x_3417_; lean_object* v___x_3418_; 
v___x_3417_ = ((lean_object*)(l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg___closed__0));
v___x_3418_ = lean_array_push(v_a_3410_, v___x_3417_);
v_a_3410_ = v___x_3418_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg___boxed(lean_object* v_score_3420_, lean_object* v_e_3421_, lean_object* v_a_3422_){
_start:
{
lean_object* v_res_3423_; 
v_res_3423_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg(v_score_3420_, v_e_3421_, v_a_3422_);
lean_dec(v_score_3420_);
return v_res_3423_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop(lean_object* v_00_u03b1_3424_, lean_object* v_score_3425_, lean_object* v_e_3426_, lean_object* v_a_3427_){
_start:
{
lean_object* v___x_3428_; 
v___x_3428_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg(v_score_3425_, v_e_3426_, v_a_3427_);
return v___x_3428_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___boxed(lean_object* v_00_u03b1_3429_, lean_object* v_score_3430_, lean_object* v_e_3431_, lean_object* v_a_3432_){
_start:
{
lean_object* v_res_3433_; 
v_res_3433_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop(v_00_u03b1_3429_, v_score_3430_, v_e_3431_, v_a_3432_);
lean_dec(v_score_3430_);
return v_res_3433_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg(lean_object* v_r_3434_, lean_object* v_score_3435_, lean_object* v_e_3436_){
_start:
{
lean_object* v___x_3437_; lean_object* v___x_3438_; uint8_t v___x_3439_; 
v___x_3437_ = lean_array_get_size(v_e_3436_);
v___x_3438_ = lean_unsigned_to_nat(0u);
v___x_3439_ = lean_nat_dec_eq(v___x_3437_, v___x_3438_);
if (v___x_3439_ == 0)
{
lean_object* v___x_3440_; uint8_t v___x_3441_; 
v___x_3440_ = lean_array_get_size(v_r_3434_);
v___x_3441_ = lean_nat_dec_lt(v_score_3435_, v___x_3440_);
if (v___x_3441_ == 0)
{
lean_object* v___x_3442_; 
v___x_3442_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg(v_score_3435_, v_e_3436_, v_r_3434_);
return v___x_3442_;
}
else
{
lean_object* v_v_3443_; lean_object* v___x_3444_; lean_object* v_xs_x27_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; 
v_v_3443_ = lean_array_fget(v_r_3434_, v_score_3435_);
v___x_3444_ = lean_box(0);
v_xs_x27_3445_ = lean_array_fset(v_r_3434_, v_score_3435_, v___x_3444_);
v___x_3446_ = lean_array_push(v_v_3443_, v_e_3436_);
v___x_3447_ = lean_array_fset(v_xs_x27_3445_, v_score_3435_, v___x_3446_);
return v___x_3447_;
}
}
else
{
lean_dec_ref(v_e_3436_);
return v_r_3434_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg___boxed(lean_object* v_r_3448_, lean_object* v_score_3449_, lean_object* v_e_3450_){
_start:
{
lean_object* v_res_3451_; 
v_res_3451_ = l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg(v_r_3448_, v_score_3449_, v_e_3450_);
lean_dec(v_score_3449_);
return v_res_3451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_push(lean_object* v_00_u03b1_3452_, lean_object* v_r_3453_, lean_object* v_score_3454_, lean_object* v_e_3455_){
_start:
{
lean_object* v___x_3456_; 
v___x_3456_ = l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg(v_r_3453_, v_score_3454_, v_e_3455_);
return v___x_3456_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_push___boxed(lean_object* v_00_u03b1_3457_, lean_object* v_r_3458_, lean_object* v_score_3459_, lean_object* v_e_3460_){
_start:
{
lean_object* v_res_3461_; 
v_res_3461_ = l_Lean_Meta_LazyDiscrTree_MatchResult_push(v_00_u03b1_3457_, v_r_3458_, v_score_3459_, v_e_3460_);
lean_dec(v_score_3459_);
return v_res_3461_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg(lean_object* v_as_3462_, size_t v_i_3463_, size_t v_stop_3464_, lean_object* v_b_3465_){
_start:
{
uint8_t v___x_3466_; 
v___x_3466_ = lean_usize_dec_eq(v_i_3463_, v_stop_3464_);
if (v___x_3466_ == 0)
{
lean_object* v___x_3467_; lean_object* v___x_3468_; lean_object* v___x_3469_; size_t v___x_3470_; size_t v___x_3471_; 
v___x_3467_ = lean_array_uget_borrowed(v_as_3462_, v_i_3463_);
v___x_3468_ = lean_array_get_size(v___x_3467_);
v___x_3469_ = lean_nat_add(v_b_3465_, v___x_3468_);
lean_dec(v_b_3465_);
v___x_3470_ = ((size_t)1ULL);
v___x_3471_ = lean_usize_add(v_i_3463_, v___x_3470_);
v_i_3463_ = v___x_3471_;
v_b_3465_ = v___x_3469_;
goto _start;
}
else
{
return v_b_3465_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg___boxed(lean_object* v_as_3473_, lean_object* v_i_3474_, lean_object* v_stop_3475_, lean_object* v_b_3476_){
_start:
{
size_t v_i_boxed_3477_; size_t v_stop_boxed_3478_; lean_object* v_res_3479_; 
v_i_boxed_3477_ = lean_unbox_usize(v_i_3474_);
lean_dec(v_i_3474_);
v_stop_boxed_3478_ = lean_unbox_usize(v_stop_3475_);
lean_dec(v_stop_3475_);
v_res_3479_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg(v_as_3473_, v_i_boxed_3477_, v_stop_boxed_3478_, v_b_3476_);
lean_dec_ref(v_as_3473_);
return v_res_3479_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg(lean_object* v_as_3480_, size_t v_i_3481_, size_t v_stop_3482_, lean_object* v_b_3483_){
_start:
{
lean_object* v___y_3485_; uint8_t v___x_3489_; 
v___x_3489_ = lean_usize_dec_eq(v_i_3481_, v_stop_3482_);
if (v___x_3489_ == 0)
{
lean_object* v___x_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; uint8_t v___x_3493_; 
v___x_3490_ = lean_array_uget_borrowed(v_as_3480_, v_i_3481_);
v___x_3491_ = lean_unsigned_to_nat(0u);
v___x_3492_ = lean_array_get_size(v___x_3490_);
v___x_3493_ = lean_nat_dec_lt(v___x_3491_, v___x_3492_);
if (v___x_3493_ == 0)
{
v___y_3485_ = v_b_3483_;
goto v___jp_3484_;
}
else
{
size_t v___x_3494_; size_t v___x_3495_; lean_object* v___x_3496_; 
v___x_3494_ = ((size_t)0ULL);
v___x_3495_ = lean_usize_of_nat(v___x_3492_);
v___x_3496_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg(v___x_3490_, v___x_3494_, v___x_3495_, v_b_3483_);
v___y_3485_ = v___x_3496_;
goto v___jp_3484_;
}
}
else
{
return v_b_3483_;
}
v___jp_3484_:
{
size_t v___x_3486_; size_t v___x_3487_; 
v___x_3486_ = ((size_t)1ULL);
v___x_3487_ = lean_usize_add(v_i_3481_, v___x_3486_);
v_i_3481_ = v___x_3487_;
v_b_3483_ = v___y_3485_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg___boxed(lean_object* v_as_3497_, lean_object* v_i_3498_, lean_object* v_stop_3499_, lean_object* v_b_3500_){
_start:
{
size_t v_i_boxed_3501_; size_t v_stop_boxed_3502_; lean_object* v_res_3503_; 
v_i_boxed_3501_ = lean_unbox_usize(v_i_3498_);
lean_dec(v_i_3498_);
v_stop_boxed_3502_ = lean_unbox_usize(v_stop_3499_);
lean_dec(v_stop_3499_);
v_res_3503_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg(v_as_3497_, v_i_boxed_3501_, v_stop_boxed_3502_, v_b_3500_);
lean_dec_ref(v_as_3497_);
return v_res_3503_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg(lean_object* v_mr_3504_){
_start:
{
lean_object* v___x_3505_; lean_object* v___x_3506_; uint8_t v___x_3507_; 
v___x_3505_ = lean_unsigned_to_nat(0u);
v___x_3506_ = lean_array_get_size(v_mr_3504_);
v___x_3507_ = lean_nat_dec_lt(v___x_3505_, v___x_3506_);
if (v___x_3507_ == 0)
{
return v___x_3505_;
}
else
{
size_t v___x_3508_; size_t v___x_3509_; lean_object* v___x_3510_; 
v___x_3508_ = ((size_t)0ULL);
v___x_3509_ = lean_usize_of_nat(v___x_3506_);
v___x_3510_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg(v_mr_3504_, v___x_3508_, v___x_3509_, v___x_3505_);
return v___x_3510_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg___boxed(lean_object* v_mr_3511_){
_start:
{
lean_object* v_res_3512_; 
v_res_3512_ = l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg(v_mr_3511_);
lean_dec_ref(v_mr_3511_);
return v_res_3512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_size(lean_object* v_00_u03b1_3513_, lean_object* v_mr_3514_){
_start:
{
lean_object* v___x_3515_; 
v___x_3515_ = l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg(v_mr_3514_);
return v___x_3515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_size___boxed(lean_object* v_00_u03b1_3516_, lean_object* v_mr_3517_){
_start:
{
lean_object* v_res_3518_; 
v_res_3518_ = l_Lean_Meta_LazyDiscrTree_MatchResult_size(v_00_u03b1_3516_, v_mr_3517_);
lean_dec_ref(v_mr_3517_);
return v_res_3518_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0(lean_object* v_00_u03b1_3519_, lean_object* v_as_3520_, size_t v_i_3521_, size_t v_stop_3522_, lean_object* v_b_3523_){
_start:
{
lean_object* v___x_3524_; 
v___x_3524_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg(v_as_3520_, v_i_3521_, v_stop_3522_, v_b_3523_);
return v___x_3524_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___boxed(lean_object* v_00_u03b1_3525_, lean_object* v_as_3526_, lean_object* v_i_3527_, lean_object* v_stop_3528_, lean_object* v_b_3529_){
_start:
{
size_t v_i_boxed_3530_; size_t v_stop_boxed_3531_; lean_object* v_res_3532_; 
v_i_boxed_3530_ = lean_unbox_usize(v_i_3527_);
lean_dec(v_i_3527_);
v_stop_boxed_3531_ = lean_unbox_usize(v_stop_3528_);
lean_dec(v_stop_3528_);
v_res_3532_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0(v_00_u03b1_3525_, v_as_3526_, v_i_boxed_3530_, v_stop_boxed_3531_, v_b_3529_);
lean_dec_ref(v_as_3526_);
return v_res_3532_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1(lean_object* v_00_u03b1_3533_, lean_object* v_as_3534_, size_t v_i_3535_, size_t v_stop_3536_, lean_object* v_b_3537_){
_start:
{
lean_object* v___x_3538_; 
v___x_3538_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg(v_as_3534_, v_i_3535_, v_stop_3536_, v_b_3537_);
return v___x_3538_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___boxed(lean_object* v_00_u03b1_3539_, lean_object* v_as_3540_, lean_object* v_i_3541_, lean_object* v_stop_3542_, lean_object* v_b_3543_){
_start:
{
size_t v_i_boxed_3544_; size_t v_stop_boxed_3545_; lean_object* v_res_3546_; 
v_i_boxed_3544_ = lean_unbox_usize(v_i_3541_);
lean_dec(v_i_3541_);
v_stop_boxed_3545_ = lean_unbox_usize(v_stop_3542_);
lean_dec(v_stop_3542_);
v_res_3546_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1(v_00_u03b1_3539_, v_as_3540_, v_i_boxed_3544_, v_stop_boxed_3545_, v_b_3543_);
lean_dec_ref(v_as_3540_);
return v_res_3546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__0(lean_object* v_f_3547_, lean_object* v_j_3548_, lean_object* v_x_3549_){
_start:
{
lean_object* v___x_3550_; 
v___x_3550_ = lean_apply_2(v_f_3547_, v_j_3548_, v_x_3549_);
return v___x_3550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1(lean_object* v___f_3570_, lean_object* v_x1_3571_, lean_object* v_x2_3572_){
_start:
{
lean_object* v___x_3573_; size_t v_sz_3574_; size_t v___x_3575_; lean_object* v___x_3576_; lean_object* v___x_3577_; 
v___x_3573_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__9));
v_sz_3574_ = lean_array_size(v_x2_3572_);
v___x_3575_ = ((size_t)0ULL);
v___x_3576_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3573_, v___f_3570_, v_sz_3574_, v___x_3575_, v_x2_3572_);
v___x_3577_ = l_Array_append___redArg(v_x1_3571_, v___x_3576_);
lean_dec(v___x_3576_);
return v___x_3577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__2(lean_object* v_n_3578_, lean_object* v_mr_3579_, lean_object* v_f_3580_, lean_object* v_i_3581_, lean_object* v_x_3582_, lean_object* v_r_3583_){
_start:
{
lean_object* v___x_3584_; lean_object* v___x_3585_; lean_object* v_j_3586_; lean_object* v_b_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; uint8_t v___x_3591_; 
v___x_3584_ = lean_unsigned_to_nat(1u);
v___x_3585_ = lean_nat_sub(v_n_3578_, v___x_3584_);
v_j_3586_ = lean_nat_sub(v___x_3585_, v_i_3581_);
lean_dec(v___x_3585_);
v_b_3587_ = lean_array_fget_borrowed(v_mr_3579_, v_j_3586_);
v___x_3588_ = lean_unsigned_to_nat(0u);
v___x_3589_ = lean_array_get_size(v_b_3587_);
v___x_3590_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__9));
v___x_3591_ = lean_nat_dec_lt(v___x_3588_, v___x_3589_);
if (v___x_3591_ == 0)
{
lean_dec(v_j_3586_);
lean_dec(v_f_3580_);
return v_r_3583_;
}
else
{
lean_object* v___f_3592_; lean_object* v___f_3593_; size_t v___x_3594_; size_t v___x_3595_; lean_object* v___x_3596_; 
v___f_3592_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3592_, 0, v_f_3580_);
lean_closure_set(v___f_3592_, 1, v_j_3586_);
v___f_3593_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1), 3, 1);
lean_closure_set(v___f_3593_, 0, v___f_3592_);
v___x_3594_ = ((size_t)0ULL);
v___x_3595_ = lean_usize_of_nat(v___x_3589_);
lean_inc(v_b_3587_);
v___x_3596_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3590_, v___f_3593_, v_b_3587_, v___x_3594_, v___x_3595_, v_r_3583_);
return v___x_3596_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__2___boxed(lean_object* v_n_3597_, lean_object* v_mr_3598_, lean_object* v_f_3599_, lean_object* v_i_3600_, lean_object* v_x_3601_, lean_object* v_r_3602_){
_start:
{
lean_object* v_res_3603_; 
v_res_3603_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__2(v_n_3597_, v_mr_3598_, v_f_3599_, v_i_3600_, v_x_3601_, v_r_3602_);
lean_dec(v_i_3600_);
lean_dec_ref(v_mr_3598_);
lean_dec(v_n_3597_);
return v_res_3603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg(lean_object* v_mr_3604_, lean_object* v_a_3605_, lean_object* v_f_3606_){
_start:
{
lean_object* v_n_3607_; lean_object* v___f_3608_; lean_object* v___x_3609_; 
v_n_3607_ = lean_array_get_size(v_mr_3604_);
v___f_3608_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__2___boxed), 6, 3);
lean_closure_set(v___f_3608_, 0, v_n_3607_);
lean_closure_set(v___f_3608_, 1, v_mr_3604_);
lean_closure_set(v___f_3608_, 2, v_f_3606_);
v___x_3609_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop(lean_box(0), v_n_3607_, v___f_3608_, v_n_3607_, lean_box(0), v_a_3605_);
return v___x_3609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux(lean_object* v_00_u03b1_3610_, lean_object* v_00_u03b2_3611_, lean_object* v_mr_3612_, lean_object* v_a_3613_, lean_object* v_f_3614_){
_start:
{
lean_object* v___x_3615_; 
v___x_3615_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg(v_mr_3612_, v_a_3613_, v_f_3614_);
return v___x_3615_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg(size_t v_sz_3616_, size_t v_i_3617_, lean_object* v_bs_3618_){
_start:
{
uint8_t v___x_3619_; 
v___x_3619_ = lean_usize_dec_lt(v_i_3617_, v_sz_3616_);
if (v___x_3619_ == 0)
{
return v_bs_3618_;
}
else
{
lean_object* v_v_3620_; lean_object* v___x_3621_; lean_object* v_bs_x27_3622_; size_t v___x_3623_; size_t v___x_3624_; lean_object* v___x_3625_; 
v_v_3620_ = lean_array_uget(v_bs_3618_, v_i_3617_);
v___x_3621_ = lean_unsigned_to_nat(0u);
v_bs_x27_3622_ = lean_array_uset(v_bs_3618_, v_i_3617_, v___x_3621_);
v___x_3623_ = ((size_t)1ULL);
v___x_3624_ = lean_usize_add(v_i_3617_, v___x_3623_);
v___x_3625_ = lean_array_uset(v_bs_x27_3622_, v_i_3617_, v_v_3620_);
v_i_3617_ = v___x_3624_;
v_bs_3618_ = v___x_3625_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg___boxed(lean_object* v_sz_3627_, lean_object* v_i_3628_, lean_object* v_bs_3629_){
_start:
{
size_t v_sz_boxed_3630_; size_t v_i_boxed_3631_; lean_object* v_res_3632_; 
v_sz_boxed_3630_ = lean_unbox_usize(v_sz_3627_);
lean_dec(v_sz_3627_);
v_i_boxed_3631_ = lean_unbox_usize(v_i_3628_);
lean_dec(v_i_3628_);
v_res_3632_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg(v_sz_boxed_3630_, v_i_boxed_3631_, v_bs_3629_);
return v_res_3632_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg(lean_object* v_as_3633_, size_t v_i_3634_, size_t v_stop_3635_, lean_object* v_b_3636_){
_start:
{
uint8_t v___x_3637_; 
v___x_3637_ = lean_usize_dec_eq(v_i_3634_, v_stop_3635_);
if (v___x_3637_ == 0)
{
lean_object* v___x_3638_; size_t v_sz_3639_; size_t v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; size_t v___x_3643_; size_t v___x_3644_; 
v___x_3638_ = lean_array_uget_borrowed(v_as_3633_, v_i_3634_);
v_sz_3639_ = lean_array_size(v___x_3638_);
v___x_3640_ = ((size_t)0ULL);
lean_inc(v___x_3638_);
v___x_3641_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg(v_sz_3639_, v___x_3640_, v___x_3638_);
v___x_3642_ = l_Array_append___redArg(v_b_3636_, v___x_3641_);
lean_dec_ref(v___x_3641_);
v___x_3643_ = ((size_t)1ULL);
v___x_3644_ = lean_usize_add(v_i_3634_, v___x_3643_);
v_i_3634_ = v___x_3644_;
v_b_3636_ = v___x_3642_;
goto _start;
}
else
{
return v_b_3636_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg___boxed(lean_object* v_as_3646_, lean_object* v_i_3647_, lean_object* v_stop_3648_, lean_object* v_b_3649_){
_start:
{
size_t v_i_boxed_3650_; size_t v_stop_boxed_3651_; lean_object* v_res_3652_; 
v_i_boxed_3650_ = lean_unbox_usize(v_i_3647_);
lean_dec(v_i_3647_);
v_stop_boxed_3651_ = lean_unbox_usize(v_stop_3648_);
lean_dec(v_stop_3648_);
v_res_3652_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg(v_as_3646_, v_i_boxed_3650_, v_stop_boxed_3651_, v_b_3649_);
lean_dec_ref(v_as_3646_);
return v_res_3652_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg(lean_object* v_n_3653_, lean_object* v_aa_3654_, lean_object* v_n_3655_, lean_object* v_j_3656_, lean_object* v_a_3657_){
_start:
{
lean_object* v_zero_3658_; uint8_t v_isZero_3659_; 
v_zero_3658_ = lean_unsigned_to_nat(0u);
v_isZero_3659_ = lean_nat_dec_eq(v_j_3656_, v_zero_3658_);
if (v_isZero_3659_ == 1)
{
lean_dec(v_j_3656_);
return v_a_3657_;
}
else
{
lean_object* v_one_3660_; lean_object* v_n_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v_j_3664_; lean_object* v_b_3665_; lean_object* v___x_3666_; uint8_t v___x_3667_; 
v_one_3660_ = lean_unsigned_to_nat(1u);
v_n_3661_ = lean_nat_sub(v_j_3656_, v_one_3660_);
v___x_3662_ = lean_nat_sub(v_n_3655_, v_j_3656_);
lean_dec(v_j_3656_);
v___x_3663_ = lean_nat_sub(v_n_3653_, v_one_3660_);
v_j_3664_ = lean_nat_sub(v___x_3663_, v___x_3662_);
lean_dec(v___x_3662_);
lean_dec(v___x_3663_);
v_b_3665_ = lean_array_fget_borrowed(v_aa_3654_, v_j_3664_);
lean_dec(v_j_3664_);
v___x_3666_ = lean_array_get_size(v_b_3665_);
v___x_3667_ = lean_nat_dec_lt(v_zero_3658_, v___x_3666_);
if (v___x_3667_ == 0)
{
v_j_3656_ = v_n_3661_;
goto _start;
}
else
{
size_t v___x_3669_; size_t v___x_3670_; lean_object* v___x_3671_; 
v___x_3669_ = ((size_t)0ULL);
v___x_3670_ = lean_usize_of_nat(v___x_3666_);
v___x_3671_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg(v_b_3665_, v___x_3669_, v___x_3670_, v_a_3657_);
v_j_3656_ = v_n_3661_;
v_a_3657_ = v___x_3671_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg___boxed(lean_object* v_n_3673_, lean_object* v_aa_3674_, lean_object* v_n_3675_, lean_object* v_j_3676_, lean_object* v_a_3677_){
_start:
{
lean_object* v_res_3678_; 
v_res_3678_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg(v_n_3673_, v_aa_3674_, v_n_3675_, v_j_3676_, v_a_3677_);
lean_dec(v_n_3675_);
lean_dec_ref(v_aa_3674_);
lean_dec(v_n_3673_);
return v_res_3678_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg(lean_object* v_mr_3679_, lean_object* v_a_3680_){
_start:
{
lean_object* v_n_3681_; lean_object* v___x_3682_; 
v_n_3681_ = lean_array_get_size(v_mr_3679_);
v___x_3682_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg(v_n_3681_, v_mr_3679_, v_n_3681_, v_n_3681_, v_a_3680_);
return v___x_3682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg___boxed(lean_object* v_mr_3683_, lean_object* v_a_3684_){
_start:
{
lean_object* v_res_3685_; 
v_res_3685_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg(v_mr_3683_, v_a_3684_);
lean_dec_ref(v_mr_3683_);
return v_res_3685_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults___redArg(lean_object* v_mr_3686_, lean_object* v_a_3687_){
_start:
{
lean_object* v___x_3688_; 
v___x_3688_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg(v_mr_3686_, v_a_3687_);
return v___x_3688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults___redArg___boxed(lean_object* v_mr_3689_, lean_object* v_a_3690_){
_start:
{
lean_object* v_res_3691_; 
v_res_3691_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults___redArg(v_mr_3689_, v_a_3690_);
lean_dec_ref(v_mr_3689_);
return v_res_3691_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults(lean_object* v_00_u03b1_3692_, lean_object* v_mr_3693_, lean_object* v_a_3694_){
_start:
{
lean_object* v___x_3695_; 
v___x_3695_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg(v_mr_3693_, v_a_3694_);
return v___x_3695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults___boxed(lean_object* v_00_u03b1_3696_, lean_object* v_mr_3697_, lean_object* v_a_3698_){
_start:
{
lean_object* v_res_3699_; 
v_res_3699_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults(v_00_u03b1_3696_, v_mr_3697_, v_a_3698_);
lean_dec_ref(v_mr_3697_);
return v_res_3699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0(lean_object* v_00_u03b1_3700_, lean_object* v_mr_3701_, lean_object* v_a_3702_){
_start:
{
lean_object* v___x_3703_; 
v___x_3703_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg(v_mr_3701_, v_a_3702_);
return v___x_3703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___boxed(lean_object* v_00_u03b1_3704_, lean_object* v_mr_3705_, lean_object* v_a_3706_){
_start:
{
lean_object* v_res_3707_; 
v_res_3707_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0(v_00_u03b1_3704_, v_mr_3705_, v_a_3706_);
lean_dec_ref(v_mr_3705_);
return v_res_3707_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0(lean_object* v_00_u03b1_3708_, size_t v_sz_3709_, size_t v_i_3710_, lean_object* v_bs_3711_){
_start:
{
lean_object* v___x_3712_; 
v___x_3712_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg(v_sz_3709_, v_i_3710_, v_bs_3711_);
return v___x_3712_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3713_, lean_object* v_sz_3714_, lean_object* v_i_3715_, lean_object* v_bs_3716_){
_start:
{
size_t v_sz_boxed_3717_; size_t v_i_boxed_3718_; lean_object* v_res_3719_; 
v_sz_boxed_3717_ = lean_unbox_usize(v_sz_3714_);
lean_dec(v_sz_3714_);
v_i_boxed_3718_ = lean_unbox_usize(v_i_3715_);
lean_dec(v_i_3715_);
v_res_3719_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0(v_00_u03b1_3713_, v_sz_boxed_3717_, v_i_boxed_3718_, v_bs_3716_);
return v_res_3719_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1(lean_object* v_00_u03b1_3720_, lean_object* v_as_3721_, size_t v_i_3722_, size_t v_stop_3723_, lean_object* v_b_3724_){
_start:
{
lean_object* v___x_3725_; 
v___x_3725_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg(v_as_3721_, v_i_3722_, v_stop_3723_, v_b_3724_);
return v___x_3725_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3726_, lean_object* v_as_3727_, lean_object* v_i_3728_, lean_object* v_stop_3729_, lean_object* v_b_3730_){
_start:
{
size_t v_i_boxed_3731_; size_t v_stop_boxed_3732_; lean_object* v_res_3733_; 
v_i_boxed_3731_ = lean_unbox_usize(v_i_3728_);
lean_dec(v_i_3728_);
v_stop_boxed_3732_ = lean_unbox_usize(v_stop_3729_);
lean_dec(v_stop_3729_);
v_res_3733_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1(v_00_u03b1_3726_, v_as_3727_, v_i_boxed_3731_, v_stop_boxed_3732_, v_b_3730_);
lean_dec_ref(v_as_3727_);
return v_res_3733_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2(lean_object* v_00_u03b1_3734_, lean_object* v_n_3735_, lean_object* v_aa_3736_, lean_object* v_n_3737_, lean_object* v_j_3738_, lean_object* v_a_3739_, lean_object* v_a_3740_){
_start:
{
lean_object* v___x_3741_; 
v___x_3741_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg(v_n_3735_, v_aa_3736_, v_n_3737_, v_j_3738_, v_a_3740_);
return v___x_3741_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3742_, lean_object* v_n_3743_, lean_object* v_aa_3744_, lean_object* v_n_3745_, lean_object* v_j_3746_, lean_object* v_a_3747_, lean_object* v_a_3748_){
_start:
{
lean_object* v_res_3749_; 
v_res_3749_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2(v_00_u03b1_3742_, v_n_3743_, v_aa_3744_, v_n_3745_, v_j_3746_, v_a_3747_, v_a_3748_);
lean_dec(v_n_3745_);
lean_dec_ref(v_aa_3744_);
lean_dec(v_n_3743_);
return v_res_3749_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___lam__0(lean_object* v_snd_3757_, lean_object* v___x_3758_, lean_object* v_score_3759_, lean_object* v___x_3760_, lean_object* v_k_3761_, lean_object* v_args_3762_, lean_object* v_cases_3763_){
_start:
{
lean_object* v___x_3764_; 
v___x_3764_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_snd_3757_, v_k_3761_);
if (lean_obj_tag(v___x_3764_) == 0)
{
lean_dec_ref(v___x_3758_);
return v_cases_3763_;
}
else
{
lean_object* v_val_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; 
v_val_3765_ = lean_ctor_get(v___x_3764_, 0);
lean_inc(v_val_3765_);
lean_dec_ref_known(v___x_3764_, 1);
v___x_3766_ = l_Array_append___redArg(v___x_3758_, v_args_3762_);
v___x_3767_ = lean_nat_add(v_score_3759_, v___x_3760_);
v___x_3768_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3768_, 0, v___x_3766_);
lean_ctor_set(v___x_3768_, 1, v___x_3767_);
lean_ctor_set(v___x_3768_, 2, v_val_3765_);
v___x_3769_ = lean_array_push(v_cases_3763_, v___x_3768_);
return v___x_3769_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___lam__0___boxed(lean_object* v_snd_3770_, lean_object* v___x_3771_, lean_object* v_score_3772_, lean_object* v___x_3773_, lean_object* v_k_3774_, lean_object* v_args_3775_, lean_object* v_cases_3776_){
_start:
{
lean_object* v_res_3777_; 
v_res_3777_ = l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___lam__0(v_snd_3770_, v___x_3771_, v_score_3772_, v___x_3773_, v_k_3774_, v_args_3775_, v_cases_3776_);
lean_dec_ref(v_args_3775_);
lean_dec(v_k_3774_);
lean_dec(v___x_3773_);
lean_dec(v_score_3772_);
lean_dec_ref(v_snd_3770_);
return v_res_3777_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(lean_object* v_cases_3778_, lean_object* v_result_3779_, lean_object* v_a_3780_, lean_object* v_a_3781_, lean_object* v_a_3782_, lean_object* v_a_3783_, lean_object* v_a_3784_){
_start:
{
lean_object* v___x_3786_; lean_object* v___x_3787_; uint8_t v___x_3788_; 
v___x_3786_ = lean_array_get_size(v_cases_3778_);
v___x_3787_ = lean_unsigned_to_nat(0u);
v___x_3788_ = lean_nat_dec_eq(v___x_3786_, v___x_3787_);
if (v___x_3788_ == 0)
{
lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v_ca_3792_; lean_object* v_todo_3793_; lean_object* v_score_3794_; lean_object* v_c_3795_; lean_object* v___x_3797_; uint8_t v_isShared_3798_; uint8_t v_isSharedCheck_3861_; 
v___x_3789_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedPartialMatch_default));
v___x_3790_ = lean_unsigned_to_nat(1u);
v___x_3791_ = lean_nat_sub(v___x_3786_, v___x_3790_);
v_ca_3792_ = lean_array_get(v___x_3789_, v_cases_3778_, v___x_3791_);
lean_dec(v___x_3791_);
v_todo_3793_ = lean_ctor_get(v_ca_3792_, 0);
v_score_3794_ = lean_ctor_get(v_ca_3792_, 1);
v_c_3795_ = lean_ctor_get(v_ca_3792_, 2);
v_isSharedCheck_3861_ = !lean_is_exclusive(v_ca_3792_);
if (v_isSharedCheck_3861_ == 0)
{
v___x_3797_ = v_ca_3792_;
v_isShared_3798_ = v_isSharedCheck_3861_;
goto v_resetjp_3796_;
}
else
{
lean_inc(v_c_3795_);
lean_inc(v_score_3794_);
lean_inc(v_todo_3793_);
lean_dec(v_ca_3792_);
v___x_3797_ = lean_box(0);
v_isShared_3798_ = v_isSharedCheck_3861_;
goto v_resetjp_3796_;
}
v_resetjp_3796_:
{
lean_object* v___x_3799_; lean_object* v_cases_3800_; lean_object* v___x_3801_; 
v___x_3799_ = l_Lean_instInhabitedExpr;
v_cases_3800_ = lean_array_pop(v_cases_3778_);
v___x_3801_ = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_c_3795_, v_a_3780_, v_a_3781_, v_a_3782_, v_a_3783_, v_a_3784_);
lean_dec(v_c_3795_);
if (lean_obj_tag(v___x_3801_) == 0)
{
lean_object* v_a_3802_; lean_object* v___y_3804_; uint8_t v___y_3805_; lean_object* v___y_3806_; lean_object* v___y_3807_; lean_object* v_snd_3830_; lean_object* v_fst_3831_; lean_object* v_fst_3832_; lean_object* v_snd_3833_; lean_object* v___x_3834_; uint8_t v___y_3836_; uint8_t v___x_3846_; 
v_a_3802_ = lean_ctor_get(v___x_3801_, 0);
lean_inc(v_a_3802_);
lean_dec_ref_known(v___x_3801_, 1);
v_snd_3830_ = lean_ctor_get(v_a_3802_, 1);
lean_inc(v_snd_3830_);
v_fst_3831_ = lean_ctor_get(v_a_3802_, 0);
lean_inc(v_fst_3831_);
lean_dec(v_a_3802_);
v_fst_3832_ = lean_ctor_get(v_snd_3830_, 0);
lean_inc(v_fst_3832_);
v_snd_3833_ = lean_ctor_get(v_snd_3830_, 1);
lean_inc(v_snd_3833_);
lean_dec(v_snd_3830_);
v___x_3834_ = lean_array_get_size(v_todo_3793_);
v___x_3846_ = lean_nat_dec_eq(v___x_3834_, v___x_3787_);
if (v___x_3846_ == 0)
{
uint8_t v___x_3847_; 
lean_dec(v_fst_3831_);
v___x_3847_ = lean_nat_dec_eq(v_fst_3832_, v___x_3787_);
if (v___x_3847_ == 0)
{
v___y_3836_ = v___x_3846_;
goto v___jp_3835_;
}
else
{
lean_object* v_size_3848_; uint8_t v___x_3849_; 
v_size_3848_ = lean_ctor_get(v_snd_3833_, 0);
v___x_3849_ = lean_nat_dec_eq(v_size_3848_, v___x_3787_);
if (v___x_3849_ == 0)
{
v___y_3836_ = v___x_3849_;
goto v___jp_3835_;
}
else
{
lean_dec(v_snd_3833_);
lean_dec(v_fst_3832_);
lean_del_object(v___x_3797_);
lean_dec(v_score_3794_);
lean_dec_ref(v_todo_3793_);
v_cases_3778_ = v_cases_3800_;
goto _start;
}
}
}
else
{
lean_object* v___x_3851_; 
lean_dec(v_snd_3833_);
lean_dec(v_fst_3832_);
lean_del_object(v___x_3797_);
lean_dec_ref(v_todo_3793_);
v___x_3851_ = l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg(v_result_3779_, v_score_3794_, v_fst_3831_);
lean_dec(v_score_3794_);
v_cases_3778_ = v_cases_3800_;
v_result_3779_ = v___x_3851_;
goto _start;
}
v___jp_3803_:
{
uint8_t v___x_3808_; lean_object* v___x_3809_; 
v___x_3808_ = 1;
v___x_3809_ = l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(v___y_3806_, v___x_3808_, v___y_3805_, v_a_3781_, v_a_3782_, v_a_3783_, v_a_3784_);
if (lean_obj_tag(v___x_3809_) == 0)
{
lean_object* v_a_3810_; lean_object* v_fst_3811_; 
v_a_3810_ = lean_ctor_get(v___x_3809_, 0);
lean_inc(v_a_3810_);
lean_dec_ref_known(v___x_3809_, 1);
v_fst_3811_ = lean_ctor_get(v_a_3810_, 0);
lean_inc(v_fst_3811_);
switch(lean_obj_tag(v_fst_3811_))
{
case 3:
{
lean_dec(v_a_3810_);
lean_dec_ref(v___y_3804_);
v_cases_3778_ = v___y_3807_;
goto _start;
}
case 5:
{
lean_object* v_snd_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; lean_object* v___x_3817_; 
v_snd_3813_ = lean_ctor_get(v_a_3810_, 1);
lean_inc(v_snd_3813_);
lean_dec(v_a_3810_);
v___x_3814_ = lean_box(4);
v___x_3815_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
lean_inc_ref(v___y_3804_);
v___x_3816_ = lean_apply_3(v___y_3804_, v___x_3814_, v___x_3815_, v___y_3807_);
v___x_3817_ = lean_apply_3(v___y_3804_, v_fst_3811_, v_snd_3813_, v___x_3816_);
v_cases_3778_ = v___x_3817_;
goto _start;
}
default: 
{
lean_object* v_snd_3819_; lean_object* v___x_3820_; 
v_snd_3819_ = lean_ctor_get(v_a_3810_, 1);
lean_inc(v_snd_3819_);
lean_dec(v_a_3810_);
v___x_3820_ = lean_apply_3(v___y_3804_, v_fst_3811_, v_snd_3819_, v___y_3807_);
v_cases_3778_ = v___x_3820_;
goto _start;
}
}
}
else
{
lean_object* v_a_3822_; lean_object* v___x_3824_; uint8_t v_isShared_3825_; uint8_t v_isSharedCheck_3829_; 
lean_dec_ref(v___y_3807_);
lean_dec_ref(v___y_3804_);
lean_dec_ref(v_result_3779_);
v_a_3822_ = lean_ctor_get(v___x_3809_, 0);
v_isSharedCheck_3829_ = !lean_is_exclusive(v___x_3809_);
if (v_isSharedCheck_3829_ == 0)
{
v___x_3824_ = v___x_3809_;
v_isShared_3825_ = v_isSharedCheck_3829_;
goto v_resetjp_3823_;
}
else
{
lean_inc(v_a_3822_);
lean_dec(v___x_3809_);
v___x_3824_ = lean_box(0);
v_isShared_3825_ = v_isSharedCheck_3829_;
goto v_resetjp_3823_;
}
v_resetjp_3823_:
{
lean_object* v___x_3827_; 
if (v_isShared_3825_ == 0)
{
v___x_3827_ = v___x_3824_;
goto v_reusejp_3826_;
}
else
{
lean_object* v_reuseFailAlloc_3828_; 
v_reuseFailAlloc_3828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3828_, 0, v_a_3822_);
v___x_3827_ = v_reuseFailAlloc_3828_;
goto v_reusejp_3826_;
}
v_reusejp_3826_:
{
return v___x_3827_;
}
}
}
}
v___jp_3835_:
{
lean_object* v___x_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v___f_3840_; uint8_t v___x_3841_; 
v___x_3837_ = lean_nat_sub(v___x_3834_, v___x_3790_);
v___x_3838_ = lean_array_get(v___x_3799_, v_todo_3793_, v___x_3837_);
lean_dec(v___x_3837_);
v___x_3839_ = lean_array_pop(v_todo_3793_);
lean_inc(v_score_3794_);
lean_inc_ref(v___x_3839_);
v___f_3840_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___lam__0___boxed), 7, 4);
lean_closure_set(v___f_3840_, 0, v_snd_3833_);
lean_closure_set(v___f_3840_, 1, v___x_3839_);
lean_closure_set(v___f_3840_, 2, v_score_3794_);
lean_closure_set(v___f_3840_, 3, v___x_3790_);
v___x_3841_ = lean_nat_dec_eq(v_fst_3832_, v___x_3787_);
if (v___x_3841_ == 0)
{
lean_object* v___x_3843_; 
if (v_isShared_3798_ == 0)
{
lean_ctor_set(v___x_3797_, 2, v_fst_3832_);
lean_ctor_set(v___x_3797_, 0, v___x_3839_);
v___x_3843_ = v___x_3797_;
goto v_reusejp_3842_;
}
else
{
lean_object* v_reuseFailAlloc_3845_; 
v_reuseFailAlloc_3845_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3845_, 0, v___x_3839_);
lean_ctor_set(v_reuseFailAlloc_3845_, 1, v_score_3794_);
lean_ctor_set(v_reuseFailAlloc_3845_, 2, v_fst_3832_);
v___x_3843_ = v_reuseFailAlloc_3845_;
goto v_reusejp_3842_;
}
v_reusejp_3842_:
{
lean_object* v___x_3844_; 
v___x_3844_ = lean_array_push(v_cases_3800_, v___x_3843_);
v___y_3804_ = v___f_3840_;
v___y_3805_ = v___y_3836_;
v___y_3806_ = v___x_3838_;
v___y_3807_ = v___x_3844_;
goto v___jp_3803_;
}
}
else
{
lean_dec_ref(v___x_3839_);
lean_dec(v_fst_3832_);
lean_del_object(v___x_3797_);
lean_dec(v_score_3794_);
v___y_3804_ = v___f_3840_;
v___y_3805_ = v___y_3836_;
v___y_3806_ = v___x_3838_;
v___y_3807_ = v_cases_3800_;
goto v___jp_3803_;
}
}
}
else
{
lean_object* v_a_3853_; lean_object* v___x_3855_; uint8_t v_isShared_3856_; uint8_t v_isSharedCheck_3860_; 
lean_dec_ref(v_cases_3800_);
lean_del_object(v___x_3797_);
lean_dec(v_score_3794_);
lean_dec_ref(v_todo_3793_);
lean_dec_ref(v_result_3779_);
v_a_3853_ = lean_ctor_get(v___x_3801_, 0);
v_isSharedCheck_3860_ = !lean_is_exclusive(v___x_3801_);
if (v_isSharedCheck_3860_ == 0)
{
v___x_3855_ = v___x_3801_;
v_isShared_3856_ = v_isSharedCheck_3860_;
goto v_resetjp_3854_;
}
else
{
lean_inc(v_a_3853_);
lean_dec(v___x_3801_);
v___x_3855_ = lean_box(0);
v_isShared_3856_ = v_isSharedCheck_3860_;
goto v_resetjp_3854_;
}
v_resetjp_3854_:
{
lean_object* v___x_3858_; 
if (v_isShared_3856_ == 0)
{
v___x_3858_ = v___x_3855_;
goto v_reusejp_3857_;
}
else
{
lean_object* v_reuseFailAlloc_3859_; 
v_reuseFailAlloc_3859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3859_, 0, v_a_3853_);
v___x_3858_ = v_reuseFailAlloc_3859_;
goto v_reusejp_3857_;
}
v_reusejp_3857_:
{
return v___x_3858_;
}
}
}
}
}
else
{
lean_object* v___x_3862_; 
lean_dec_ref(v_cases_3778_);
v___x_3862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3862_, 0, v_result_3779_);
return v___x_3862_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___boxed(lean_object* v_cases_3863_, lean_object* v_result_3864_, lean_object* v_a_3865_, lean_object* v_a_3866_, lean_object* v_a_3867_, lean_object* v_a_3868_, lean_object* v_a_3869_, lean_object* v_a_3870_){
_start:
{
lean_object* v_res_3871_; 
v_res_3871_ = l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(v_cases_3863_, v_result_3864_, v_a_3865_, v_a_3866_, v_a_3867_, v_a_3868_, v_a_3869_);
lean_dec(v_a_3869_);
lean_dec_ref(v_a_3868_);
lean_dec(v_a_3867_);
lean_dec_ref(v_a_3866_);
lean_dec(v_a_3865_);
return v_res_3871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop(lean_object* v_00_u03b1_3872_, lean_object* v_cases_3873_, lean_object* v_result_3874_, lean_object* v_a_3875_, lean_object* v_a_3876_, lean_object* v_a_3877_, lean_object* v_a_3878_, lean_object* v_a_3879_){
_start:
{
lean_object* v___x_3881_; 
v___x_3881_ = l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(v_cases_3873_, v_result_3874_, v_a_3875_, v_a_3876_, v_a_3877_, v_a_3878_, v_a_3879_);
return v___x_3881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___boxed(lean_object* v_00_u03b1_3882_, lean_object* v_cases_3883_, lean_object* v_result_3884_, lean_object* v_a_3885_, lean_object* v_a_3886_, lean_object* v_a_3887_, lean_object* v_a_3888_, lean_object* v_a_3889_, lean_object* v_a_3890_){
_start:
{
lean_object* v_res_3891_; 
v_res_3891_ = l_Lean_Meta_LazyDiscrTree_getMatchLoop(v_00_u03b1_3882_, v_cases_3883_, v_result_3884_, v_a_3885_, v_a_3886_, v_a_3887_, v_a_3888_, v_a_3889_);
lean_dec(v_a_3889_);
lean_dec_ref(v_a_3888_);
lean_dec(v_a_3887_);
lean_dec_ref(v_a_3886_);
lean_dec(v_a_3885_);
return v_res_3891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult___redArg(lean_object* v_root_3894_, lean_object* v_a_3895_, lean_object* v_a_3896_, lean_object* v_a_3897_, lean_object* v_a_3898_, lean_object* v_a_3899_){
_start:
{
lean_object* v___x_3901_; lean_object* v___x_3902_; 
v___x_3901_ = lean_box(3);
v___x_3902_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_root_3894_, v___x_3901_);
if (lean_obj_tag(v___x_3902_) == 0)
{
lean_object* v___x_3903_; lean_object* v___x_3904_; 
v___x_3903_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___closed__0));
v___x_3904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3904_, 0, v___x_3903_);
return v___x_3904_;
}
else
{
lean_object* v_val_3905_; lean_object* v___x_3906_; 
v_val_3905_ = lean_ctor_get(v___x_3902_, 0);
lean_inc(v_val_3905_);
lean_dec_ref_known(v___x_3902_, 1);
v___x_3906_ = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_val_3905_, v_a_3895_, v_a_3896_, v_a_3897_, v_a_3898_, v_a_3899_);
lean_dec(v_val_3905_);
if (lean_obj_tag(v___x_3906_) == 0)
{
lean_object* v_a_3907_; lean_object* v___x_3909_; uint8_t v_isShared_3910_; uint8_t v_isSharedCheck_3918_; 
v_a_3907_ = lean_ctor_get(v___x_3906_, 0);
v_isSharedCheck_3918_ = !lean_is_exclusive(v___x_3906_);
if (v_isSharedCheck_3918_ == 0)
{
v___x_3909_ = v___x_3906_;
v_isShared_3910_ = v_isSharedCheck_3918_;
goto v_resetjp_3908_;
}
else
{
lean_inc(v_a_3907_);
lean_dec(v___x_3906_);
v___x_3909_ = lean_box(0);
v_isShared_3910_ = v_isSharedCheck_3918_;
goto v_resetjp_3908_;
}
v_resetjp_3908_:
{
lean_object* v_fst_3911_; lean_object* v___x_3912_; lean_object* v___x_3913_; lean_object* v___x_3914_; lean_object* v___x_3916_; 
v_fst_3911_ = lean_ctor_get(v_a_3907_, 0);
lean_inc(v_fst_3911_);
lean_dec(v_a_3907_);
v___x_3912_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___closed__0));
v___x_3913_ = lean_unsigned_to_nat(1u);
v___x_3914_ = l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg(v___x_3912_, v___x_3913_, v_fst_3911_);
if (v_isShared_3910_ == 0)
{
lean_ctor_set(v___x_3909_, 0, v___x_3914_);
v___x_3916_ = v___x_3909_;
goto v_reusejp_3915_;
}
else
{
lean_object* v_reuseFailAlloc_3917_; 
v_reuseFailAlloc_3917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3917_, 0, v___x_3914_);
v___x_3916_ = v_reuseFailAlloc_3917_;
goto v_reusejp_3915_;
}
v_reusejp_3915_:
{
return v___x_3916_;
}
}
}
else
{
lean_object* v_a_3919_; lean_object* v___x_3921_; uint8_t v_isShared_3922_; uint8_t v_isSharedCheck_3926_; 
v_a_3919_ = lean_ctor_get(v___x_3906_, 0);
v_isSharedCheck_3926_ = !lean_is_exclusive(v___x_3906_);
if (v_isSharedCheck_3926_ == 0)
{
v___x_3921_ = v___x_3906_;
v_isShared_3922_ = v_isSharedCheck_3926_;
goto v_resetjp_3920_;
}
else
{
lean_inc(v_a_3919_);
lean_dec(v___x_3906_);
v___x_3921_ = lean_box(0);
v_isShared_3922_ = v_isSharedCheck_3926_;
goto v_resetjp_3920_;
}
v_resetjp_3920_:
{
lean_object* v___x_3924_; 
if (v_isShared_3922_ == 0)
{
v___x_3924_ = v___x_3921_;
goto v_reusejp_3923_;
}
else
{
lean_object* v_reuseFailAlloc_3925_; 
v_reuseFailAlloc_3925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3925_, 0, v_a_3919_);
v___x_3924_ = v_reuseFailAlloc_3925_;
goto v_reusejp_3923_;
}
v_reusejp_3923_:
{
return v___x_3924_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___boxed(lean_object* v_root_3927_, lean_object* v_a_3928_, lean_object* v_a_3929_, lean_object* v_a_3930_, lean_object* v_a_3931_, lean_object* v_a_3932_, lean_object* v_a_3933_){
_start:
{
lean_object* v_res_3934_; 
v_res_3934_ = l_Lean_Meta_LazyDiscrTree_getStarResult___redArg(v_root_3927_, v_a_3928_, v_a_3929_, v_a_3930_, v_a_3931_, v_a_3932_);
lean_dec(v_a_3932_);
lean_dec_ref(v_a_3931_);
lean_dec(v_a_3930_);
lean_dec_ref(v_a_3929_);
lean_dec(v_a_3928_);
lean_dec_ref(v_root_3927_);
return v_res_3934_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult(lean_object* v_00_u03b1_3935_, lean_object* v_root_3936_, lean_object* v_a_3937_, lean_object* v_a_3938_, lean_object* v_a_3939_, lean_object* v_a_3940_, lean_object* v_a_3941_){
_start:
{
lean_object* v___x_3943_; 
v___x_3943_ = l_Lean_Meta_LazyDiscrTree_getStarResult___redArg(v_root_3936_, v_a_3937_, v_a_3938_, v_a_3939_, v_a_3940_, v_a_3941_);
return v___x_3943_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult___boxed(lean_object* v_00_u03b1_3944_, lean_object* v_root_3945_, lean_object* v_a_3946_, lean_object* v_a_3947_, lean_object* v_a_3948_, lean_object* v_a_3949_, lean_object* v_a_3950_, lean_object* v_a_3951_){
_start:
{
lean_object* v_res_3952_; 
v_res_3952_ = l_Lean_Meta_LazyDiscrTree_getStarResult(v_00_u03b1_3944_, v_root_3945_, v_a_3946_, v_a_3947_, v_a_3948_, v_a_3949_, v_a_3950_);
lean_dec(v_a_3950_);
lean_dec_ref(v_a_3949_);
lean_dec(v_a_3948_);
lean_dec_ref(v_a_3947_);
lean_dec(v_a_3946_);
lean_dec_ref(v_root_3945_);
return v_res_3952_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushRootCase(lean_object* v_r_3953_, lean_object* v_k_3954_, lean_object* v_args_3955_, lean_object* v_cases_3956_){
_start:
{
lean_object* v___x_3957_; 
v___x_3957_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_r_3953_, v_k_3954_);
if (lean_obj_tag(v___x_3957_) == 0)
{
lean_dec_ref(v_args_3955_);
return v_cases_3956_;
}
else
{
lean_object* v_val_3958_; lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; 
v_val_3958_ = lean_ctor_get(v___x_3957_, 0);
lean_inc(v_val_3958_);
lean_dec_ref_known(v___x_3957_, 1);
v___x_3959_ = lean_unsigned_to_nat(1u);
v___x_3960_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3960_, 0, v_args_3955_);
lean_ctor_set(v___x_3960_, 1, v___x_3959_);
lean_ctor_set(v___x_3960_, 2, v_val_3958_);
v___x_3961_ = lean_array_push(v_cases_3956_, v___x_3960_);
return v___x_3961_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushRootCase___boxed(lean_object* v_r_3962_, lean_object* v_k_3963_, lean_object* v_args_3964_, lean_object* v_cases_3965_){
_start:
{
lean_object* v_res_3966_; 
v_res_3966_ = l_Lean_Meta_LazyDiscrTree_pushRootCase(v_r_3962_, v_k_3963_, v_args_3964_, v_cases_3965_);
lean_dec(v_k_3963_);
lean_dec_ref(v_r_3962_);
return v_res_3966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg(lean_object* v_root_3969_, lean_object* v_e_3970_, lean_object* v_a_3971_, lean_object* v_a_3972_, lean_object* v_a_3973_, lean_object* v_a_3974_, lean_object* v_a_3975_){
_start:
{
lean_object* v___x_3977_; 
v___x_3977_ = l_Lean_Meta_LazyDiscrTree_getStarResult___redArg(v_root_3969_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_, v_a_3975_);
if (lean_obj_tag(v___x_3977_) == 0)
{
lean_object* v_a_3978_; uint8_t v___x_3979_; lean_object* v___x_3980_; 
v_a_3978_ = lean_ctor_get(v___x_3977_, 0);
lean_inc(v_a_3978_);
lean_dec_ref_known(v___x_3977_, 1);
v___x_3979_ = 1;
v___x_3980_ = l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(v_e_3970_, v___x_3979_, v___x_3979_, v_a_3972_, v_a_3973_, v_a_3974_, v_a_3975_);
if (lean_obj_tag(v___x_3980_) == 0)
{
lean_object* v_a_3981_; lean_object* v_fst_3982_; 
v_a_3981_ = lean_ctor_get(v___x_3980_, 0);
lean_inc(v_a_3981_);
lean_dec_ref_known(v___x_3980_, 1);
v_fst_3982_ = lean_ctor_get(v_a_3981_, 0);
lean_inc(v_fst_3982_);
switch(lean_obj_tag(v_fst_3982_))
{
case 3:
{
lean_object* v___x_3983_; lean_object* v___x_3984_; 
lean_dec(v_a_3981_);
v___x_3983_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___closed__0));
v___x_3984_ = l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(v___x_3983_, v_a_3978_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_, v_a_3975_);
return v___x_3984_;
}
case 5:
{
lean_object* v_snd_3985_; lean_object* v___x_3986_; lean_object* v___x_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; 
v_snd_3985_ = lean_ctor_get(v_a_3981_, 1);
lean_inc(v_snd_3985_);
lean_dec(v_a_3981_);
v___x_3986_ = lean_box(4);
v___x_3987_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___x_3988_ = l_Lean_Meta_LazyDiscrTree_pushRootCase(v_root_3969_, v___x_3986_, v___x_3987_, v___x_3987_);
v___x_3989_ = l_Lean_Meta_LazyDiscrTree_pushRootCase(v_root_3969_, v_fst_3982_, v_snd_3985_, v___x_3988_);
v___x_3990_ = l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(v___x_3989_, v_a_3978_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_, v_a_3975_);
return v___x_3990_;
}
default: 
{
lean_object* v_snd_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; 
v_snd_3991_ = lean_ctor_get(v_a_3981_, 1);
lean_inc(v_snd_3991_);
lean_dec(v_a_3981_);
v___x_3992_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___closed__0));
v___x_3993_ = l_Lean_Meta_LazyDiscrTree_pushRootCase(v_root_3969_, v_fst_3982_, v_snd_3991_, v___x_3992_);
lean_dec(v_fst_3982_);
v___x_3994_ = l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(v___x_3993_, v_a_3978_, v_a_3971_, v_a_3972_, v_a_3973_, v_a_3974_, v_a_3975_);
return v___x_3994_;
}
}
}
else
{
lean_object* v_a_3995_; lean_object* v___x_3997_; uint8_t v_isShared_3998_; uint8_t v_isSharedCheck_4002_; 
lean_dec(v_a_3978_);
v_a_3995_ = lean_ctor_get(v___x_3980_, 0);
v_isSharedCheck_4002_ = !lean_is_exclusive(v___x_3980_);
if (v_isSharedCheck_4002_ == 0)
{
v___x_3997_ = v___x_3980_;
v_isShared_3998_ = v_isSharedCheck_4002_;
goto v_resetjp_3996_;
}
else
{
lean_inc(v_a_3995_);
lean_dec(v___x_3980_);
v___x_3997_ = lean_box(0);
v_isShared_3998_ = v_isSharedCheck_4002_;
goto v_resetjp_3996_;
}
v_resetjp_3996_:
{
lean_object* v___x_4000_; 
if (v_isShared_3998_ == 0)
{
v___x_4000_ = v___x_3997_;
goto v_reusejp_3999_;
}
else
{
lean_object* v_reuseFailAlloc_4001_; 
v_reuseFailAlloc_4001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4001_, 0, v_a_3995_);
v___x_4000_ = v_reuseFailAlloc_4001_;
goto v_reusejp_3999_;
}
v_reusejp_3999_:
{
return v___x_4000_;
}
}
}
}
else
{
lean_dec_ref(v_e_3970_);
return v___x_3977_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___boxed(lean_object* v_root_4003_, lean_object* v_e_4004_, lean_object* v_a_4005_, lean_object* v_a_4006_, lean_object* v_a_4007_, lean_object* v_a_4008_, lean_object* v_a_4009_, lean_object* v_a_4010_){
_start:
{
lean_object* v_res_4011_; 
v_res_4011_ = l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg(v_root_4003_, v_e_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_);
lean_dec(v_a_4009_);
lean_dec_ref(v_a_4008_);
lean_dec(v_a_4007_);
lean_dec_ref(v_a_4006_);
lean_dec(v_a_4005_);
lean_dec_ref(v_root_4003_);
return v_res_4011_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore(lean_object* v_00_u03b1_4012_, lean_object* v_root_4013_, lean_object* v_e_4014_, lean_object* v_a_4015_, lean_object* v_a_4016_, lean_object* v_a_4017_, lean_object* v_a_4018_, lean_object* v_a_4019_){
_start:
{
lean_object* v___x_4021_; 
v___x_4021_ = l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg(v_root_4013_, v_e_4014_, v_a_4015_, v_a_4016_, v_a_4017_, v_a_4018_, v_a_4019_);
return v___x_4021_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore___boxed(lean_object* v_00_u03b1_4022_, lean_object* v_root_4023_, lean_object* v_e_4024_, lean_object* v_a_4025_, lean_object* v_a_4026_, lean_object* v_a_4027_, lean_object* v_a_4028_, lean_object* v_a_4029_, lean_object* v_a_4030_){
_start:
{
lean_object* v_res_4031_; 
v_res_4031_ = l_Lean_Meta_LazyDiscrTree_getMatchCore(v_00_u03b1_4022_, v_root_4023_, v_e_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_, v_a_4029_);
lean_dec(v_a_4029_);
lean_dec_ref(v_a_4028_);
lean_dec(v_a_4027_);
lean_dec_ref(v_a_4026_);
lean_dec(v_a_4025_);
lean_dec_ref(v_root_4023_);
return v_res_4031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatch___redArg(lean_object* v_d_4032_, lean_object* v_e_4033_, lean_object* v_a_4034_, lean_object* v_a_4035_, lean_object* v_a_4036_, lean_object* v_a_4037_){
_start:
{
lean_object* v___y_4040_; lean_object* v_roots_4057_; lean_object* v___x_4058_; uint8_t v_transparency_4059_; lean_object* v___x_4060_; uint8_t v___x_4061_; uint8_t v___x_4062_; 
v_roots_4057_ = lean_ctor_get(v_d_4032_, 1);
v___x_4058_ = l_Lean_Meta_Context_config(v_a_4034_);
v_transparency_4059_ = lean_ctor_get_uint8(v___x_4058_, 9);
lean_dec_ref(v___x_4058_);
lean_inc_ref(v_roots_4057_);
v___x_4060_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_getMatchCore___boxed), 9, 3);
lean_closure_set(v___x_4060_, 0, lean_box(0));
lean_closure_set(v___x_4060_, 1, v_roots_4057_);
lean_closure_set(v___x_4060_, 2, v_e_4033_);
v___x_4061_ = 2;
v___x_4062_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_4059_, v___x_4061_);
if (v___x_4062_ == 0)
{
lean_object* v_keyedConfig_4063_; uint8_t v_trackZetaDelta_4064_; lean_object* v_zetaDeltaSet_4065_; lean_object* v_lctx_4066_; lean_object* v_localInstances_4067_; lean_object* v_defEqCtx_x3f_4068_; lean_object* v_synthPendingDepth_4069_; lean_object* v_customCanUnfoldPredicate_x3f_4070_; uint8_t v_univApprox_4071_; uint8_t v_inTypeClassResolution_4072_; uint8_t v_cacheInferType_4073_; lean_object* v___x_4074_; lean_object* v___x_4075_; lean_object* v___x_4076_; 
v_keyedConfig_4063_ = lean_ctor_get(v_a_4034_, 0);
v_trackZetaDelta_4064_ = lean_ctor_get_uint8(v_a_4034_, sizeof(void*)*7);
v_zetaDeltaSet_4065_ = lean_ctor_get(v_a_4034_, 1);
v_lctx_4066_ = lean_ctor_get(v_a_4034_, 2);
v_localInstances_4067_ = lean_ctor_get(v_a_4034_, 3);
v_defEqCtx_x3f_4068_ = lean_ctor_get(v_a_4034_, 4);
v_synthPendingDepth_4069_ = lean_ctor_get(v_a_4034_, 5);
v_customCanUnfoldPredicate_x3f_4070_ = lean_ctor_get(v_a_4034_, 6);
v_univApprox_4071_ = lean_ctor_get_uint8(v_a_4034_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_4072_ = lean_ctor_get_uint8(v_a_4034_, sizeof(void*)*7 + 2);
v_cacheInferType_4073_ = lean_ctor_get_uint8(v_a_4034_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_4063_);
v___x_4074_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_4061_, v_keyedConfig_4063_);
lean_inc(v_customCanUnfoldPredicate_x3f_4070_);
lean_inc(v_synthPendingDepth_4069_);
lean_inc(v_defEqCtx_x3f_4068_);
lean_inc_ref(v_localInstances_4067_);
lean_inc_ref(v_lctx_4066_);
lean_inc(v_zetaDeltaSet_4065_);
v___x_4075_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4075_, 0, v___x_4074_);
lean_ctor_set(v___x_4075_, 1, v_zetaDeltaSet_4065_);
lean_ctor_set(v___x_4075_, 2, v_lctx_4066_);
lean_ctor_set(v___x_4075_, 3, v_localInstances_4067_);
lean_ctor_set(v___x_4075_, 4, v_defEqCtx_x3f_4068_);
lean_ctor_set(v___x_4075_, 5, v_synthPendingDepth_4069_);
lean_ctor_set(v___x_4075_, 6, v_customCanUnfoldPredicate_x3f_4070_);
lean_ctor_set_uint8(v___x_4075_, sizeof(void*)*7, v_trackZetaDelta_4064_);
lean_ctor_set_uint8(v___x_4075_, sizeof(void*)*7 + 1, v_univApprox_4071_);
lean_ctor_set_uint8(v___x_4075_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4072_);
lean_ctor_set_uint8(v___x_4075_, sizeof(void*)*7 + 3, v_cacheInferType_4073_);
v___x_4076_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_d_4032_, v___x_4060_, v___x_4075_, v_a_4035_, v_a_4036_, v_a_4037_);
lean_dec_ref_known(v___x_4075_, 7);
v___y_4040_ = v___x_4076_;
goto v___jp_4039_;
}
else
{
lean_object* v___x_4077_; 
v___x_4077_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_d_4032_, v___x_4060_, v_a_4034_, v_a_4035_, v_a_4036_, v_a_4037_);
v___y_4040_ = v___x_4077_;
goto v___jp_4039_;
}
v___jp_4039_:
{
if (lean_obj_tag(v___y_4040_) == 0)
{
lean_object* v_a_4041_; lean_object* v___x_4043_; uint8_t v_isShared_4044_; uint8_t v_isSharedCheck_4048_; 
v_a_4041_ = lean_ctor_get(v___y_4040_, 0);
v_isSharedCheck_4048_ = !lean_is_exclusive(v___y_4040_);
if (v_isSharedCheck_4048_ == 0)
{
v___x_4043_ = v___y_4040_;
v_isShared_4044_ = v_isSharedCheck_4048_;
goto v_resetjp_4042_;
}
else
{
lean_inc(v_a_4041_);
lean_dec(v___y_4040_);
v___x_4043_ = lean_box(0);
v_isShared_4044_ = v_isSharedCheck_4048_;
goto v_resetjp_4042_;
}
v_resetjp_4042_:
{
lean_object* v___x_4046_; 
if (v_isShared_4044_ == 0)
{
v___x_4046_ = v___x_4043_;
goto v_reusejp_4045_;
}
else
{
lean_object* v_reuseFailAlloc_4047_; 
v_reuseFailAlloc_4047_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4047_, 0, v_a_4041_);
v___x_4046_ = v_reuseFailAlloc_4047_;
goto v_reusejp_4045_;
}
v_reusejp_4045_:
{
return v___x_4046_;
}
}
}
else
{
lean_object* v_a_4049_; lean_object* v___x_4051_; uint8_t v_isShared_4052_; uint8_t v_isSharedCheck_4056_; 
v_a_4049_ = lean_ctor_get(v___y_4040_, 0);
v_isSharedCheck_4056_ = !lean_is_exclusive(v___y_4040_);
if (v_isSharedCheck_4056_ == 0)
{
v___x_4051_ = v___y_4040_;
v_isShared_4052_ = v_isSharedCheck_4056_;
goto v_resetjp_4050_;
}
else
{
lean_inc(v_a_4049_);
lean_dec(v___y_4040_);
v___x_4051_ = lean_box(0);
v_isShared_4052_ = v_isSharedCheck_4056_;
goto v_resetjp_4050_;
}
v_resetjp_4050_:
{
lean_object* v___x_4054_; 
if (v_isShared_4052_ == 0)
{
v___x_4054_ = v___x_4051_;
goto v_reusejp_4053_;
}
else
{
lean_object* v_reuseFailAlloc_4055_; 
v_reuseFailAlloc_4055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4055_, 0, v_a_4049_);
v___x_4054_ = v_reuseFailAlloc_4055_;
goto v_reusejp_4053_;
}
v_reusejp_4053_:
{
return v___x_4054_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatch___redArg___boxed(lean_object* v_d_4078_, lean_object* v_e_4079_, lean_object* v_a_4080_, lean_object* v_a_4081_, lean_object* v_a_4082_, lean_object* v_a_4083_, lean_object* v_a_4084_){
_start:
{
lean_object* v_res_4085_; 
v_res_4085_ = l_Lean_Meta_LazyDiscrTree_getMatch___redArg(v_d_4078_, v_e_4079_, v_a_4080_, v_a_4081_, v_a_4082_, v_a_4083_);
lean_dec(v_a_4083_);
lean_dec_ref(v_a_4082_);
lean_dec(v_a_4081_);
lean_dec_ref(v_a_4080_);
return v_res_4085_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatch(lean_object* v_00_u03b1_4086_, lean_object* v_d_4087_, lean_object* v_e_4088_, lean_object* v_a_4089_, lean_object* v_a_4090_, lean_object* v_a_4091_, lean_object* v_a_4092_){
_start:
{
lean_object* v___x_4094_; 
v___x_4094_ = l_Lean_Meta_LazyDiscrTree_getMatch___redArg(v_d_4087_, v_e_4088_, v_a_4089_, v_a_4090_, v_a_4091_, v_a_4092_);
return v___x_4094_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatch___boxed(lean_object* v_00_u03b1_4095_, lean_object* v_d_4096_, lean_object* v_e_4097_, lean_object* v_a_4098_, lean_object* v_a_4099_, lean_object* v_a_4100_, lean_object* v_a_4101_, lean_object* v_a_4102_){
_start:
{
lean_object* v_res_4103_; 
v_res_4103_ = l_Lean_Meta_LazyDiscrTree_getMatch(v_00_u03b1_4095_, v_d_4096_, v_e_4097_, v_a_4098_, v_a_4099_, v_a_4100_, v_a_4101_);
lean_dec(v_a_4101_);
lean_dec_ref(v_a_4100_);
lean_dec(v_a_4099_);
lean_dec_ref(v_a_4098_);
return v_res_4103_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1(void){
_start:
{
lean_object* v___x_4106_; lean_object* v___x_4107_; lean_object* v___x_4108_; 
v___x_4106_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__0));
v___x_4107_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_4108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4108_, 0, v___x_4107_);
lean_ctor_set(v___x_4108_, 1, v___x_4106_);
return v___x_4108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg(){
_start:
{
lean_object* v___x_4110_; 
v___x_4110_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1);
return v___x_4110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___boxed(lean_object* v___dummy_4111_){
_start:
{
lean_object* v_res_4112_; 
v_res_4112_ = l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg();
return v_res_4112_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0(void){
_start:
{
lean_object* v___x_4113_; 
v___x_4113_ = l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg();
return v___x_4113_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default(lean_object* v_00_u03b1_4114_){
_start:
{
lean_object* v___x_4115_; 
v___x_4115_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0);
return v___x_4115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree___redArg(){
_start:
{
lean_object* v___x_4117_; 
v___x_4117_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0);
return v___x_4117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree___redArg___boxed(lean_object* v___dummy_4118_){
_start:
{
lean_object* v_res_4119_; 
v_res_4119_ = l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree___redArg();
return v_res_4119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree(lean_object* v_a_4120_){
_start:
{
lean_object* v___x_4121_; 
v___x_4121_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0);
return v___x_4121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt___redArg(lean_object* v_d_4122_, lean_object* v_k_4123_, lean_object* v_f_4124_){
_start:
{
lean_object* v_roots_4125_; lean_object* v_tries_4126_; lean_object* v___x_4127_; 
v_roots_4125_ = lean_ctor_get(v_d_4122_, 0);
v_tries_4126_ = lean_ctor_get(v_d_4122_, 1);
v___x_4127_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_roots_4125_, v_k_4123_);
if (lean_obj_tag(v___x_4127_) == 0)
{
lean_object* v___x_4129_; uint8_t v_isShared_4130_; uint8_t v_isSharedCheck_4139_; 
lean_inc_ref(v_tries_4126_);
lean_inc_ref(v_roots_4125_);
v_isSharedCheck_4139_ = !lean_is_exclusive(v_d_4122_);
if (v_isSharedCheck_4139_ == 0)
{
lean_object* v_unused_4140_; lean_object* v_unused_4141_; 
v_unused_4140_ = lean_ctor_get(v_d_4122_, 1);
lean_dec(v_unused_4140_);
v_unused_4141_ = lean_ctor_get(v_d_4122_, 0);
lean_dec(v_unused_4141_);
v___x_4129_ = v_d_4122_;
v_isShared_4130_ = v_isSharedCheck_4139_;
goto v_resetjp_4128_;
}
else
{
lean_dec(v_d_4122_);
v___x_4129_ = lean_box(0);
v_isShared_4130_ = v_isSharedCheck_4139_;
goto v_resetjp_4128_;
}
v_resetjp_4128_:
{
lean_object* v___x_4131_; lean_object* v_roots_4132_; lean_object* v___x_4133_; lean_object* v___x_4134_; lean_object* v___x_4135_; lean_object* v___x_4137_; 
v___x_4131_ = lean_array_get_size(v_tries_4126_);
v_roots_4132_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3___redArg(v_roots_4125_, v_k_4123_, v___x_4131_);
v___x_4133_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__3));
v___x_4134_ = lean_apply_1(v_f_4124_, v___x_4133_);
v___x_4135_ = lean_array_push(v_tries_4126_, v___x_4134_);
if (v_isShared_4130_ == 0)
{
lean_ctor_set(v___x_4129_, 1, v___x_4135_);
lean_ctor_set(v___x_4129_, 0, v_roots_4132_);
v___x_4137_ = v___x_4129_;
goto v_reusejp_4136_;
}
else
{
lean_object* v_reuseFailAlloc_4138_; 
v_reuseFailAlloc_4138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4138_, 0, v_roots_4132_);
lean_ctor_set(v_reuseFailAlloc_4138_, 1, v___x_4135_);
v___x_4137_ = v_reuseFailAlloc_4138_;
goto v_reusejp_4136_;
}
v_reusejp_4136_:
{
return v___x_4137_;
}
}
}
else
{
lean_object* v_val_4142_; lean_object* v___x_4143_; uint8_t v___x_4144_; 
lean_dec(v_k_4123_);
v_val_4142_ = lean_ctor_get(v___x_4127_, 0);
lean_inc(v_val_4142_);
lean_dec_ref_known(v___x_4127_, 1);
v___x_4143_ = lean_array_get_size(v_tries_4126_);
v___x_4144_ = lean_nat_dec_lt(v_val_4142_, v___x_4143_);
if (v___x_4144_ == 0)
{
lean_dec(v_val_4142_);
lean_dec_ref(v_f_4124_);
return v_d_4122_;
}
else
{
lean_object* v___x_4146_; uint8_t v_isShared_4147_; uint8_t v_isSharedCheck_4156_; 
lean_inc_ref(v_tries_4126_);
lean_inc_ref(v_roots_4125_);
v_isSharedCheck_4156_ = !lean_is_exclusive(v_d_4122_);
if (v_isSharedCheck_4156_ == 0)
{
lean_object* v_unused_4157_; lean_object* v_unused_4158_; 
v_unused_4157_ = lean_ctor_get(v_d_4122_, 1);
lean_dec(v_unused_4157_);
v_unused_4158_ = lean_ctor_get(v_d_4122_, 0);
lean_dec(v_unused_4158_);
v___x_4146_ = v_d_4122_;
v_isShared_4147_ = v_isSharedCheck_4156_;
goto v_resetjp_4145_;
}
else
{
lean_dec(v_d_4122_);
v___x_4146_ = lean_box(0);
v_isShared_4147_ = v_isSharedCheck_4156_;
goto v_resetjp_4145_;
}
v_resetjp_4145_:
{
lean_object* v_v_4148_; lean_object* v___x_4149_; lean_object* v_xs_x27_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; lean_object* v___x_4154_; 
v_v_4148_ = lean_array_fget(v_tries_4126_, v_val_4142_);
v___x_4149_ = lean_box(0);
v_xs_x27_4150_ = lean_array_fset(v_tries_4126_, v_val_4142_, v___x_4149_);
v___x_4151_ = lean_apply_1(v_f_4124_, v_v_4148_);
v___x_4152_ = lean_array_fset(v_xs_x27_4150_, v_val_4142_, v___x_4151_);
lean_dec(v_val_4142_);
if (v_isShared_4147_ == 0)
{
lean_ctor_set(v___x_4146_, 1, v___x_4152_);
v___x_4154_ = v___x_4146_;
goto v_reusejp_4153_;
}
else
{
lean_object* v_reuseFailAlloc_4155_; 
v_reuseFailAlloc_4155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4155_, 0, v_roots_4125_);
lean_ctor_set(v_reuseFailAlloc_4155_, 1, v___x_4152_);
v___x_4154_ = v_reuseFailAlloc_4155_;
goto v_reusejp_4153_;
}
v_reusejp_4153_:
{
return v___x_4154_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt(lean_object* v_00_u03b1_4159_, lean_object* v_d_4160_, lean_object* v_k_4161_, lean_object* v_f_4162_){
_start:
{
lean_object* v___x_4163_; 
v___x_4163_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt___redArg(v_d_4160_, v_k_4161_, v_f_4162_);
return v___x_4163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg___lam__0(lean_object* v_e_4164_, lean_object* v_x_4165_){
_start:
{
lean_object* v___x_4166_; 
v___x_4166_ = lean_array_push(v_x_4165_, v_e_4164_);
return v___x_4166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg(lean_object* v_d_4167_, lean_object* v_k_4168_, lean_object* v_e_4169_){
_start:
{
lean_object* v___f_4170_; lean_object* v___x_4171_; 
v___f_4170_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4170_, 0, v_e_4169_);
v___x_4171_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt___redArg(v_d_4167_, v_k_4168_, v___f_4170_);
return v___x_4171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push(lean_object* v_00_u03b1_4172_, lean_object* v_d_4173_, lean_object* v_k_4174_, lean_object* v_e_4175_){
_start:
{
lean_object* v___x_4176_; 
v___x_4176_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg(v_d_4173_, v_k_4174_, v_e_4175_);
return v___x_4176_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg(size_t v_sz_4177_, size_t v_i_4178_, lean_object* v_bs_4179_){
_start:
{
uint8_t v___x_4180_; 
v___x_4180_ = lean_usize_dec_lt(v_i_4178_, v_sz_4177_);
if (v___x_4180_ == 0)
{
return v_bs_4179_;
}
else
{
lean_object* v_v_4181_; lean_object* v___x_4182_; lean_object* v_bs_x27_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; lean_object* v___x_4186_; size_t v___x_4187_; size_t v___x_4188_; lean_object* v___x_4189_; 
v_v_4181_ = lean_array_uget(v_bs_4179_, v_i_4178_);
v___x_4182_ = lean_unsigned_to_nat(0u);
v_bs_x27_4183_ = lean_array_uset(v_bs_4179_, v_i_4178_, v___x_4182_);
v___x_4184_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__0));
v___x_4185_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_4186_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4186_, 0, v___x_4184_);
lean_ctor_set(v___x_4186_, 1, v___x_4182_);
lean_ctor_set(v___x_4186_, 2, v___x_4185_);
lean_ctor_set(v___x_4186_, 3, v_v_4181_);
v___x_4187_ = ((size_t)1ULL);
v___x_4188_ = lean_usize_add(v_i_4178_, v___x_4187_);
v___x_4189_ = lean_array_uset(v_bs_x27_4183_, v_i_4178_, v___x_4186_);
v_i_4178_ = v___x_4188_;
v_bs_4179_ = v___x_4189_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg___boxed(lean_object* v_sz_4191_, lean_object* v_i_4192_, lean_object* v_bs_4193_){
_start:
{
size_t v_sz_boxed_4194_; size_t v_i_boxed_4195_; lean_object* v_res_4196_; 
v_sz_boxed_4194_ = lean_unbox_usize(v_sz_4191_);
lean_dec(v_sz_4191_);
v_i_boxed_4195_ = lean_unbox_usize(v_i_4192_);
lean_dec(v_i_4192_);
v_res_4196_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg(v_sz_boxed_4194_, v_i_boxed_4195_, v_bs_4193_);
return v_res_4196_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__1(lean_object* v_x_4197_, lean_object* v_x_4198_){
_start:
{
if (lean_obj_tag(v_x_4198_) == 0)
{
return v_x_4197_;
}
else
{
lean_object* v_key_4199_; lean_object* v_value_4200_; lean_object* v_tail_4201_; lean_object* v___x_4202_; lean_object* v___x_4203_; lean_object* v___x_4204_; 
v_key_4199_ = lean_ctor_get(v_x_4198_, 0);
lean_inc(v_key_4199_);
v_value_4200_ = lean_ctor_get(v_x_4198_, 1);
lean_inc(v_value_4200_);
v_tail_4201_ = lean_ctor_get(v_x_4198_, 2);
lean_inc(v_tail_4201_);
lean_dec_ref_known(v_x_4198_, 3);
v___x_4202_ = lean_unsigned_to_nat(1u);
v___x_4203_ = lean_nat_add(v_value_4200_, v___x_4202_);
lean_dec(v_value_4200_);
v___x_4204_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3___redArg(v_x_4197_, v_key_4199_, v___x_4203_);
v_x_4197_ = v___x_4204_;
v_x_4198_ = v_tail_4201_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__2(lean_object* v_as_4206_, size_t v_i_4207_, size_t v_stop_4208_, lean_object* v_b_4209_){
_start:
{
uint8_t v___x_4210_; 
v___x_4210_ = lean_usize_dec_eq(v_i_4207_, v_stop_4208_);
if (v___x_4210_ == 0)
{
lean_object* v___x_4211_; lean_object* v___x_4212_; size_t v___x_4213_; size_t v___x_4214_; 
v___x_4211_ = lean_array_uget_borrowed(v_as_4206_, v_i_4207_);
lean_inc(v___x_4211_);
v___x_4212_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__1(v_b_4209_, v___x_4211_);
v___x_4213_ = ((size_t)1ULL);
v___x_4214_ = lean_usize_add(v_i_4207_, v___x_4213_);
v_i_4207_ = v___x_4214_;
v_b_4209_ = v___x_4212_;
goto _start;
}
else
{
return v_b_4209_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__2___boxed(lean_object* v_as_4216_, lean_object* v_i_4217_, lean_object* v_stop_4218_, lean_object* v_b_4219_){
_start:
{
size_t v_i_boxed_4220_; size_t v_stop_boxed_4221_; lean_object* v_res_4222_; 
v_i_boxed_4220_ = lean_unbox_usize(v_i_4217_);
lean_dec(v_i_4217_);
v_stop_boxed_4221_ = lean_unbox_usize(v_stop_4218_);
lean_dec(v_stop_4218_);
v_res_4222_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__2(v_as_4216_, v_i_boxed_4220_, v_stop_boxed_4221_, v_b_4219_);
lean_dec_ref(v_as_4216_);
return v_res_4222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(lean_object* v_d_4223_){
_start:
{
lean_object* v_roots_4224_; lean_object* v_tries_4225_; lean_object* v___x_4227_; uint8_t v_isShared_4228_; uint8_t v_isSharedCheck_4248_; 
v_roots_4224_ = lean_ctor_get(v_d_4223_, 0);
v_tries_4225_ = lean_ctor_get(v_d_4223_, 1);
v_isSharedCheck_4248_ = !lean_is_exclusive(v_d_4223_);
if (v_isSharedCheck_4248_ == 0)
{
v___x_4227_ = v_d_4223_;
v_isShared_4228_ = v_isSharedCheck_4248_;
goto v_resetjp_4226_;
}
else
{
lean_inc(v_tries_4225_);
lean_inc(v_roots_4224_);
lean_dec(v_d_4223_);
v___x_4227_ = lean_box(0);
v_isShared_4228_ = v_isSharedCheck_4248_;
goto v_resetjp_4226_;
}
v_resetjp_4226_:
{
lean_object* v___y_4230_; lean_object* v_buckets_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; uint8_t v___x_4244_; 
v_buckets_4241_ = lean_ctor_get(v_roots_4224_, 1);
v___x_4242_ = lean_unsigned_to_nat(0u);
v___x_4243_ = lean_array_get_size(v_buckets_4241_);
v___x_4244_ = lean_nat_dec_lt(v___x_4242_, v___x_4243_);
if (v___x_4244_ == 0)
{
v___y_4230_ = v_roots_4224_;
goto v___jp_4229_;
}
else
{
size_t v___x_4245_; size_t v___x_4246_; lean_object* v___x_4247_; 
lean_inc_ref(v_buckets_4241_);
v___x_4245_ = ((size_t)0ULL);
v___x_4246_ = lean_usize_of_nat(v___x_4243_);
v___x_4247_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__2(v_buckets_4241_, v___x_4245_, v___x_4246_, v_roots_4224_);
lean_dec_ref(v_buckets_4241_);
v___y_4230_ = v___x_4247_;
goto v___jp_4229_;
}
v___jp_4229_:
{
lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; size_t v_sz_4234_; size_t v___x_4235_; lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4239_; 
v___x_4231_ = lean_unsigned_to_nat(1u);
v___x_4232_ = lean_mk_empty_array_with_capacity(v___x_4231_);
lean_dec_ref(v___x_4232_);
v___x_4233_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0);
v_sz_4234_ = lean_array_size(v_tries_4225_);
v___x_4235_ = ((size_t)0ULL);
v___x_4236_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg(v_sz_4234_, v___x_4235_, v_tries_4225_);
v___x_4237_ = l_Array_append___redArg(v___x_4233_, v___x_4236_);
lean_dec_ref(v___x_4236_);
if (v_isShared_4228_ == 0)
{
lean_ctor_set(v___x_4227_, 1, v___y_4230_);
lean_ctor_set(v___x_4227_, 0, v___x_4237_);
v___x_4239_ = v___x_4227_;
goto v_reusejp_4238_;
}
else
{
lean_object* v_reuseFailAlloc_4240_; 
v_reuseFailAlloc_4240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4240_, 0, v___x_4237_);
lean_ctor_set(v_reuseFailAlloc_4240_, 1, v___y_4230_);
v___x_4239_ = v_reuseFailAlloc_4240_;
goto v_reusejp_4238_;
}
v_reusejp_4238_:
{
return v___x_4239_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy(lean_object* v_00_u03b1_4249_, lean_object* v_d_4250_){
_start:
{
lean_object* v___x_4251_; 
v___x_4251_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(v_d_4250_);
return v___x_4251_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0(lean_object* v_00_u03b1_4252_, size_t v_sz_4253_, size_t v_i_4254_, lean_object* v_bs_4255_){
_start:
{
lean_object* v___x_4256_; 
v___x_4256_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg(v_sz_4253_, v_i_4254_, v_bs_4255_);
return v___x_4256_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___boxed(lean_object* v_00_u03b1_4257_, lean_object* v_sz_4258_, lean_object* v_i_4259_, lean_object* v_bs_4260_){
_start:
{
size_t v_sz_boxed_4261_; size_t v_i_boxed_4262_; lean_object* v_res_4263_; 
v_sz_boxed_4261_ = lean_unbox_usize(v_sz_4258_);
lean_dec(v_sz_4258_);
v_i_boxed_4262_ = lean_unbox_usize(v_i_4259_);
lean_dec(v_i_4259_);
v_res_4263_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0(v_00_u03b1_4257_, v_sz_boxed_4261_, v_i_boxed_4262_, v_bs_4260_);
return v_res_4263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___lam__0(lean_object* v_y_4264_, lean_object* v_x_4265_){
_start:
{
lean_object* v___x_4266_; 
v___x_4266_ = l_Array_append___redArg(v_x_4265_, v_y_4264_);
return v___x_4266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___lam__0___boxed(lean_object* v_y_4267_, lean_object* v_x_4268_){
_start:
{
lean_object* v_res_4269_; 
v_res_4269_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___lam__0(v_y_4267_, v_x_4268_);
lean_dec_ref(v_y_4267_);
return v_res_4269_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4270_; 
v___x_4270_ = l_Array_instInhabited___redArg();
return v___x_4270_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg(lean_object* v_tries_4271_, lean_object* v_snd_4272_, lean_object* v_x_4273_, lean_object* v_x_4274_){
_start:
{
if (lean_obj_tag(v_x_4274_) == 0)
{
lean_dec_ref(v_snd_4272_);
return v_x_4273_;
}
else
{
lean_object* v_key_4275_; lean_object* v_value_4276_; lean_object* v_tail_4277_; lean_object* v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v___x_4281_; 
v_key_4275_ = lean_ctor_get(v_x_4274_, 0);
lean_inc(v_key_4275_);
v_value_4276_ = lean_ctor_get(v_x_4274_, 1);
lean_inc(v_value_4276_);
v_tail_4277_ = lean_ctor_get(v_x_4274_, 2);
lean_inc(v_tail_4277_);
lean_dec_ref_known(v_x_4274_, 3);
v___x_4278_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___closed__0, &l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___closed__0_once, _init_l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___closed__0);
v___x_4279_ = lean_array_get_borrowed(v___x_4278_, v_tries_4271_, v_value_4276_);
lean_dec(v_value_4276_);
lean_inc_ref(v_snd_4272_);
lean_inc(v___x_4279_);
v___x_4280_ = lean_apply_1(v_snd_4272_, v___x_4279_);
v___x_4281_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt___redArg(v_x_4273_, v_key_4275_, v___x_4280_);
v_x_4273_ = v___x_4281_;
v_x_4274_ = v_tail_4277_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___boxed(lean_object* v_tries_4283_, lean_object* v_snd_4284_, lean_object* v_x_4285_, lean_object* v_x_4286_){
_start:
{
lean_object* v_res_4287_; 
v_res_4287_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg(v_tries_4283_, v_snd_4284_, v_x_4285_, v_x_4286_);
lean_dec_ref(v_tries_4283_);
return v_res_4287_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg(lean_object* v_tries_4288_, lean_object* v_snd_4289_, lean_object* v_as_4290_, size_t v_i_4291_, size_t v_stop_4292_, lean_object* v_b_4293_){
_start:
{
uint8_t v___x_4294_; 
v___x_4294_ = lean_usize_dec_eq(v_i_4291_, v_stop_4292_);
if (v___x_4294_ == 0)
{
lean_object* v___x_4295_; lean_object* v___x_4296_; size_t v___x_4297_; size_t v___x_4298_; 
v___x_4295_ = lean_array_uget_borrowed(v_as_4290_, v_i_4291_);
lean_inc(v___x_4295_);
lean_inc_ref(v_snd_4289_);
v___x_4296_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg(v_tries_4288_, v_snd_4289_, v_b_4293_, v___x_4295_);
v___x_4297_ = ((size_t)1ULL);
v___x_4298_ = lean_usize_add(v_i_4291_, v___x_4297_);
v_i_4291_ = v___x_4298_;
v_b_4293_ = v___x_4296_;
goto _start;
}
else
{
lean_dec_ref(v_snd_4289_);
return v_b_4293_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg___boxed(lean_object* v_tries_4300_, lean_object* v_snd_4301_, lean_object* v_as_4302_, lean_object* v_i_4303_, lean_object* v_stop_4304_, lean_object* v_b_4305_){
_start:
{
size_t v_i_boxed_4306_; size_t v_stop_boxed_4307_; lean_object* v_res_4308_; 
v_i_boxed_4306_ = lean_unbox_usize(v_i_4303_);
lean_dec(v_i_4303_);
v_stop_boxed_4307_ = lean_unbox_usize(v_stop_4304_);
lean_dec(v_stop_4304_);
v_res_4308_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg(v_tries_4300_, v_snd_4301_, v_as_4302_, v_i_boxed_4306_, v_stop_boxed_4307_, v_b_4305_);
lean_dec_ref(v_as_4302_);
lean_dec_ref(v_tries_4300_);
return v_res_4308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg(lean_object* v_x_4311_, lean_object* v_y_4312_){
_start:
{
lean_object* v_fst_4314_; lean_object* v_buckets_4315_; lean_object* v_tries_4316_; lean_object* v_snd_4317_; lean_object* v_roots_4324_; lean_object* v_roots_4325_; lean_object* v_tries_4326_; lean_object* v_size_4327_; lean_object* v_buckets_4328_; lean_object* v_tries_4329_; lean_object* v_size_4330_; lean_object* v_buckets_4331_; uint8_t v___x_4332_; 
v_roots_4324_ = lean_ctor_get(v_y_4312_, 0);
v_roots_4325_ = lean_ctor_get(v_x_4311_, 0);
v_tries_4326_ = lean_ctor_get(v_y_4312_, 1);
v_size_4327_ = lean_ctor_get(v_roots_4324_, 0);
v_buckets_4328_ = lean_ctor_get(v_roots_4324_, 1);
v_tries_4329_ = lean_ctor_get(v_x_4311_, 1);
v_size_4330_ = lean_ctor_get(v_roots_4325_, 0);
v_buckets_4331_ = lean_ctor_get(v_roots_4325_, 1);
v___x_4332_ = lean_nat_dec_le(v_size_4327_, v_size_4330_);
if (v___x_4332_ == 0)
{
lean_object* v___f_4333_; 
lean_inc_ref(v_buckets_4331_);
lean_inc_ref(v_tries_4329_);
lean_dec_ref(v_x_4311_);
v___f_4333_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___closed__0));
v_fst_4314_ = v_y_4312_;
v_buckets_4315_ = v_buckets_4331_;
v_tries_4316_ = v_tries_4329_;
v_snd_4317_ = v___f_4333_;
goto v___jp_4313_;
}
else
{
lean_object* v___f_4334_; 
lean_inc_ref(v_buckets_4328_);
lean_inc_ref(v_tries_4326_);
lean_dec_ref(v_y_4312_);
v___f_4334_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___closed__1));
v_fst_4314_ = v_x_4311_;
v_buckets_4315_ = v_buckets_4328_;
v_tries_4316_ = v_tries_4326_;
v_snd_4317_ = v___f_4334_;
goto v___jp_4313_;
}
v___jp_4313_:
{
lean_object* v___x_4318_; lean_object* v___x_4319_; uint8_t v___x_4320_; 
v___x_4318_ = lean_unsigned_to_nat(0u);
v___x_4319_ = lean_array_get_size(v_buckets_4315_);
v___x_4320_ = lean_nat_dec_lt(v___x_4318_, v___x_4319_);
if (v___x_4320_ == 0)
{
lean_dec_ref(v_tries_4316_);
lean_dec_ref(v_buckets_4315_);
return v_fst_4314_;
}
else
{
size_t v___x_4321_; size_t v___x_4322_; lean_object* v___x_4323_; 
v___x_4321_ = ((size_t)0ULL);
v___x_4322_ = lean_usize_of_nat(v___x_4319_);
lean_inc_ref(v_snd_4317_);
v___x_4323_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg(v_tries_4316_, v_snd_4317_, v_buckets_4315_, v___x_4321_, v___x_4322_, v_fst_4314_);
lean_dec_ref(v_buckets_4315_);
lean_dec_ref(v_tries_4316_);
return v___x_4323_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append(lean_object* v_00_u03b1_4335_, lean_object* v_x_4336_, lean_object* v_y_4337_){
_start:
{
lean_object* v___x_4338_; 
v___x_4338_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg(v_x_4336_, v_y_4337_);
return v___x_4338_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0(lean_object* v_00_u03b1_4339_, lean_object* v_tries_4340_, lean_object* v_snd_4341_, lean_object* v_x_4342_, lean_object* v_x_4343_){
_start:
{
lean_object* v___x_4344_; 
v___x_4344_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg(v_tries_4340_, v_snd_4341_, v_x_4342_, v_x_4343_);
return v___x_4344_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___boxed(lean_object* v_00_u03b1_4345_, lean_object* v_tries_4346_, lean_object* v_snd_4347_, lean_object* v_x_4348_, lean_object* v_x_4349_){
_start:
{
lean_object* v_res_4350_; 
v_res_4350_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0(v_00_u03b1_4345_, v_tries_4346_, v_snd_4347_, v_x_4348_, v_x_4349_);
lean_dec_ref(v_tries_4346_);
return v_res_4350_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1(lean_object* v_00_u03b1_4351_, lean_object* v_tries_4352_, lean_object* v_snd_4353_, lean_object* v_as_4354_, size_t v_i_4355_, size_t v_stop_4356_, lean_object* v_b_4357_){
_start:
{
lean_object* v___x_4358_; 
v___x_4358_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg(v_tries_4352_, v_snd_4353_, v_as_4354_, v_i_4355_, v_stop_4356_, v_b_4357_);
return v___x_4358_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___boxed(lean_object* v_00_u03b1_4359_, lean_object* v_tries_4360_, lean_object* v_snd_4361_, lean_object* v_as_4362_, lean_object* v_i_4363_, lean_object* v_stop_4364_, lean_object* v_b_4365_){
_start:
{
size_t v_i_boxed_4366_; size_t v_stop_boxed_4367_; lean_object* v_res_4368_; 
v_i_boxed_4366_ = lean_unbox_usize(v_i_4363_);
lean_dec(v_i_4363_);
v_stop_boxed_4367_ = lean_unbox_usize(v_stop_4364_);
lean_dec(v_stop_4364_);
v_res_4368_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1(v_00_u03b1_4359_, v_tries_4360_, v_snd_4361_, v_as_4362_, v_i_boxed_4366_, v_stop_boxed_4367_, v_b_4365_);
lean_dec_ref(v_as_4362_);
lean_dec_ref(v_tries_4360_);
return v_res_4368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg(){
_start:
{
lean_object* v___x_4371_; 
v___x_4371_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg___closed__0));
return v___x_4371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg___boxed(lean_object* v___dummy_4372_){
_start:
{
lean_object* v_res_4373_; 
v_res_4373_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg();
return v_res_4373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend(lean_object* v_00_u03b1_4374_){
_start:
{
lean_object* v___x_4375_; 
v___x_4375_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg___closed__0));
return v___x_4375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(lean_object* v_expr_4376_, lean_object* v_value_4377_, lean_object* v_a_4378_, lean_object* v_a_4379_, lean_object* v_a_4380_, lean_object* v_a_4381_){
_start:
{
lean_object* v_lctx_4383_; lean_object* v_localInstances_4384_; lean_object* v___x_4385_; lean_object* v___x_4386_; 
v_lctx_4383_ = lean_ctor_get(v_a_4378_, 2);
v_localInstances_4384_ = lean_ctor_get(v_a_4378_, 3);
lean_inc_ref(v_localInstances_4384_);
lean_inc_ref(v_lctx_4383_);
v___x_4385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4385_, 0, v_lctx_4383_);
lean_ctor_set(v___x_4385_, 1, v_localInstances_4384_);
v___x_4386_ = l_Lean_Meta_LazyDiscrTree_rootKey(v_expr_4376_, v_a_4378_, v_a_4379_, v_a_4380_, v_a_4381_);
if (lean_obj_tag(v___x_4386_) == 0)
{
lean_object* v_a_4387_; lean_object* v___x_4389_; uint8_t v_isShared_4390_; uint8_t v_isSharedCheck_4405_; 
v_a_4387_ = lean_ctor_get(v___x_4386_, 0);
v_isSharedCheck_4405_ = !lean_is_exclusive(v___x_4386_);
if (v_isSharedCheck_4405_ == 0)
{
v___x_4389_ = v___x_4386_;
v_isShared_4390_ = v_isSharedCheck_4405_;
goto v_resetjp_4388_;
}
else
{
lean_inc(v_a_4387_);
lean_dec(v___x_4386_);
v___x_4389_ = lean_box(0);
v_isShared_4390_ = v_isSharedCheck_4405_;
goto v_resetjp_4388_;
}
v_resetjp_4388_:
{
lean_object* v_fst_4391_; lean_object* v_snd_4392_; lean_object* v___x_4394_; uint8_t v_isShared_4395_; uint8_t v_isSharedCheck_4404_; 
v_fst_4391_ = lean_ctor_get(v_a_4387_, 0);
v_snd_4392_ = lean_ctor_get(v_a_4387_, 1);
v_isSharedCheck_4404_ = !lean_is_exclusive(v_a_4387_);
if (v_isSharedCheck_4404_ == 0)
{
v___x_4394_ = v_a_4387_;
v_isShared_4395_ = v_isSharedCheck_4404_;
goto v_resetjp_4393_;
}
else
{
lean_inc(v_snd_4392_);
lean_inc(v_fst_4391_);
lean_dec(v_a_4387_);
v___x_4394_ = lean_box(0);
v_isShared_4395_ = v_isSharedCheck_4404_;
goto v_resetjp_4393_;
}
v_resetjp_4393_:
{
lean_object* v___x_4397_; 
if (v_isShared_4395_ == 0)
{
lean_ctor_set(v___x_4394_, 1, v_value_4377_);
lean_ctor_set(v___x_4394_, 0, v___x_4385_);
v___x_4397_ = v___x_4394_;
goto v_reusejp_4396_;
}
else
{
lean_object* v_reuseFailAlloc_4403_; 
v_reuseFailAlloc_4403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4403_, 0, v___x_4385_);
lean_ctor_set(v_reuseFailAlloc_4403_, 1, v_value_4377_);
v___x_4397_ = v_reuseFailAlloc_4403_;
goto v_reusejp_4396_;
}
v_reusejp_4396_:
{
lean_object* v___x_4398_; lean_object* v___x_4399_; lean_object* v___x_4401_; 
v___x_4398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4398_, 0, v_snd_4392_);
lean_ctor_set(v___x_4398_, 1, v___x_4397_);
v___x_4399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4399_, 0, v_fst_4391_);
lean_ctor_set(v___x_4399_, 1, v___x_4398_);
if (v_isShared_4390_ == 0)
{
lean_ctor_set(v___x_4389_, 0, v___x_4399_);
v___x_4401_ = v___x_4389_;
goto v_reusejp_4400_;
}
else
{
lean_object* v_reuseFailAlloc_4402_; 
v_reuseFailAlloc_4402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4402_, 0, v___x_4399_);
v___x_4401_ = v_reuseFailAlloc_4402_;
goto v_reusejp_4400_;
}
v_reusejp_4400_:
{
return v___x_4401_;
}
}
}
}
}
else
{
lean_object* v_a_4406_; lean_object* v___x_4408_; uint8_t v_isShared_4409_; uint8_t v_isSharedCheck_4413_; 
lean_dec_ref_known(v___x_4385_, 2);
lean_dec(v_value_4377_);
v_a_4406_ = lean_ctor_get(v___x_4386_, 0);
v_isSharedCheck_4413_ = !lean_is_exclusive(v___x_4386_);
if (v_isSharedCheck_4413_ == 0)
{
v___x_4408_ = v___x_4386_;
v_isShared_4409_ = v_isSharedCheck_4413_;
goto v_resetjp_4407_;
}
else
{
lean_inc(v_a_4406_);
lean_dec(v___x_4386_);
v___x_4408_ = lean_box(0);
v_isShared_4409_ = v_isSharedCheck_4413_;
goto v_resetjp_4407_;
}
v_resetjp_4407_:
{
lean_object* v___x_4411_; 
if (v_isShared_4409_ == 0)
{
v___x_4411_ = v___x_4408_;
goto v_reusejp_4410_;
}
else
{
lean_object* v_reuseFailAlloc_4412_; 
v_reuseFailAlloc_4412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4412_, 0, v_a_4406_);
v___x_4411_ = v_reuseFailAlloc_4412_;
goto v_reusejp_4410_;
}
v_reusejp_4410_:
{
return v___x_4411_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg___boxed(lean_object* v_expr_4414_, lean_object* v_value_4415_, lean_object* v_a_4416_, lean_object* v_a_4417_, lean_object* v_a_4418_, lean_object* v_a_4419_, lean_object* v_a_4420_){
_start:
{
lean_object* v_res_4421_; 
v_res_4421_ = l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(v_expr_4414_, v_value_4415_, v_a_4416_, v_a_4417_, v_a_4418_, v_a_4419_);
lean_dec(v_a_4419_);
lean_dec_ref(v_a_4418_);
lean_dec(v_a_4417_);
lean_dec_ref(v_a_4416_);
return v_res_4421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr(lean_object* v_00_u03b1_4422_, lean_object* v_expr_4423_, lean_object* v_value_4424_, lean_object* v_a_4425_, lean_object* v_a_4426_, lean_object* v_a_4427_, lean_object* v_a_4428_){
_start:
{
lean_object* v___x_4430_; 
v___x_4430_ = l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(v_expr_4423_, v_value_4424_, v_a_4425_, v_a_4426_, v_a_4427_, v_a_4428_);
return v___x_4430_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___boxed(lean_object* v_00_u03b1_4431_, lean_object* v_expr_4432_, lean_object* v_value_4433_, lean_object* v_a_4434_, lean_object* v_a_4435_, lean_object* v_a_4436_, lean_object* v_a_4437_, lean_object* v_a_4438_){
_start:
{
lean_object* v_res_4439_; 
v_res_4439_ = l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr(v_00_u03b1_4431_, v_expr_4432_, v_value_4433_, v_a_4434_, v_a_4435_, v_a_4436_, v_a_4437_);
lean_dec(v_a_4437_);
lean_dec_ref(v_a_4436_);
lean_dec(v_a_4435_);
lean_dec_ref(v_a_4434_);
return v_res_4439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg(lean_object* v_e_4440_, lean_object* v_idx_4441_, lean_object* v_value_4442_, lean_object* v_a_4443_, lean_object* v_a_4444_, lean_object* v_a_4445_, lean_object* v_a_4446_){
_start:
{
lean_object* v_entry_4448_; lean_object* v___x_4450_; uint8_t v_isShared_4451_; uint8_t v_isSharedCheck_4494_; 
v_entry_4448_ = lean_ctor_get(v_e_4440_, 1);
v_isSharedCheck_4494_ = !lean_is_exclusive(v_e_4440_);
if (v_isSharedCheck_4494_ == 0)
{
lean_object* v_unused_4495_; 
v_unused_4495_ = lean_ctor_get(v_e_4440_, 0);
lean_dec(v_unused_4495_);
v___x_4450_ = v_e_4440_;
v_isShared_4451_ = v_isSharedCheck_4494_;
goto v_resetjp_4449_;
}
else
{
lean_inc(v_entry_4448_);
lean_dec(v_e_4440_);
v___x_4450_ = lean_box(0);
v_isShared_4451_ = v_isSharedCheck_4494_;
goto v_resetjp_4449_;
}
v_resetjp_4449_:
{
lean_object* v_snd_4452_; lean_object* v_fst_4453_; lean_object* v_fst_4454_; lean_object* v___x_4456_; uint8_t v_isShared_4457_; uint8_t v_isSharedCheck_4492_; 
v_snd_4452_ = lean_ctor_get(v_entry_4448_, 1);
lean_inc(v_snd_4452_);
v_fst_4453_ = lean_ctor_get(v_entry_4448_, 0);
lean_inc(v_fst_4453_);
lean_dec_ref(v_entry_4448_);
v_fst_4454_ = lean_ctor_get(v_snd_4452_, 0);
v_isSharedCheck_4492_ = !lean_is_exclusive(v_snd_4452_);
if (v_isSharedCheck_4492_ == 0)
{
lean_object* v_unused_4493_; 
v_unused_4493_ = lean_ctor_get(v_snd_4452_, 1);
lean_dec(v_unused_4493_);
v___x_4456_ = v_snd_4452_;
v_isShared_4457_ = v_isSharedCheck_4492_;
goto v_resetjp_4455_;
}
else
{
lean_inc(v_fst_4454_);
lean_dec(v_snd_4452_);
v___x_4456_ = lean_box(0);
v_isShared_4457_ = v_isSharedCheck_4492_;
goto v_resetjp_4455_;
}
v_resetjp_4455_:
{
lean_object* v___x_4458_; lean_object* v___x_4459_; lean_object* v___x_4460_; 
v___x_4458_ = l_Lean_instInhabitedExpr;
v___x_4459_ = lean_array_get(v___x_4458_, v_fst_4453_, v_idx_4441_);
lean_dec(v_fst_4453_);
v___x_4460_ = l_Lean_Meta_LazyDiscrTree_rootKey(v___x_4459_, v_a_4443_, v_a_4444_, v_a_4445_, v_a_4446_);
if (lean_obj_tag(v___x_4460_) == 0)
{
lean_object* v_a_4461_; lean_object* v___x_4463_; uint8_t v_isShared_4464_; uint8_t v_isSharedCheck_4483_; 
v_a_4461_ = lean_ctor_get(v___x_4460_, 0);
v_isSharedCheck_4483_ = !lean_is_exclusive(v___x_4460_);
if (v_isSharedCheck_4483_ == 0)
{
v___x_4463_ = v___x_4460_;
v_isShared_4464_ = v_isSharedCheck_4483_;
goto v_resetjp_4462_;
}
else
{
lean_inc(v_a_4461_);
lean_dec(v___x_4460_);
v___x_4463_ = lean_box(0);
v_isShared_4464_ = v_isSharedCheck_4483_;
goto v_resetjp_4462_;
}
v_resetjp_4462_:
{
lean_object* v_fst_4465_; lean_object* v_snd_4466_; lean_object* v___x_4468_; uint8_t v_isShared_4469_; uint8_t v_isSharedCheck_4482_; 
v_fst_4465_ = lean_ctor_get(v_a_4461_, 0);
v_snd_4466_ = lean_ctor_get(v_a_4461_, 1);
v_isSharedCheck_4482_ = !lean_is_exclusive(v_a_4461_);
if (v_isSharedCheck_4482_ == 0)
{
v___x_4468_ = v_a_4461_;
v_isShared_4469_ = v_isSharedCheck_4482_;
goto v_resetjp_4467_;
}
else
{
lean_inc(v_snd_4466_);
lean_inc(v_fst_4465_);
lean_dec(v_a_4461_);
v___x_4468_ = lean_box(0);
v_isShared_4469_ = v_isSharedCheck_4482_;
goto v_resetjp_4467_;
}
v_resetjp_4467_:
{
lean_object* v___x_4471_; 
if (v_isShared_4469_ == 0)
{
lean_ctor_set(v___x_4468_, 1, v_value_4442_);
lean_ctor_set(v___x_4468_, 0, v_fst_4454_);
v___x_4471_ = v___x_4468_;
goto v_reusejp_4470_;
}
else
{
lean_object* v_reuseFailAlloc_4481_; 
v_reuseFailAlloc_4481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4481_, 0, v_fst_4454_);
lean_ctor_set(v_reuseFailAlloc_4481_, 1, v_value_4442_);
v___x_4471_ = v_reuseFailAlloc_4481_;
goto v_reusejp_4470_;
}
v_reusejp_4470_:
{
lean_object* v___x_4473_; 
if (v_isShared_4457_ == 0)
{
lean_ctor_set(v___x_4456_, 1, v___x_4471_);
lean_ctor_set(v___x_4456_, 0, v_snd_4466_);
v___x_4473_ = v___x_4456_;
goto v_reusejp_4472_;
}
else
{
lean_object* v_reuseFailAlloc_4480_; 
v_reuseFailAlloc_4480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4480_, 0, v_snd_4466_);
lean_ctor_set(v_reuseFailAlloc_4480_, 1, v___x_4471_);
v___x_4473_ = v_reuseFailAlloc_4480_;
goto v_reusejp_4472_;
}
v_reusejp_4472_:
{
lean_object* v___x_4475_; 
if (v_isShared_4451_ == 0)
{
lean_ctor_set(v___x_4450_, 1, v___x_4473_);
lean_ctor_set(v___x_4450_, 0, v_fst_4465_);
v___x_4475_ = v___x_4450_;
goto v_reusejp_4474_;
}
else
{
lean_object* v_reuseFailAlloc_4479_; 
v_reuseFailAlloc_4479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4479_, 0, v_fst_4465_);
lean_ctor_set(v_reuseFailAlloc_4479_, 1, v___x_4473_);
v___x_4475_ = v_reuseFailAlloc_4479_;
goto v_reusejp_4474_;
}
v_reusejp_4474_:
{
lean_object* v___x_4477_; 
if (v_isShared_4464_ == 0)
{
lean_ctor_set(v___x_4463_, 0, v___x_4475_);
v___x_4477_ = v___x_4463_;
goto v_reusejp_4476_;
}
else
{
lean_object* v_reuseFailAlloc_4478_; 
v_reuseFailAlloc_4478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4478_, 0, v___x_4475_);
v___x_4477_ = v_reuseFailAlloc_4478_;
goto v_reusejp_4476_;
}
v_reusejp_4476_:
{
return v___x_4477_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4484_; lean_object* v___x_4486_; uint8_t v_isShared_4487_; uint8_t v_isSharedCheck_4491_; 
lean_del_object(v___x_4456_);
lean_dec(v_fst_4454_);
lean_del_object(v___x_4450_);
lean_dec(v_value_4442_);
v_a_4484_ = lean_ctor_get(v___x_4460_, 0);
v_isSharedCheck_4491_ = !lean_is_exclusive(v___x_4460_);
if (v_isSharedCheck_4491_ == 0)
{
v___x_4486_ = v___x_4460_;
v_isShared_4487_ = v_isSharedCheck_4491_;
goto v_resetjp_4485_;
}
else
{
lean_inc(v_a_4484_);
lean_dec(v___x_4460_);
v___x_4486_ = lean_box(0);
v_isShared_4487_ = v_isSharedCheck_4491_;
goto v_resetjp_4485_;
}
v_resetjp_4485_:
{
lean_object* v___x_4489_; 
if (v_isShared_4487_ == 0)
{
v___x_4489_ = v___x_4486_;
goto v_reusejp_4488_;
}
else
{
lean_object* v_reuseFailAlloc_4490_; 
v_reuseFailAlloc_4490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4490_, 0, v_a_4484_);
v___x_4489_ = v_reuseFailAlloc_4490_;
goto v_reusejp_4488_;
}
v_reusejp_4488_:
{
return v___x_4489_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg___boxed(lean_object* v_e_4496_, lean_object* v_idx_4497_, lean_object* v_value_4498_, lean_object* v_a_4499_, lean_object* v_a_4500_, lean_object* v_a_4501_, lean_object* v_a_4502_, lean_object* v_a_4503_){
_start:
{
lean_object* v_res_4504_; 
v_res_4504_ = l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg(v_e_4496_, v_idx_4497_, v_value_4498_, v_a_4499_, v_a_4500_, v_a_4501_, v_a_4502_);
lean_dec(v_a_4502_);
lean_dec_ref(v_a_4501_);
lean_dec(v_a_4500_);
lean_dec_ref(v_a_4499_);
lean_dec(v_idx_4497_);
return v_res_4504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry(lean_object* v_00_u03b1_4505_, lean_object* v_e_4506_, lean_object* v_idx_4507_, lean_object* v_value_4508_, lean_object* v_a_4509_, lean_object* v_a_4510_, lean_object* v_a_4511_, lean_object* v_a_4512_){
_start:
{
lean_object* v___x_4514_; 
v___x_4514_ = l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg(v_e_4506_, v_idx_4507_, v_value_4508_, v_a_4509_, v_a_4510_, v_a_4511_, v_a_4512_);
return v___x_4514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___boxed(lean_object* v_00_u03b1_4515_, lean_object* v_e_4516_, lean_object* v_idx_4517_, lean_object* v_value_4518_, lean_object* v_a_4519_, lean_object* v_a_4520_, lean_object* v_a_4521_, lean_object* v_a_4522_, lean_object* v_a_4523_){
_start:
{
lean_object* v_res_4524_; 
v_res_4524_ = l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry(v_00_u03b1_4515_, v_e_4516_, v_idx_4517_, v_value_4518_, v_a_4519_, v_a_4520_, v_a_4521_, v_a_4522_);
lean_dec(v_a_4522_);
lean_dec_ref(v_a_4521_);
lean_dec(v_a_4520_);
lean_dec_ref(v_a_4519_);
lean_dec(v_idx_4517_);
return v_res_4524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_ImportData_new(){
_start:
{
lean_object* v___x_4528_; lean_object* v___x_4529_; 
v___x_4528_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_ImportData_new___closed__0));
v___x_4529_ = lean_st_mk_ref(v___x_4528_);
return v___x_4529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_ImportData_new___boxed(lean_object* v_a_4530_){
_start:
{
lean_object* v_res_4531_; 
v_res_4531_ = l_Lean_Meta_LazyDiscrTree_ImportData_new();
return v_res_4531_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_4532_; 
v___x_4532_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_4532_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_4533_; lean_object* v___x_4534_; 
v___x_4533_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0);
v___x_4534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4534_, 0, v___x_4533_);
return v___x_4534_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg(){
_start:
{
lean_object* v___x_4536_; 
v___x_4536_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__1);
return v___x_4536_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___boxed(lean_object* v___dummy_4537_){
_start:
{
lean_object* v_res_4538_; 
v_res_4538_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg();
return v_res_4538_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0(void){
_start:
{
lean_object* v___x_4539_; 
v___x_4539_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg();
return v___x_4539_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1(lean_object* v_00_u03b2_4540_){
_start:
{
lean_object* v___x_4541_; 
v___x_4541_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0);
return v___x_4541_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4542_; lean_object* v___x_4543_; 
v___x_4542_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0);
v___x_4543_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4543_, 0, v___x_4542_);
return v___x_4543_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg(){
_start:
{
lean_object* v___x_4545_; 
v___x_4545_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___closed__0);
return v___x_4545_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___boxed(lean_object* v___dummy_4546_){
_start:
{
lean_object* v_res_4547_; 
v_res_4547_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg();
return v_res_4547_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0(void){
_start:
{
lean_object* v___x_4548_; lean_object* v___x_4549_; 
v___x_4548_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0);
v___x_4549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4549_, 0, v___x_4548_);
return v___x_4549_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__1(void){
_start:
{
lean_object* v___x_4550_; lean_object* v___x_4551_; 
v___x_4550_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0);
v___x_4551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4551_, 0, v___x_4550_);
lean_ctor_set(v___x_4551_, 1, v___x_4550_);
return v___x_4551_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2(void){
_start:
{
lean_object* v___x_4552_; 
v___x_4552_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg();
return v___x_4552_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__3(void){
_start:
{
lean_object* v___x_4553_; lean_object* v___x_4554_; 
v___x_4553_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0);
v___x_4554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4554_, 0, v___x_4553_);
lean_ctor_set(v___x_4554_, 1, v___x_4553_);
return v___x_4554_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__4(void){
_start:
{
lean_object* v___x_4555_; lean_object* v___x_4556_; lean_object* v___x_4557_; 
v___x_4555_ = lean_unsigned_to_nat(0u);
v___x_4556_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0);
v___x_4557_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4557_, 0, v___x_4556_);
lean_ctor_set(v___x_4557_, 1, v___x_4556_);
lean_ctor_set(v___x_4557_, 2, v___x_4555_);
return v___x_4557_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__5(void){
_start:
{
lean_object* v___x_4558_; lean_object* v___x_4559_; 
v___x_4558_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0);
v___x_4559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4559_, 0, v___x_4558_);
lean_ctor_set(v___x_4559_, 1, v___x_4558_);
return v___x_4559_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__6(void){
_start:
{
lean_object* v___x_4560_; lean_object* v___x_4561_; lean_object* v___x_4562_; lean_object* v___x_4563_; lean_object* v___x_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; 
v___x_4560_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0);
v___x_4561_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__5, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__5_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__5);
v___x_4562_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__4, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__4_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__4);
v___x_4563_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__3, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__3);
v___x_4564_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0);
v___x_4565_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2);
v___x_4566_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_4566_, 0, v___x_4565_);
lean_ctor_set(v___x_4566_, 1, v___x_4564_);
lean_ctor_set(v___x_4566_, 2, v___x_4563_);
lean_ctor_set(v___x_4566_, 3, v___x_4564_);
lean_ctor_set(v___x_4566_, 4, v___x_4564_);
lean_ctor_set(v___x_4566_, 5, v___x_4564_);
lean_ctor_set(v___x_4566_, 6, v___x_4562_);
lean_ctor_set(v___x_4566_, 7, v___x_4561_);
lean_ctor_set(v___x_4566_, 8, v___x_4560_);
return v___x_4566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Cache_empty(lean_object* v_ngen_4567_){
_start:
{
lean_object* v___x_4568_; lean_object* v___x_4569_; lean_object* v___x_4570_; 
v___x_4568_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__1, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__1);
v___x_4569_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__6, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__6_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__6);
v___x_4570_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4570_, 0, v_ngen_4567_);
lean_ctor_set(v___x_4570_, 1, v___x_4568_);
lean_ctor_set(v___x_4570_, 2, v___x_4569_);
return v___x_4570_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0(lean_object* v_00_u03b2_4571_){
_start:
{
lean_object* v___x_4572_; 
v___x_4572_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2);
return v___x_4572_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0___redArg(){
_start:
{
lean_object* v___x_4574_; 
v___x_4574_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2);
return v___x_4574_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0___redArg___boxed(lean_object* v___dummy_4575_){
_start:
{
lean_object* v_res_4576_; 
v_res_4576_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0___redArg();
return v_res_4576_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0(lean_object* v_00_u03b2_4577_){
_start:
{
lean_object* v___x_4578_; 
v___x_4578_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2);
return v___x_4578_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_isAccessiblePrivateName(lean_object* v_env_4579_, lean_object* v_declName_4580_){
_start:
{
uint8_t v___x_4581_; 
v___x_4581_ = l_Lean_isPrivateName(v_declName_4580_);
if (v___x_4581_ == 0)
{
return v___x_4581_;
}
else
{
lean_object* v___x_4582_; 
v___x_4582_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_4579_, v_declName_4580_);
if (lean_obj_tag(v___x_4582_) == 0)
{
return v___x_4581_;
}
else
{
lean_object* v_val_4583_; lean_object* v___x_4584_; uint8_t v_isModule_4585_; lean_object* v_modules_4586_; uint8_t v___x_4587_; 
v_val_4583_ = lean_ctor_get(v___x_4582_, 0);
lean_inc(v_val_4583_);
lean_dec_ref_known(v___x_4582_, 1);
v___x_4584_ = l_Lean_Environment_header(v_env_4579_);
v_isModule_4585_ = lean_ctor_get_uint8(v___x_4584_, sizeof(void*)*8 + 4);
v_modules_4586_ = lean_ctor_get(v___x_4584_, 3);
lean_inc_ref(v_modules_4586_);
lean_dec_ref(v___x_4584_);
v___x_4587_ = 0;
if (v_isModule_4585_ == 0)
{
lean_dec_ref(v_modules_4586_);
lean_dec(v_val_4583_);
return v___x_4587_;
}
else
{
lean_object* v___x_4588_; uint8_t v___x_4589_; 
v___x_4588_ = lean_array_get_size(v_modules_4586_);
v___x_4589_ = lean_nat_dec_lt(v_val_4583_, v___x_4588_);
if (v___x_4589_ == 0)
{
lean_dec_ref(v_modules_4586_);
lean_dec(v_val_4583_);
return v___x_4587_;
}
else
{
lean_object* v___x_4590_; lean_object* v_toImport_4591_; uint8_t v_importAll_4592_; 
v___x_4590_ = lean_array_fget(v_modules_4586_, v_val_4583_);
lean_dec(v_val_4583_);
lean_dec_ref(v_modules_4586_);
v_toImport_4591_ = lean_ctor_get(v___x_4590_, 0);
lean_inc_ref(v_toImport_4591_);
lean_dec(v___x_4590_);
v_importAll_4592_ = lean_ctor_get_uint8(v_toImport_4591_, sizeof(void*)*1);
lean_dec_ref(v_toImport_4591_);
return v_importAll_4592_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_isAccessiblePrivateName___boxed(lean_object* v_env_4593_, lean_object* v_declName_4594_){
_start:
{
uint8_t v_res_4595_; lean_object* v_r_4596_; 
v_res_4595_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_isAccessiblePrivateName(v_env_4593_, v_declName_4594_);
lean_dec(v_declName_4594_);
lean_dec_ref(v_env_4593_);
v_r_4596_ = lean_box(v_res_4595_);
return v_r_4596_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_LazyDiscrTree_blacklistInsertion(lean_object* v_env_4602_, lean_object* v_declName_4603_){
_start:
{
uint8_t v___x_4604_; 
lean_inc(v_declName_4603_);
v___x_4604_ = l_Lean_Meta_allowCompletion(v_env_4602_, v_declName_4603_);
if (v___x_4604_ == 0)
{
uint8_t v___x_4605_; 
lean_dec(v_declName_4603_);
v___x_4605_ = 1;
return v___x_4605_;
}
else
{
lean_object* v___x_4606_; uint8_t v___x_4607_; 
v___x_4606_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__1));
v___x_4607_ = lean_name_eq(v_declName_4603_, v___x_4606_);
if (v___x_4607_ == 0)
{
uint8_t v___x_4616_; 
lean_inc(v_declName_4603_);
v___x_4616_ = l_Lean_Name_isInternalDetail(v_declName_4603_);
if (v___x_4616_ == 0)
{
goto v___jp_4612_;
}
else
{
uint8_t v___x_4617_; 
v___x_4617_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_isAccessiblePrivateName(v_env_4602_, v_declName_4603_);
if (v___x_4617_ == 0)
{
lean_dec(v_declName_4603_);
return v___x_4616_;
}
else
{
goto v___jp_4612_;
}
}
}
else
{
lean_dec(v_declName_4603_);
return v___x_4607_;
}
v___jp_4608_:
{
if (lean_obj_tag(v_declName_4603_) == 1)
{
lean_object* v_str_4609_; lean_object* v___x_4610_; uint8_t v___x_4611_; 
v_str_4609_ = lean_ctor_get(v_declName_4603_, 1);
lean_inc_ref(v_str_4609_);
lean_dec_ref_known(v_declName_4603_, 2);
v___x_4610_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__2));
v___x_4611_ = lean_string_dec_eq(v_str_4609_, v___x_4610_);
lean_dec_ref(v_str_4609_);
return v___x_4611_;
}
else
{
lean_dec(v_declName_4603_);
return v___x_4607_;
}
}
v___jp_4612_:
{
if (lean_obj_tag(v_declName_4603_) == 1)
{
lean_object* v_str_4613_; lean_object* v___x_4614_; uint8_t v___x_4615_; 
v_str_4613_ = lean_ctor_get(v_declName_4603_, 1);
v___x_4614_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__3));
v___x_4615_ = lean_string_dec_eq(v_str_4613_, v___x_4614_);
if (v___x_4615_ == 0)
{
goto v___jp_4608_;
}
else
{
lean_dec_ref_known(v_declName_4603_, 2);
return v___x_4615_;
}
}
else
{
goto v___jp_4608_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_blacklistInsertion___boxed(lean_object* v_env_4618_, lean_object* v_declName_4619_){
_start:
{
uint8_t v_res_4620_; lean_object* v_r_4621_; 
v_res_4620_ = l_Lean_Meta_LazyDiscrTree_blacklistInsertion(v_env_4618_, v_declName_4619_);
lean_dec_ref(v_env_4618_);
v_r_4621_ = lean_box(v_res_4620_);
return v_r_4621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__0(lean_object* v_opts_4622_, lean_object* v_opt_4623_){
_start:
{
lean_object* v_name_4624_; lean_object* v_defValue_4625_; lean_object* v_map_4626_; lean_object* v___x_4627_; 
v_name_4624_ = lean_ctor_get(v_opt_4623_, 0);
v_defValue_4625_ = lean_ctor_get(v_opt_4623_, 1);
v_map_4626_ = lean_ctor_get(v_opts_4622_, 0);
v___x_4627_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4626_, v_name_4624_);
if (lean_obj_tag(v___x_4627_) == 0)
{
lean_inc(v_defValue_4625_);
return v_defValue_4625_;
}
else
{
lean_object* v_val_4628_; 
v_val_4628_ = lean_ctor_get(v___x_4627_, 0);
lean_inc(v_val_4628_);
lean_dec_ref_known(v___x_4627_, 1);
if (lean_obj_tag(v_val_4628_) == 3)
{
lean_object* v_v_4629_; 
v_v_4629_ = lean_ctor_get(v_val_4628_, 0);
lean_inc(v_v_4629_);
lean_dec_ref_known(v_val_4628_, 1);
return v_v_4629_;
}
else
{
lean_dec(v_val_4628_);
lean_inc(v_defValue_4625_);
return v_defValue_4625_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__0___boxed(lean_object* v_opts_4630_, lean_object* v_opt_4631_){
_start:
{
lean_object* v_res_4632_; 
v_res_4632_ = l_Lean_Option_get___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__0(v_opts_4630_, v_opt_4631_);
lean_dec_ref(v_opt_4631_);
lean_dec_ref(v_opts_4630_);
return v_res_4632_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg(lean_object* v_as_4633_, size_t v_i_4634_, size_t v_stop_4635_, lean_object* v_b_4636_){
_start:
{
uint8_t v___x_4637_; 
v___x_4637_ = lean_usize_dec_eq(v_i_4634_, v_stop_4635_);
if (v___x_4637_ == 0)
{
lean_object* v___x_4638_; lean_object* v_key_4639_; lean_object* v_entry_4640_; lean_object* v___x_4641_; size_t v___x_4642_; size_t v___x_4643_; 
v___x_4638_ = lean_array_uget_borrowed(v_as_4633_, v_i_4634_);
v_key_4639_ = lean_ctor_get(v___x_4638_, 0);
v_entry_4640_ = lean_ctor_get(v___x_4638_, 1);
lean_inc_ref(v_entry_4640_);
lean_inc(v_key_4639_);
v___x_4641_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg(v_b_4636_, v_key_4639_, v_entry_4640_);
v___x_4642_ = ((size_t)1ULL);
v___x_4643_ = lean_usize_add(v_i_4634_, v___x_4642_);
v_i_4634_ = v___x_4643_;
v_b_4636_ = v___x_4641_;
goto _start;
}
else
{
return v_b_4636_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg___boxed(lean_object* v_as_4645_, lean_object* v_i_4646_, lean_object* v_stop_4647_, lean_object* v_b_4648_){
_start:
{
size_t v_i_boxed_4649_; size_t v_stop_boxed_4650_; lean_object* v_res_4651_; 
v_i_boxed_4649_ = lean_unbox_usize(v_i_4646_);
lean_dec(v_i_4646_);
v_stop_boxed_4650_ = lean_unbox_usize(v_stop_4647_);
lean_dec(v_stop_4647_);
v_res_4651_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg(v_as_4645_, v_i_boxed_4649_, v_stop_boxed_4650_, v_b_4648_);
lean_dec_ref(v_as_4645_);
return v_res_4651_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0(void){
_start:
{
lean_object* v___x_4652_; lean_object* v___x_4653_; 
v___x_4652_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0);
v___x_4653_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4653_, 0, v___x_4652_);
return v___x_4653_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1(void){
_start:
{
lean_object* v___x_4654_; lean_object* v___x_4655_; lean_object* v___x_4656_; 
v___x_4654_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_4655_ = lean_unsigned_to_nat(0u);
v___x_4656_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_4656_, 0, v___x_4655_);
lean_ctor_set(v___x_4656_, 1, v___x_4655_);
lean_ctor_set(v___x_4656_, 2, v___x_4655_);
lean_ctor_set(v___x_4656_, 3, v___x_4655_);
lean_ctor_set(v___x_4656_, 4, v___x_4654_);
lean_ctor_set(v___x_4656_, 5, v___x_4654_);
lean_ctor_set(v___x_4656_, 6, v___x_4654_);
lean_ctor_set(v___x_4656_, 7, v___x_4654_);
lean_ctor_set(v___x_4656_, 8, v___x_4654_);
lean_ctor_set(v___x_4656_, 9, v___x_4654_);
lean_ctor_set(v___x_4656_, 10, v___x_4654_);
return v___x_4656_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__2(void){
_start:
{
lean_object* v___x_4657_; lean_object* v___x_4658_; lean_object* v___x_4659_; 
v___x_4657_ = lean_unsigned_to_nat(32u);
v___x_4658_ = lean_mk_empty_array_with_capacity(v___x_4657_);
v___x_4659_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4659_, 0, v___x_4658_);
return v___x_4659_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3(void){
_start:
{
size_t v___x_4660_; lean_object* v___x_4661_; lean_object* v___x_4662_; lean_object* v___x_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; 
v___x_4660_ = ((size_t)5ULL);
v___x_4661_ = lean_unsigned_to_nat(0u);
v___x_4662_ = lean_unsigned_to_nat(32u);
v___x_4663_ = lean_mk_empty_array_with_capacity(v___x_4662_);
v___x_4664_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__2);
v___x_4665_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_4665_, 0, v___x_4664_);
lean_ctor_set(v___x_4665_, 1, v___x_4663_);
lean_ctor_set(v___x_4665_, 2, v___x_4661_);
lean_ctor_set(v___x_4665_, 3, v___x_4661_);
lean_ctor_set_usize(v___x_4665_, 4, v___x_4660_);
return v___x_4665_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__4(void){
_start:
{
lean_object* v___x_4666_; lean_object* v___x_4667_; 
v___x_4666_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_4667_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4667_, 0, v___x_4666_);
lean_ctor_set(v___x_4667_, 1, v___x_4666_);
lean_ctor_set(v___x_4667_, 2, v___x_4666_);
lean_ctor_set(v___x_4667_, 3, v___x_4666_);
lean_ctor_set(v___x_4667_, 4, v___x_4666_);
return v___x_4667_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__5(void){
_start:
{
lean_object* v___x_4668_; lean_object* v___x_4669_; lean_object* v___x_4670_; lean_object* v___x_4671_; 
v___x_4668_ = lean_box(1);
v___x_4669_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3);
v___x_4670_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_4671_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4671_, 0, v___x_4670_);
lean_ctor_set(v___x_4671_, 1, v___x_4669_);
lean_ctor_set(v___x_4671_, 2, v___x_4668_);
return v___x_4671_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__7(void){
_start:
{
lean_object* v___x_4674_; lean_object* v___x_4675_; lean_object* v___x_4676_; 
v___x_4674_ = lean_unsigned_to_nat(1u);
v___x_4675_ = l_Lean_firstFrontendMacroScope;
v___x_4676_ = lean_nat_add(v___x_4675_, v___x_4674_);
return v___x_4676_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__9(void){
_start:
{
lean_object* v___x_4681_; uint64_t v___x_4682_; lean_object* v___x_4683_; 
v___x_4681_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3);
v___x_4682_ = 0ULL;
v___x_4683_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4683_, 0, v___x_4681_);
lean_ctor_set_uint64(v___x_4683_, sizeof(void*)*1, v___x_4682_);
return v___x_4683_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__10(void){
_start:
{
lean_object* v___x_4684_; lean_object* v___x_4685_; lean_object* v___x_4686_; lean_object* v___x_4687_; 
v___x_4684_ = lean_unsigned_to_nat(0u);
v___x_4685_ = l_Lean_Options_empty;
v___x_4686_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__6));
v___x_4687_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_4687_, 0, v___x_4686_);
lean_ctor_set(v___x_4687_, 1, v___x_4685_);
lean_ctor_set(v___x_4687_, 2, v___x_4686_);
lean_ctor_set(v___x_4687_, 3, v___x_4684_);
lean_ctor_set(v___x_4687_, 4, v___x_4684_);
lean_ctor_set(v___x_4687_, 5, v___x_4684_);
lean_ctor_set(v___x_4687_, 6, v___x_4686_);
lean_ctor_set(v___x_4687_, 7, v___x_4686_);
return v___x_4687_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__11(void){
_start:
{
lean_object* v___x_4688_; lean_object* v___x_4689_; lean_object* v___x_4690_; 
v___x_4688_ = l_Lean_NameSet_empty;
v___x_4689_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3);
v___x_4690_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4690_, 0, v___x_4689_);
lean_ctor_set(v___x_4690_, 1, v___x_4689_);
lean_ctor_set(v___x_4690_, 2, v___x_4688_);
return v___x_4690_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__12(void){
_start:
{
lean_object* v___x_4691_; lean_object* v___x_4692_; uint8_t v___x_4693_; lean_object* v___x_4694_; 
v___x_4691_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3);
v___x_4692_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_4693_ = 1;
v___x_4694_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_4694_, 0, v___x_4692_);
lean_ctor_set(v___x_4694_, 1, v___x_4692_);
lean_ctor_set(v___x_4694_, 2, v___x_4691_);
lean_ctor_set_uint8(v___x_4694_, sizeof(void*)*3, v___x_4693_);
return v___x_4694_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__13(void){
_start:
{
lean_object* v___x_4695_; lean_object* v___x_4696_; 
v___x_4695_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_4696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4696_, 0, v___x_4695_);
lean_ctor_set(v___x_4696_, 1, v___x_4695_);
return v___x_4696_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg(lean_object* v_cctx_4697_, lean_object* v_env_4698_, lean_object* v_modName_4699_, lean_object* v_d_4700_, lean_object* v_cacheRef_4701_, lean_object* v_tree_4702_, lean_object* v_act_4703_, lean_object* v_c_4704_){
_start:
{
uint8_t v___x_4706_; 
lean_inc_ref(v_c_4704_);
v___x_4706_ = l_Lean_AsyncConstantInfo_isUnsafe(v_c_4704_);
if (v___x_4706_ == 0)
{
lean_object* v_name_4707_; uint8_t v___x_4708_; 
v_name_4707_ = lean_ctor_get(v_c_4704_, 0);
lean_inc_n(v_name_4707_, 2);
v___x_4708_ = l_Lean_Meta_LazyDiscrTree_blacklistInsertion(v_env_4698_, v_name_4707_);
if (v___x_4708_ == 0)
{
lean_object* v___x_4709_; uint8_t v___x_4710_; lean_object* v___x_4711_; lean_object* v_ngen_4712_; lean_object* v_core_4713_; lean_object* v_meta_4714_; lean_object* v___x_4716_; uint8_t v_isShared_4717_; uint8_t v_isSharedCheck_4840_; 
v___x_4709_ = lean_box(1);
v___x_4710_ = 1;
v___x_4711_ = lean_st_ref_get(v_cacheRef_4701_);
v_ngen_4712_ = lean_ctor_get(v___x_4711_, 0);
v_core_4713_ = lean_ctor_get(v___x_4711_, 1);
v_meta_4714_ = lean_ctor_get(v___x_4711_, 2);
v_isSharedCheck_4840_ = !lean_is_exclusive(v___x_4711_);
if (v_isSharedCheck_4840_ == 0)
{
v___x_4716_ = v___x_4711_;
v_isShared_4717_ = v_isSharedCheck_4840_;
goto v_resetjp_4715_;
}
else
{
lean_inc(v_meta_4714_);
lean_inc(v_core_4713_);
lean_inc(v_ngen_4712_);
lean_dec(v___x_4711_);
v___x_4716_ = lean_box(0);
v_isShared_4717_ = v_isSharedCheck_4840_;
goto v_resetjp_4715_;
}
v_resetjp_4715_:
{
lean_object* v___x_4718_; lean_object* v___x_4719_; lean_object* v___x_4720_; lean_object* v___x_4721_; lean_object* v___x_4722_; lean_object* v___x_4723_; lean_object* v___x_4724_; uint8_t v___x_4725_; uint8_t v___x_4726_; uint8_t v___x_4727_; lean_object* v___x_4728_; lean_object* v___x_4729_; lean_object* v___x_4730_; lean_object* v___x_4731_; lean_object* v___x_4732_; lean_object* v___x_4733_; lean_object* v___x_4734_; lean_object* v___x_4735_; lean_object* v___x_4736_; lean_object* v___x_4737_; lean_object* v___x_4738_; lean_object* v___x_4739_; lean_object* v___x_4740_; lean_object* v___x_4741_; uint16_t v___y_4743_; lean_object* v___y_4744_; lean_object* v_fileName_4745_; lean_object* v_fileMap_4746_; lean_object* v_currNamespace_4747_; lean_object* v_openDecls_4748_; lean_object* v_initHeartbeats_4749_; lean_object* v_maxHeartbeats_4750_; lean_object* v_quotContext_4751_; lean_object* v_currMacroScope_4752_; lean_object* v_cancelTk_x3f_4753_; lean_object* v_inheritedTraceOptions_4754_; lean_object* v_currRecDepth_4755_; lean_object* v_ref_4756_; uint8_t v_suppressElabErrors_4757_; uint8_t v_checkDeprecated_4758_; uint8_t v_isRecordingDeps_4759_; lean_object* v___x_4786_; lean_object* v___x_4787_; lean_object* v_toCold_4788_; lean_object* v_currRecDepth_4789_; lean_object* v_ref_4790_; uint8_t v_suppressElabErrors_4791_; uint8_t v_checkDeprecated_4792_; uint8_t v_isRecordingDeps_4793_; lean_object* v_fileName_4794_; lean_object* v_fileMap_4795_; lean_object* v_options_4796_; lean_object* v_currNamespace_4797_; lean_object* v_openDecls_4798_; lean_object* v_initHeartbeats_4799_; lean_object* v_maxHeartbeats_4800_; lean_object* v_quotContext_4801_; lean_object* v_currMacroScope_4802_; lean_object* v_cancelTk_x3f_4803_; uint16_t v___y_4805_; lean_object* v___y_4806_; uint8_t v___y_4807_; lean_object* v___y_4830_; 
v___x_4718_ = lean_unsigned_to_nat(0u);
v___x_4719_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1);
v___x_4720_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3);
v___x_4721_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__4, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__4_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__4);
v___x_4722_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4722_, 0, v___x_4719_);
lean_ctor_set(v___x_4722_, 1, v_meta_4714_);
lean_ctor_set(v___x_4722_, 2, v___x_4709_);
lean_ctor_set(v___x_4722_, 3, v___x_4720_);
lean_ctor_set(v___x_4722_, 4, v___x_4721_);
lean_inc_ref(v_ngen_4712_);
v___x_4723_ = l_Lean_Meta_LazyDiscrTree_Cache_empty(v_ngen_4712_);
v___x_4724_ = lean_st_ref_swap(v_cacheRef_4701_, v___x_4723_);
lean_dec(v___x_4724_);
v___x_4725_ = 2;
v___x_4726_ = 0;
v___x_4727_ = 2;
v___x_4728_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_4728_, 0, v___x_4708_);
lean_ctor_set_uint8(v___x_4728_, 1, v___x_4708_);
lean_ctor_set_uint8(v___x_4728_, 2, v___x_4708_);
lean_ctor_set_uint8(v___x_4728_, 3, v___x_4708_);
lean_ctor_set_uint8(v___x_4728_, 4, v___x_4708_);
lean_ctor_set_uint8(v___x_4728_, 5, v___x_4710_);
lean_ctor_set_uint8(v___x_4728_, 6, v___x_4710_);
lean_ctor_set_uint8(v___x_4728_, 7, v___x_4708_);
lean_ctor_set_uint8(v___x_4728_, 8, v___x_4710_);
lean_ctor_set_uint8(v___x_4728_, 9, v___x_4725_);
lean_ctor_set_uint8(v___x_4728_, 10, v___x_4726_);
lean_ctor_set_uint8(v___x_4728_, 11, v___x_4710_);
lean_ctor_set_uint8(v___x_4728_, 12, v___x_4710_);
lean_ctor_set_uint8(v___x_4728_, 13, v___x_4710_);
lean_ctor_set_uint8(v___x_4728_, 14, v___x_4727_);
lean_ctor_set_uint8(v___x_4728_, 15, v___x_4710_);
lean_ctor_set_uint8(v___x_4728_, 16, v___x_4710_);
lean_ctor_set_uint8(v___x_4728_, 17, v___x_4710_);
lean_ctor_set_uint8(v___x_4728_, 18, v___x_4710_);
lean_ctor_set_uint8(v___x_4728_, 19, v___x_4708_);
lean_ctor_set_uint8(v___x_4728_, 20, v___x_4710_);
v___x_4729_ = l_Lean_Meta_Config_toConfigWithKey(v___x_4728_);
v___x_4730_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__5, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__5_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__5);
v___x_4731_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__6));
v___x_4732_ = lean_box(0);
v___x_4733_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4733_, 0, v___x_4729_);
lean_ctor_set(v___x_4733_, 1, v___x_4709_);
lean_ctor_set(v___x_4733_, 2, v___x_4730_);
lean_ctor_set(v___x_4733_, 3, v___x_4731_);
lean_ctor_set(v___x_4733_, 4, v___x_4732_);
lean_ctor_set(v___x_4733_, 5, v___x_4718_);
lean_ctor_set(v___x_4733_, 6, v___x_4732_);
lean_ctor_set_uint8(v___x_4733_, sizeof(void*)*7, v___x_4708_);
lean_ctor_set_uint8(v___x_4733_, sizeof(void*)*7 + 1, v___x_4708_);
lean_ctor_set_uint8(v___x_4733_, sizeof(void*)*7 + 2, v___x_4708_);
lean_ctor_set_uint8(v___x_4733_, sizeof(void*)*7 + 3, v___x_4710_);
v___x_4734_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__7, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__7_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__7);
v___x_4735_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__8));
v___x_4736_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__9, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__9_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__9);
v___x_4737_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__10, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__10_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__10);
v___x_4738_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__11, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__11_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__11);
v___x_4739_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__12, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__12_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__12);
v___x_4740_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_4740_, 0, v_env_4698_);
lean_ctor_set(v___x_4740_, 1, v___x_4734_);
lean_ctor_set(v___x_4740_, 2, v_ngen_4712_);
lean_ctor_set(v___x_4740_, 3, v___x_4735_);
lean_ctor_set(v___x_4740_, 4, v___x_4736_);
lean_ctor_set(v___x_4740_, 5, v_core_4713_);
lean_ctor_set(v___x_4740_, 6, v___x_4737_);
lean_ctor_set(v___x_4740_, 7, v___x_4738_);
lean_ctor_set(v___x_4740_, 8, v___x_4739_);
lean_ctor_set(v___x_4740_, 9, v___x_4731_);
v___x_4741_ = lean_st_mk_ref(v___x_4740_);
v___x_4786_ = l_Lean_inheritedTraceOptions;
v___x_4787_ = lean_st_ref_get(v___x_4786_);
v_toCold_4788_ = lean_ctor_get(v_cctx_4697_, 0);
lean_inc_ref(v_toCold_4788_);
v_currRecDepth_4789_ = lean_ctor_get(v_cctx_4697_, 1);
lean_inc(v_currRecDepth_4789_);
v_ref_4790_ = lean_ctor_get(v_cctx_4697_, 2);
lean_inc(v_ref_4790_);
v_suppressElabErrors_4791_ = lean_ctor_get_uint8(v_cctx_4697_, sizeof(void*)*3 + 2);
v_checkDeprecated_4792_ = lean_ctor_get_uint8(v_cctx_4697_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4793_ = lean_ctor_get_uint8(v_cctx_4697_, sizeof(void*)*3 + 4);
lean_dec_ref(v_cctx_4697_);
v_fileName_4794_ = lean_ctor_get(v_toCold_4788_, 0);
lean_inc_ref(v_fileName_4794_);
v_fileMap_4795_ = lean_ctor_get(v_toCold_4788_, 1);
lean_inc_ref(v_fileMap_4795_);
v_options_4796_ = lean_ctor_get(v_toCold_4788_, 2);
lean_inc_ref(v_options_4796_);
v_currNamespace_4797_ = lean_ctor_get(v_toCold_4788_, 4);
lean_inc(v_currNamespace_4797_);
v_openDecls_4798_ = lean_ctor_get(v_toCold_4788_, 5);
lean_inc(v_openDecls_4798_);
v_initHeartbeats_4799_ = lean_ctor_get(v_toCold_4788_, 6);
lean_inc(v_initHeartbeats_4799_);
v_maxHeartbeats_4800_ = lean_ctor_get(v_toCold_4788_, 7);
lean_inc(v_maxHeartbeats_4800_);
v_quotContext_4801_ = lean_ctor_get(v_toCold_4788_, 8);
lean_inc(v_quotContext_4801_);
v_currMacroScope_4802_ = lean_ctor_get(v_toCold_4788_, 9);
lean_inc(v_currMacroScope_4802_);
v_cancelTk_x3f_4803_ = lean_ctor_get(v_toCold_4788_, 10);
lean_inc(v_cancelTk_x3f_4803_);
lean_dec_ref(v_toCold_4788_);
if (v_isRecordingDeps_4793_ == 0)
{
v___y_4830_ = v_options_4796_;
goto v___jp_4829_;
}
else
{
lean_object* v___x_4839_; 
v___x_4839_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_4796_);
v___y_4830_ = v___x_4839_;
goto v___jp_4829_;
}
v___jp_4742_:
{
lean_object* v___x_4760_; lean_object* v___x_4761_; lean_object* v___x_4762_; lean_object* v___x_4763_; lean_object* v___x_4764_; lean_object* v___x_4765_; 
v___x_4760_ = l_Lean_maxRecDepth;
v___x_4761_ = l_Lean_Option_get___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__0(v___y_4744_, v___x_4760_);
v___x_4762_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_4762_, 0, v_fileName_4745_);
lean_ctor_set(v___x_4762_, 1, v_fileMap_4746_);
lean_ctor_set(v___x_4762_, 2, v___y_4744_);
lean_ctor_set(v___x_4762_, 3, v___x_4761_);
lean_ctor_set(v___x_4762_, 4, v_currNamespace_4747_);
lean_ctor_set(v___x_4762_, 5, v_openDecls_4748_);
lean_ctor_set(v___x_4762_, 6, v_initHeartbeats_4749_);
lean_ctor_set(v___x_4762_, 7, v_maxHeartbeats_4750_);
lean_ctor_set(v___x_4762_, 8, v_quotContext_4751_);
lean_ctor_set(v___x_4762_, 9, v_currMacroScope_4752_);
lean_ctor_set(v___x_4762_, 10, v_cancelTk_x3f_4753_);
lean_ctor_set(v___x_4762_, 11, v_inheritedTraceOptions_4754_);
v___x_4763_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4763_, 0, v___x_4762_);
lean_ctor_set(v___x_4763_, 1, v_currRecDepth_4755_);
lean_ctor_set(v___x_4763_, 2, v_ref_4756_);
lean_ctor_set_uint16(v___x_4763_, sizeof(void*)*3, v___y_4743_);
lean_ctor_set_uint8(v___x_4763_, sizeof(void*)*3 + 2, v_suppressElabErrors_4757_);
lean_ctor_set_uint8(v___x_4763_, sizeof(void*)*3 + 3, v_checkDeprecated_4758_);
lean_ctor_set_uint8(v___x_4763_, sizeof(void*)*3 + 4, v_isRecordingDeps_4759_);
v___x_4764_ = lean_st_mk_ref(v___x_4722_);
lean_inc(v___x_4741_);
lean_inc(v___x_4764_);
lean_inc(v_name_4707_);
v___x_4765_ = lean_apply_7(v_act_4703_, v_name_4707_, v_c_4704_, v___x_4733_, v___x_4764_, v___x_4763_, v___x_4741_, lean_box(0));
if (lean_obj_tag(v___x_4765_) == 0)
{
lean_object* v_a_4766_; lean_object* v___x_4767_; lean_object* v___x_4768_; lean_object* v_ngen_4769_; lean_object* v_cache_4770_; lean_object* v_cache_4771_; lean_object* v___x_4773_; 
lean_dec(v_name_4707_);
lean_dec(v_modName_4699_);
v_a_4766_ = lean_ctor_get(v___x_4765_, 0);
lean_inc(v_a_4766_);
lean_dec_ref_known(v___x_4765_, 1);
v___x_4767_ = lean_st_ref_get(v___x_4764_);
lean_dec(v___x_4764_);
v___x_4768_ = lean_st_ref_get(v___x_4741_);
lean_dec(v___x_4741_);
v_ngen_4769_ = lean_ctor_get(v___x_4768_, 2);
lean_inc_ref(v_ngen_4769_);
v_cache_4770_ = lean_ctor_get(v___x_4768_, 5);
lean_inc_ref(v_cache_4770_);
lean_dec(v___x_4768_);
v_cache_4771_ = lean_ctor_get(v___x_4767_, 1);
lean_inc_ref(v_cache_4771_);
lean_dec(v___x_4767_);
if (v_isShared_4717_ == 0)
{
lean_ctor_set(v___x_4716_, 2, v_cache_4771_);
lean_ctor_set(v___x_4716_, 1, v_cache_4770_);
lean_ctor_set(v___x_4716_, 0, v_ngen_4769_);
v___x_4773_ = v___x_4716_;
goto v_reusejp_4772_;
}
else
{
lean_object* v_reuseFailAlloc_4780_; 
v_reuseFailAlloc_4780_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4780_, 0, v_ngen_4769_);
lean_ctor_set(v_reuseFailAlloc_4780_, 1, v_cache_4770_);
lean_ctor_set(v_reuseFailAlloc_4780_, 2, v_cache_4771_);
v___x_4773_ = v_reuseFailAlloc_4780_;
goto v_reusejp_4772_;
}
v_reusejp_4772_:
{
lean_object* v___x_4774_; lean_object* v___x_4775_; uint8_t v___x_4776_; 
v___x_4774_ = lean_st_ref_swap(v_cacheRef_4701_, v___x_4773_);
lean_dec(v___x_4774_);
v___x_4775_ = lean_array_get_size(v_a_4766_);
v___x_4776_ = lean_nat_dec_lt(v___x_4718_, v___x_4775_);
if (v___x_4776_ == 0)
{
lean_dec(v_a_4766_);
return v_tree_4702_;
}
else
{
size_t v___x_4777_; size_t v___x_4778_; lean_object* v___x_4779_; 
v___x_4777_ = ((size_t)0ULL);
v___x_4778_ = lean_usize_of_nat(v___x_4775_);
v___x_4779_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg(v_a_4766_, v___x_4777_, v___x_4778_, v_tree_4702_);
lean_dec(v_a_4766_);
return v___x_4779_;
}
}
}
else
{
lean_object* v_a_4781_; lean_object* v___x_4782_; lean_object* v___x_4783_; lean_object* v___x_4784_; lean_object* v___x_4785_; 
lean_dec(v___x_4764_);
lean_dec(v___x_4741_);
lean_del_object(v___x_4716_);
v_a_4781_ = lean_ctor_get(v___x_4765_, 0);
lean_inc(v_a_4781_);
lean_dec_ref_known(v___x_4765_, 1);
v___x_4782_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4782_, 0, v_modName_4699_);
lean_ctor_set(v___x_4782_, 1, v_name_4707_);
lean_ctor_set(v___x_4782_, 2, v_a_4781_);
v___x_4783_ = lean_st_ref_take(v_d_4700_);
v___x_4784_ = lean_array_push(v___x_4783_, v___x_4782_);
v___x_4785_ = lean_st_ref_put(v_d_4700_, v___x_4784_);
return v_tree_4702_;
}
}
v___jp_4804_:
{
lean_object* v___x_4808_; lean_object* v_env_4809_; lean_object* v_nextMacroScope_4810_; lean_object* v_ngen_4811_; lean_object* v_auxDeclNGen_4812_; lean_object* v_traceState_4813_; lean_object* v_recordedDeps_4814_; lean_object* v_messages_4815_; lean_object* v_infoState_4816_; lean_object* v_snapshotTasks_4817_; lean_object* v___x_4819_; uint8_t v_isShared_4820_; uint8_t v_isSharedCheck_4827_; 
v___x_4808_ = lean_st_ref_take(v___x_4741_);
v_env_4809_ = lean_ctor_get(v___x_4808_, 0);
v_nextMacroScope_4810_ = lean_ctor_get(v___x_4808_, 1);
v_ngen_4811_ = lean_ctor_get(v___x_4808_, 2);
v_auxDeclNGen_4812_ = lean_ctor_get(v___x_4808_, 3);
v_traceState_4813_ = lean_ctor_get(v___x_4808_, 4);
v_recordedDeps_4814_ = lean_ctor_get(v___x_4808_, 6);
v_messages_4815_ = lean_ctor_get(v___x_4808_, 7);
v_infoState_4816_ = lean_ctor_get(v___x_4808_, 8);
v_snapshotTasks_4817_ = lean_ctor_get(v___x_4808_, 9);
v_isSharedCheck_4827_ = !lean_is_exclusive(v___x_4808_);
if (v_isSharedCheck_4827_ == 0)
{
lean_object* v_unused_4828_; 
v_unused_4828_ = lean_ctor_get(v___x_4808_, 5);
lean_dec(v_unused_4828_);
v___x_4819_ = v___x_4808_;
v_isShared_4820_ = v_isSharedCheck_4827_;
goto v_resetjp_4818_;
}
else
{
lean_inc(v_snapshotTasks_4817_);
lean_inc(v_infoState_4816_);
lean_inc(v_messages_4815_);
lean_inc(v_recordedDeps_4814_);
lean_inc(v_traceState_4813_);
lean_inc(v_auxDeclNGen_4812_);
lean_inc(v_ngen_4811_);
lean_inc(v_nextMacroScope_4810_);
lean_inc(v_env_4809_);
lean_dec(v___x_4808_);
v___x_4819_ = lean_box(0);
v_isShared_4820_ = v_isSharedCheck_4827_;
goto v_resetjp_4818_;
}
v_resetjp_4818_:
{
lean_object* v___x_4821_; lean_object* v___x_4822_; lean_object* v___x_4824_; 
v___x_4821_ = l_Lean_Kernel_enableDiag(v_env_4809_, v___y_4807_);
v___x_4822_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__13, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__13_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__13);
if (v_isShared_4820_ == 0)
{
lean_ctor_set(v___x_4819_, 5, v___x_4822_);
lean_ctor_set(v___x_4819_, 0, v___x_4821_);
v___x_4824_ = v___x_4819_;
goto v_reusejp_4823_;
}
else
{
lean_object* v_reuseFailAlloc_4826_; 
v_reuseFailAlloc_4826_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4826_, 0, v___x_4821_);
lean_ctor_set(v_reuseFailAlloc_4826_, 1, v_nextMacroScope_4810_);
lean_ctor_set(v_reuseFailAlloc_4826_, 2, v_ngen_4811_);
lean_ctor_set(v_reuseFailAlloc_4826_, 3, v_auxDeclNGen_4812_);
lean_ctor_set(v_reuseFailAlloc_4826_, 4, v_traceState_4813_);
lean_ctor_set(v_reuseFailAlloc_4826_, 5, v___x_4822_);
lean_ctor_set(v_reuseFailAlloc_4826_, 6, v_recordedDeps_4814_);
lean_ctor_set(v_reuseFailAlloc_4826_, 7, v_messages_4815_);
lean_ctor_set(v_reuseFailAlloc_4826_, 8, v_infoState_4816_);
lean_ctor_set(v_reuseFailAlloc_4826_, 9, v_snapshotTasks_4817_);
v___x_4824_ = v_reuseFailAlloc_4826_;
goto v_reusejp_4823_;
}
v_reusejp_4823_:
{
lean_object* v___x_4825_; 
v___x_4825_ = lean_st_ref_put(v___x_4741_, v___x_4824_);
v___y_4743_ = v___y_4805_;
v___y_4744_ = v___y_4806_;
v_fileName_4745_ = v_fileName_4794_;
v_fileMap_4746_ = v_fileMap_4795_;
v_currNamespace_4747_ = v_currNamespace_4797_;
v_openDecls_4748_ = v_openDecls_4798_;
v_initHeartbeats_4749_ = v_initHeartbeats_4799_;
v_maxHeartbeats_4750_ = v_maxHeartbeats_4800_;
v_quotContext_4751_ = v_quotContext_4801_;
v_currMacroScope_4752_ = v_currMacroScope_4802_;
v_cancelTk_x3f_4753_ = v_cancelTk_x3f_4803_;
v_inheritedTraceOptions_4754_ = v___x_4787_;
v_currRecDepth_4755_ = v_currRecDepth_4789_;
v_ref_4756_ = v_ref_4790_;
v_suppressElabErrors_4757_ = v_suppressElabErrors_4791_;
v_checkDeprecated_4758_ = v_checkDeprecated_4792_;
v_isRecordingDeps_4759_ = v_isRecordingDeps_4793_;
goto v___jp_4742_;
}
}
}
v___jp_4829_:
{
uint16_t v___x_4831_; lean_object* v___x_4832_; lean_object* v_env_4833_; uint8_t v___x_4834_; uint16_t v___x_4835_; uint16_t v___x_4836_; uint16_t v___x_4837_; uint8_t v___x_4838_; 
v___x_4831_ = l_Lean_OptionFlags_ofOptions(v___y_4830_);
v___x_4832_ = lean_st_ref_get(v___x_4741_);
v_env_4833_ = lean_ctor_get(v___x_4832_, 0);
lean_inc_ref(v_env_4833_);
lean_dec(v___x_4832_);
v___x_4834_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_4833_);
lean_dec_ref(v_env_4833_);
v___x_4835_ = 512;
v___x_4836_ = lean_uint16_land(v___x_4831_, v___x_4835_);
v___x_4837_ = 0;
v___x_4838_ = lean_uint16_dec_eq(v___x_4836_, v___x_4837_);
if (v___x_4838_ == 0)
{
if (v___x_4834_ == 0)
{
v___y_4805_ = v___x_4831_;
v___y_4806_ = v___y_4830_;
v___y_4807_ = v___x_4710_;
goto v___jp_4804_;
}
else
{
v___y_4743_ = v___x_4831_;
v___y_4744_ = v___y_4830_;
v_fileName_4745_ = v_fileName_4794_;
v_fileMap_4746_ = v_fileMap_4795_;
v_currNamespace_4747_ = v_currNamespace_4797_;
v_openDecls_4748_ = v_openDecls_4798_;
v_initHeartbeats_4749_ = v_initHeartbeats_4799_;
v_maxHeartbeats_4750_ = v_maxHeartbeats_4800_;
v_quotContext_4751_ = v_quotContext_4801_;
v_currMacroScope_4752_ = v_currMacroScope_4802_;
v_cancelTk_x3f_4753_ = v_cancelTk_x3f_4803_;
v_inheritedTraceOptions_4754_ = v___x_4787_;
v_currRecDepth_4755_ = v_currRecDepth_4789_;
v_ref_4756_ = v_ref_4790_;
v_suppressElabErrors_4757_ = v_suppressElabErrors_4791_;
v_checkDeprecated_4758_ = v_checkDeprecated_4792_;
v_isRecordingDeps_4759_ = v_isRecordingDeps_4793_;
goto v___jp_4742_;
}
}
else
{
if (v___x_4834_ == 0)
{
v___y_4743_ = v___x_4831_;
v___y_4744_ = v___y_4830_;
v_fileName_4745_ = v_fileName_4794_;
v_fileMap_4746_ = v_fileMap_4795_;
v_currNamespace_4747_ = v_currNamespace_4797_;
v_openDecls_4748_ = v_openDecls_4798_;
v_initHeartbeats_4749_ = v_initHeartbeats_4799_;
v_maxHeartbeats_4750_ = v_maxHeartbeats_4800_;
v_quotContext_4751_ = v_quotContext_4801_;
v_currMacroScope_4752_ = v_currMacroScope_4802_;
v_cancelTk_x3f_4753_ = v_cancelTk_x3f_4803_;
v_inheritedTraceOptions_4754_ = v___x_4787_;
v_currRecDepth_4755_ = v_currRecDepth_4789_;
v_ref_4756_ = v_ref_4790_;
v_suppressElabErrors_4757_ = v_suppressElabErrors_4791_;
v_checkDeprecated_4758_ = v_checkDeprecated_4792_;
v_isRecordingDeps_4759_ = v_isRecordingDeps_4793_;
goto v___jp_4742_;
}
else
{
v___y_4805_ = v___x_4831_;
v___y_4806_ = v___y_4830_;
v___y_4807_ = v___x_4708_;
goto v___jp_4804_;
}
}
}
}
}
else
{
lean_dec(v_name_4707_);
lean_dec_ref(v_c_4704_);
lean_dec_ref(v_act_4703_);
lean_dec(v_modName_4699_);
lean_dec_ref(v_env_4698_);
lean_dec_ref(v_cctx_4697_);
return v_tree_4702_;
}
}
else
{
lean_dec_ref(v_c_4704_);
lean_dec_ref(v_act_4703_);
lean_dec(v_modName_4699_);
lean_dec_ref(v_env_4698_);
lean_dec_ref(v_cctx_4697_);
return v_tree_4702_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___boxed(lean_object* v_cctx_4841_, lean_object* v_env_4842_, lean_object* v_modName_4843_, lean_object* v_d_4844_, lean_object* v_cacheRef_4845_, lean_object* v_tree_4846_, lean_object* v_act_4847_, lean_object* v_c_4848_, lean_object* v_a_4849_){
_start:
{
lean_object* v_res_4850_; 
v_res_4850_ = l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg(v_cctx_4841_, v_env_4842_, v_modName_4843_, v_d_4844_, v_cacheRef_4845_, v_tree_4846_, v_act_4847_, v_c_4848_);
lean_dec(v_cacheRef_4845_);
lean_dec(v_d_4844_);
return v_res_4850_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData(lean_object* v_00_u03b1_4851_, lean_object* v_cctx_4852_, lean_object* v_env_4853_, lean_object* v_modName_4854_, lean_object* v_d_4855_, lean_object* v_cacheRef_4856_, lean_object* v_tree_4857_, lean_object* v_act_4858_, lean_object* v_c_4859_){
_start:
{
lean_object* v___x_4861_; 
v___x_4861_ = l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg(v_cctx_4852_, v_env_4853_, v_modName_4854_, v_d_4855_, v_cacheRef_4856_, v_tree_4857_, v_act_4858_, v_c_4859_);
return v___x_4861_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___boxed(lean_object* v_00_u03b1_4862_, lean_object* v_cctx_4863_, lean_object* v_env_4864_, lean_object* v_modName_4865_, lean_object* v_d_4866_, lean_object* v_cacheRef_4867_, lean_object* v_tree_4868_, lean_object* v_act_4869_, lean_object* v_c_4870_, lean_object* v_a_4871_){
_start:
{
lean_object* v_res_4872_; 
v_res_4872_ = l_Lean_Meta_LazyDiscrTree_addConstImportData(v_00_u03b1_4862_, v_cctx_4863_, v_env_4864_, v_modName_4865_, v_d_4866_, v_cacheRef_4867_, v_tree_4868_, v_act_4869_, v_c_4870_);
lean_dec(v_cacheRef_4867_);
lean_dec(v_d_4866_);
return v_res_4872_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1(lean_object* v_00_u03b1_4873_, lean_object* v_as_4874_, size_t v_i_4875_, size_t v_stop_4876_, lean_object* v_b_4877_){
_start:
{
lean_object* v___x_4878_; 
v___x_4878_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg(v_as_4874_, v_i_4875_, v_stop_4876_, v_b_4877_);
return v___x_4878_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___boxed(lean_object* v_00_u03b1_4879_, lean_object* v_as_4880_, lean_object* v_i_4881_, lean_object* v_stop_4882_, lean_object* v_b_4883_){
_start:
{
size_t v_i_boxed_4884_; size_t v_stop_boxed_4885_; lean_object* v_res_4886_; 
v_i_boxed_4884_ = lean_unbox_usize(v_i_4881_);
lean_dec(v_i_4881_);
v_stop_boxed_4885_ = lean_unbox_usize(v_stop_4882_);
lean_dec(v_stop_4882_);
v_res_4886_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1(v_00_u03b1_4879_, v_as_4880_, v_i_boxed_4884_, v_stop_boxed_4885_, v_b_4883_);
lean_dec_ref(v_as_4880_);
return v_res_4886_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___closed__0(void){
_start:
{
lean_object* v___x_4887_; lean_object* v___x_4888_; lean_object* v___x_4889_; 
v___x_4887_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__0));
v___x_4888_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1);
v___x_4889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4889_, 0, v___x_4888_);
lean_ctor_set(v___x_4889_, 1, v___x_4887_);
return v___x_4889_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg(){
_start:
{
lean_object* v___x_4891_; 
v___x_4891_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___closed__0);
return v___x_4891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___boxed(lean_object* v___dummy_4892_){
_start:
{
lean_object* v_res_4893_; 
v_res_4893_ = l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg();
return v_res_4893_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___closed__0(void){
_start:
{
lean_object* v___x_4894_; 
v___x_4894_ = l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg();
return v___x_4894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults(lean_object* v_00_u03b1_4895_){
_start:
{
lean_object* v___x_4896_; 
v___x_4896_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___closed__0);
return v___x_4896_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_append___redArg(lean_object* v_x_4897_, lean_object* v_y_4898_){
_start:
{
lean_object* v_tree_4899_; lean_object* v_errors_4900_; lean_object* v_tree_4901_; lean_object* v_errors_4902_; lean_object* v___x_4904_; uint8_t v_isShared_4905_; uint8_t v_isSharedCheck_4911_; 
v_tree_4899_ = lean_ctor_get(v_x_4897_, 0);
lean_inc_ref(v_tree_4899_);
v_errors_4900_ = lean_ctor_get(v_x_4897_, 1);
lean_inc_ref(v_errors_4900_);
lean_dec_ref(v_x_4897_);
v_tree_4901_ = lean_ctor_get(v_y_4898_, 0);
v_errors_4902_ = lean_ctor_get(v_y_4898_, 1);
v_isSharedCheck_4911_ = !lean_is_exclusive(v_y_4898_);
if (v_isSharedCheck_4911_ == 0)
{
v___x_4904_ = v_y_4898_;
v_isShared_4905_ = v_isSharedCheck_4911_;
goto v_resetjp_4903_;
}
else
{
lean_inc(v_errors_4902_);
lean_inc(v_tree_4901_);
lean_dec(v_y_4898_);
v___x_4904_ = lean_box(0);
v_isShared_4905_ = v_isSharedCheck_4911_;
goto v_resetjp_4903_;
}
v_resetjp_4903_:
{
lean_object* v___x_4906_; lean_object* v___x_4907_; lean_object* v___x_4909_; 
v___x_4906_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg(v_tree_4899_, v_tree_4901_);
v___x_4907_ = l_Array_append___redArg(v_errors_4900_, v_errors_4902_);
lean_dec_ref(v_errors_4902_);
if (v_isShared_4905_ == 0)
{
lean_ctor_set(v___x_4904_, 1, v___x_4907_);
lean_ctor_set(v___x_4904_, 0, v___x_4906_);
v___x_4909_ = v___x_4904_;
goto v_reusejp_4908_;
}
else
{
lean_object* v_reuseFailAlloc_4910_; 
v_reuseFailAlloc_4910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4910_, 0, v___x_4906_);
lean_ctor_set(v_reuseFailAlloc_4910_, 1, v___x_4907_);
v___x_4909_ = v_reuseFailAlloc_4910_;
goto v_reusejp_4908_;
}
v_reusejp_4908_:
{
return v___x_4909_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_append(lean_object* v_00_u03b1_4912_, lean_object* v_x_4913_, lean_object* v_y_4914_){
_start:
{
lean_object* v___x_4915_; 
v___x_4915_ = l_Lean_Meta_LazyDiscrTree_InitResults_append___redArg(v_x_4913_, v_y_4914_);
return v___x_4915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg(){
_start:
{
lean_object* v___x_4918_; 
v___x_4918_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg___closed__0));
return v___x_4918_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg___boxed(lean_object* v___dummy_4919_){
_start:
{
lean_object* v_res_4920_; 
v_res_4920_ = l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg();
return v_res_4920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_instAppend(lean_object* v_00_u03b1_4921_){
_start:
{
lean_object* v___x_4922_; 
v___x_4922_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg___closed__0));
return v___x_4922_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_toFlat___redArg(lean_object* v_d_4923_, lean_object* v_tree_4924_){
_start:
{
lean_object* v___x_4926_; lean_object* v___x_4927_; lean_object* v___x_4928_; 
v___x_4926_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_ImportData_new___closed__0));
v___x_4927_ = lean_st_ref_swap(v_d_4923_, v___x_4926_);
v___x_4928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4928_, 0, v_tree_4924_);
lean_ctor_set(v___x_4928_, 1, v___x_4927_);
return v___x_4928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_toFlat___redArg___boxed(lean_object* v_d_4929_, lean_object* v_tree_4930_, lean_object* v_a_4931_){
_start:
{
lean_object* v_res_4932_; 
v_res_4932_ = l_Lean_Meta_LazyDiscrTree_toFlat___redArg(v_d_4929_, v_tree_4930_);
lean_dec(v_d_4929_);
return v_res_4932_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_toFlat(lean_object* v_00_u03b1_4933_, lean_object* v_d_4934_, lean_object* v_tree_4935_){
_start:
{
lean_object* v___x_4937_; 
v___x_4937_ = l_Lean_Meta_LazyDiscrTree_toFlat___redArg(v_d_4934_, v_tree_4935_);
return v___x_4937_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_toFlat___boxed(lean_object* v_00_u03b1_4938_, lean_object* v_d_4939_, lean_object* v_tree_4940_, lean_object* v_a_4941_){
_start:
{
lean_object* v_res_4942_; 
v_res_4942_ = l_Lean_Meta_LazyDiscrTree_toFlat(v_00_u03b1_4938_, v_d_4939_, v_tree_4940_);
lean_dec(v_d_4939_);
return v_res_4942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg(lean_object* v_cctx_4943_, lean_object* v_env_4944_, lean_object* v_act_4945_, lean_object* v_d_4946_, lean_object* v_cacheRef_4947_, lean_object* v_tree_4948_, lean_object* v_mname_4949_, lean_object* v_mdata_4950_, lean_object* v_i_4951_){
_start:
{
lean_object* v_constants_4953_; lean_object* v___x_4954_; uint8_t v___x_4955_; 
v_constants_4953_ = lean_ctor_get(v_mdata_4950_, 2);
v___x_4954_ = lean_array_get_size(v_constants_4953_);
v___x_4955_ = lean_nat_dec_lt(v_i_4951_, v___x_4954_);
if (v___x_4955_ == 0)
{
lean_dec(v_i_4951_);
lean_dec(v_mname_4949_);
lean_dec_ref(v_act_4945_);
lean_dec_ref(v_env_4944_);
lean_dec_ref(v_cctx_4943_);
return v_tree_4948_;
}
else
{
lean_object* v___x_4956_; lean_object* v___x_4957_; lean_object* v___x_4958_; lean_object* v___x_4959_; lean_object* v___x_4960_; 
v___x_4956_ = lean_array_fget_borrowed(v_constants_4953_, v_i_4951_);
lean_inc(v___x_4956_);
v___x_4957_ = l_Lean_AsyncConstantInfo_ofConstantInfo(v___x_4956_);
lean_inc_ref(v_act_4945_);
lean_inc(v_mname_4949_);
lean_inc_ref(v_env_4944_);
lean_inc_ref(v_cctx_4943_);
v___x_4958_ = l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg(v_cctx_4943_, v_env_4944_, v_mname_4949_, v_d_4946_, v_cacheRef_4947_, v_tree_4948_, v_act_4945_, v___x_4957_);
v___x_4959_ = lean_unsigned_to_nat(1u);
v___x_4960_ = lean_nat_add(v_i_4951_, v___x_4959_);
lean_dec(v_i_4951_);
v_tree_4948_ = v___x_4958_;
v_i_4951_ = v___x_4960_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg___boxed(lean_object* v_cctx_4962_, lean_object* v_env_4963_, lean_object* v_act_4964_, lean_object* v_d_4965_, lean_object* v_cacheRef_4966_, lean_object* v_tree_4967_, lean_object* v_mname_4968_, lean_object* v_mdata_4969_, lean_object* v_i_4970_, lean_object* v_a_4971_){
_start:
{
lean_object* v_res_4972_; 
v_res_4972_ = l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg(v_cctx_4962_, v_env_4963_, v_act_4964_, v_d_4965_, v_cacheRef_4966_, v_tree_4967_, v_mname_4968_, v_mdata_4969_, v_i_4970_);
lean_dec_ref(v_mdata_4969_);
lean_dec(v_cacheRef_4966_);
lean_dec(v_d_4965_);
return v_res_4972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_loadImportedModule(lean_object* v_00_u03b1_4973_, lean_object* v_cctx_4974_, lean_object* v_env_4975_, lean_object* v_act_4976_, lean_object* v_d_4977_, lean_object* v_cacheRef_4978_, lean_object* v_tree_4979_, lean_object* v_mname_4980_, lean_object* v_mdata_4981_, lean_object* v_i_4982_){
_start:
{
lean_object* v___x_4984_; 
v___x_4984_ = l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg(v_cctx_4974_, v_env_4975_, v_act_4976_, v_d_4977_, v_cacheRef_4978_, v_tree_4979_, v_mname_4980_, v_mdata_4981_, v_i_4982_);
return v___x_4984_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_loadImportedModule___boxed(lean_object* v_00_u03b1_4985_, lean_object* v_cctx_4986_, lean_object* v_env_4987_, lean_object* v_act_4988_, lean_object* v_d_4989_, lean_object* v_cacheRef_4990_, lean_object* v_tree_4991_, lean_object* v_mname_4992_, lean_object* v_mdata_4993_, lean_object* v_i_4994_, lean_object* v_a_4995_){
_start:
{
lean_object* v_res_4996_; 
v_res_4996_ = l_Lean_Meta_LazyDiscrTree_loadImportedModule(v_00_u03b1_4985_, v_cctx_4986_, v_env_4987_, v_act_4988_, v_d_4989_, v_cacheRef_4990_, v_tree_4991_, v_mname_4992_, v_mdata_4993_, v_i_4994_);
lean_dec_ref(v_mdata_4993_);
lean_dec(v_cacheRef_4990_);
lean_dec(v_d_4989_);
return v_res_4996_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg(lean_object* v_cctx_4997_, lean_object* v_env_4998_, lean_object* v_act_4999_, lean_object* v_d_5000_, lean_object* v_cacheRef_5001_, lean_object* v_tree_5002_, lean_object* v_start_5003_, lean_object* v_stop_5004_){
_start:
{
uint8_t v___x_5006_; 
v___x_5006_ = lean_nat_dec_lt(v_start_5003_, v_stop_5004_);
if (v___x_5006_ == 0)
{
lean_object* v___x_5007_; 
lean_dec(v_start_5003_);
lean_dec_ref(v_act_4999_);
lean_dec_ref(v_env_4998_);
lean_dec_ref(v_cctx_4997_);
v___x_5007_ = l_Lean_Meta_LazyDiscrTree_toFlat___redArg(v_d_5000_, v_tree_5002_);
return v___x_5007_;
}
else
{
lean_object* v___x_5008_; lean_object* v_moduleNames_5009_; lean_object* v_moduleData_5010_; lean_object* v___x_5011_; lean_object* v___x_5012_; lean_object* v_mname_5013_; lean_object* v_mdata_5014_; lean_object* v___x_5015_; lean_object* v___x_5016_; lean_object* v___x_5017_; lean_object* v___x_5018_; 
v___x_5008_ = l_Lean_Environment_header(v_env_4998_);
v_moduleNames_5009_ = lean_ctor_get(v___x_5008_, 4);
lean_inc_ref(v_moduleNames_5009_);
v_moduleData_5010_ = lean_ctor_get(v___x_5008_, 7);
lean_inc_ref(v_moduleData_5010_);
lean_dec_ref(v___x_5008_);
v___x_5011_ = lean_box(0);
v___x_5012_ = l_Lean_instInhabitedModuleData_default;
v_mname_5013_ = lean_array_get(v___x_5011_, v_moduleNames_5009_, v_start_5003_);
lean_dec_ref(v_moduleNames_5009_);
v_mdata_5014_ = lean_array_get(v___x_5012_, v_moduleData_5010_, v_start_5003_);
lean_dec_ref(v_moduleData_5010_);
v___x_5015_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_act_4999_);
lean_inc_ref(v_env_4998_);
lean_inc_ref(v_cctx_4997_);
v___x_5016_ = l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg(v_cctx_4997_, v_env_4998_, v_act_4999_, v_d_5000_, v_cacheRef_5001_, v_tree_5002_, v_mname_5013_, v_mdata_5014_, v___x_5015_);
lean_dec(v_mdata_5014_);
v___x_5017_ = lean_unsigned_to_nat(1u);
v___x_5018_ = lean_nat_add(v_start_5003_, v___x_5017_);
lean_dec(v_start_5003_);
v_tree_5002_ = v___x_5016_;
v_start_5003_ = v___x_5018_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg___boxed(lean_object* v_cctx_5020_, lean_object* v_env_5021_, lean_object* v_act_5022_, lean_object* v_d_5023_, lean_object* v_cacheRef_5024_, lean_object* v_tree_5025_, lean_object* v_start_5026_, lean_object* v_stop_5027_, lean_object* v_a_5028_){
_start:
{
lean_object* v_res_5029_; 
v_res_5029_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg(v_cctx_5020_, v_env_5021_, v_act_5022_, v_d_5023_, v_cacheRef_5024_, v_tree_5025_, v_start_5026_, v_stop_5027_);
lean_dec(v_stop_5027_);
lean_dec(v_cacheRef_5024_);
lean_dec(v_d_5023_);
return v_res_5029_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go(lean_object* v_00_u03b1_5030_, lean_object* v_cctx_5031_, lean_object* v_env_5032_, lean_object* v_act_5033_, lean_object* v_d_5034_, lean_object* v_cacheRef_5035_, lean_object* v_tree_5036_, lean_object* v_start_5037_, lean_object* v_stop_5038_){
_start:
{
lean_object* v___x_5040_; 
v___x_5040_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg(v_cctx_5031_, v_env_5032_, v_act_5033_, v_d_5034_, v_cacheRef_5035_, v_tree_5036_, v_start_5037_, v_stop_5038_);
return v___x_5040_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___boxed(lean_object* v_00_u03b1_5041_, lean_object* v_cctx_5042_, lean_object* v_env_5043_, lean_object* v_act_5044_, lean_object* v_d_5045_, lean_object* v_cacheRef_5046_, lean_object* v_tree_5047_, lean_object* v_start_5048_, lean_object* v_stop_5049_, lean_object* v_a_5050_){
_start:
{
lean_object* v_res_5051_; 
v_res_5051_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go(v_00_u03b1_5041_, v_cctx_5042_, v_env_5043_, v_act_5044_, v_d_5045_, v_cacheRef_5046_, v_tree_5047_, v_start_5048_, v_stop_5049_);
lean_dec(v_stop_5049_);
lean_dec(v_cacheRef_5046_);
lean_dec(v_d_5045_);
return v_res_5051_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___redArg(lean_object* v_cctx_5052_, lean_object* v_ngen_5053_, lean_object* v_env_5054_, lean_object* v_act_5055_, lean_object* v_start_5056_, lean_object* v_stop_5057_){
_start:
{
lean_object* v___x_5059_; lean_object* v___x_5060_; lean_object* v___x_5061_; lean_object* v___x_5062_; lean_object* v___x_5063_; 
v___x_5059_ = l_Lean_Meta_LazyDiscrTree_Cache_empty(v_ngen_5053_);
v___x_5060_ = lean_st_mk_ref(v___x_5059_);
v___x_5061_ = l_Lean_Meta_LazyDiscrTree_ImportData_new();
v___x_5062_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1);
v___x_5063_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg(v_cctx_5052_, v_env_5054_, v_act_5055_, v___x_5061_, v___x_5060_, v___x_5062_, v_start_5056_, v_stop_5057_);
lean_dec(v___x_5060_);
lean_dec(v___x_5061_);
return v___x_5063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___redArg___boxed(lean_object* v_cctx_5064_, lean_object* v_ngen_5065_, lean_object* v_env_5066_, lean_object* v_act_5067_, lean_object* v_start_5068_, lean_object* v_stop_5069_, lean_object* v_a_5070_){
_start:
{
lean_object* v_res_5071_; 
v_res_5071_ = l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___redArg(v_cctx_5064_, v_ngen_5065_, v_env_5066_, v_act_5067_, v_start_5068_, v_stop_5069_);
lean_dec(v_stop_5069_);
return v_res_5071_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq(lean_object* v_00_u03b1_5072_, lean_object* v_cctx_5073_, lean_object* v_ngen_5074_, lean_object* v_env_5075_, lean_object* v_act_5076_, lean_object* v_start_5077_, lean_object* v_stop_5078_){
_start:
{
lean_object* v___x_5080_; 
v___x_5080_ = l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___redArg(v_cctx_5073_, v_ngen_5074_, v_env_5075_, v_act_5076_, v_start_5077_, v_stop_5078_);
return v___x_5080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___boxed(lean_object* v_00_u03b1_5081_, lean_object* v_cctx_5082_, lean_object* v_ngen_5083_, lean_object* v_env_5084_, lean_object* v_act_5085_, lean_object* v_start_5086_, lean_object* v_stop_5087_, lean_object* v_a_5088_){
_start:
{
lean_object* v_res_5089_; 
v_res_5089_ = l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq(v_00_u03b1_5081_, v_cctx_5082_, v_ngen_5083_, v_env_5084_, v_act_5085_, v_start_5086_, v_stop_5087_);
lean_dec(v_stop_5087_);
return v_res_5089_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___redArg___lam__0(lean_object* v_inst_5090_, lean_object* v_x1_5091_, lean_object* v_x2_5092_){
_start:
{
lean_object* v___x_5093_; lean_object* v___x_5094_; 
v___x_5093_ = lean_task_get_own(v_x2_5092_);
v___x_5094_ = lean_apply_2(v_inst_5090_, v_x1_5091_, v___x_5093_);
return v___x_5094_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___redArg(lean_object* v_inst_5095_, lean_object* v_z_5096_, lean_object* v_tasks_5097_){
_start:
{
lean_object* v___x_5098_; lean_object* v___x_5099_; lean_object* v___x_5100_; uint8_t v___x_5101_; 
v___x_5098_ = lean_unsigned_to_nat(0u);
v___x_5099_ = lean_array_get_size(v_tasks_5097_);
v___x_5100_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__9));
v___x_5101_ = lean_nat_dec_lt(v___x_5098_, v___x_5099_);
if (v___x_5101_ == 0)
{
lean_dec_ref(v_tasks_5097_);
lean_dec(v_inst_5095_);
return v_z_5096_;
}
else
{
lean_object* v___f_5102_; size_t v___x_5103_; size_t v___x_5104_; lean_object* v___x_5105_; 
v___f_5102_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_combineGet___redArg___lam__0), 3, 1);
lean_closure_set(v___f_5102_, 0, v_inst_5095_);
v___x_5103_ = ((size_t)0ULL);
v___x_5104_ = lean_usize_of_nat(v___x_5099_);
v___x_5105_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_5100_, v___f_5102_, v_tasks_5097_, v___x_5103_, v___x_5104_, v_z_5096_);
return v___x_5105_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet(lean_object* v_00_u03b1_5106_, lean_object* v_inst_5107_, lean_object* v_z_5108_, lean_object* v_tasks_5109_){
_start:
{
lean_object* v___x_5110_; 
v___x_5110_ = l_Lean_Meta_LazyDiscrTree_combineGet___redArg(v_inst_5107_, v_z_5108_, v_tasks_5109_);
return v___x_5110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg___lam__0(lean_object* v_toPure_5111_, lean_object* v___x_5112_, lean_object* v_____r_5113_){
_start:
{
lean_object* v___x_5114_; 
v___x_5114_ = lean_apply_2(v_toPure_5111_, lean_box(0), v___x_5112_);
return v___x_5114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg___lam__1(lean_object* v_toPure_5115_, lean_object* v_setNGen_5116_, lean_object* v_toBind_5117_, lean_object* v_ngen_5118_){
_start:
{
lean_object* v_namePrefix_5119_; lean_object* v_idx_5120_; lean_object* v___x_5122_; uint8_t v_isShared_5123_; uint8_t v_isSharedCheck_5134_; 
v_namePrefix_5119_ = lean_ctor_get(v_ngen_5118_, 0);
v_idx_5120_ = lean_ctor_get(v_ngen_5118_, 1);
v_isSharedCheck_5134_ = !lean_is_exclusive(v_ngen_5118_);
if (v_isSharedCheck_5134_ == 0)
{
v___x_5122_ = v_ngen_5118_;
v_isShared_5123_ = v_isSharedCheck_5134_;
goto v_resetjp_5121_;
}
else
{
lean_inc(v_idx_5120_);
lean_inc(v_namePrefix_5119_);
lean_dec(v_ngen_5118_);
v___x_5122_ = lean_box(0);
v_isShared_5123_ = v_isSharedCheck_5134_;
goto v_resetjp_5121_;
}
v_resetjp_5121_:
{
lean_object* v___x_5124_; lean_object* v___x_5125_; lean_object* v___x_5127_; 
lean_inc(v_idx_5120_);
lean_inc(v_namePrefix_5119_);
v___x_5124_ = l_Lean_Name_num___override(v_namePrefix_5119_, v_idx_5120_);
v___x_5125_ = lean_unsigned_to_nat(1u);
if (v_isShared_5123_ == 0)
{
lean_ctor_set(v___x_5122_, 1, v___x_5125_);
lean_ctor_set(v___x_5122_, 0, v___x_5124_);
v___x_5127_ = v___x_5122_;
goto v_reusejp_5126_;
}
else
{
lean_object* v_reuseFailAlloc_5133_; 
v_reuseFailAlloc_5133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5133_, 0, v___x_5124_);
lean_ctor_set(v_reuseFailAlloc_5133_, 1, v___x_5125_);
v___x_5127_ = v_reuseFailAlloc_5133_;
goto v_reusejp_5126_;
}
v_reusejp_5126_:
{
lean_object* v___f_5128_; lean_object* v___x_5129_; lean_object* v___x_5130_; lean_object* v___x_5131_; lean_object* v___x_5132_; 
v___f_5128_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg___lam__0), 3, 2);
lean_closure_set(v___f_5128_, 0, v_toPure_5115_);
lean_closure_set(v___f_5128_, 1, v___x_5127_);
v___x_5129_ = lean_nat_add(v_idx_5120_, v___x_5125_);
lean_dec(v_idx_5120_);
v___x_5130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5130_, 0, v_namePrefix_5119_);
lean_ctor_set(v___x_5130_, 1, v___x_5129_);
v___x_5131_ = lean_apply_1(v_setNGen_5116_, v___x_5130_);
v___x_5132_ = lean_apply_4(v_toBind_5117_, lean_box(0), lean_box(0), v___x_5131_, v___f_5128_);
return v___x_5132_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg(lean_object* v_inst_5135_, lean_object* v_inst_5136_){
_start:
{
lean_object* v_toApplicative_5137_; lean_object* v_toBind_5138_; lean_object* v_getNGen_5139_; lean_object* v_setNGen_5140_; lean_object* v_toPure_5141_; lean_object* v___f_5142_; lean_object* v___x_5143_; 
v_toApplicative_5137_ = lean_ctor_get(v_inst_5135_, 0);
lean_inc_ref(v_toApplicative_5137_);
v_toBind_5138_ = lean_ctor_get(v_inst_5135_, 1);
lean_inc_n(v_toBind_5138_, 2);
lean_dec_ref(v_inst_5135_);
v_getNGen_5139_ = lean_ctor_get(v_inst_5136_, 0);
lean_inc(v_getNGen_5139_);
v_setNGen_5140_ = lean_ctor_get(v_inst_5136_, 1);
lean_inc(v_setNGen_5140_);
lean_dec_ref(v_inst_5136_);
v_toPure_5141_ = lean_ctor_get(v_toApplicative_5137_, 1);
lean_inc(v_toPure_5141_);
lean_dec_ref(v_toApplicative_5137_);
v___f_5142_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg___lam__1), 4, 3);
lean_closure_set(v___f_5142_, 0, v_toPure_5141_);
lean_closure_set(v___f_5142_, 1, v_setNGen_5140_);
lean_closure_set(v___f_5142_, 2, v_toBind_5138_);
v___x_5143_ = lean_apply_4(v_toBind_5138_, lean_box(0), lean_box(0), v_getNGen_5139_, v___f_5142_);
return v___x_5143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen(lean_object* v_M_5144_, lean_object* v_inst_5145_, lean_object* v_inst_5146_){
_start:
{
lean_object* v___x_5147_; 
v___x_5147_ = l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg(v_inst_5145_, v_inst_5146_);
return v___x_5147_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg(lean_object* v_cctx_5148_, lean_object* v_env_5149_, lean_object* v_modName_5150_, lean_object* v_d_5151_, lean_object* v_val_5152_, lean_object* v_act_5153_, lean_object* v_as_5154_, size_t v_sz_5155_, size_t v_i_5156_, lean_object* v_b_5157_){
_start:
{
uint8_t v___x_5159_; 
v___x_5159_ = lean_usize_dec_lt(v_i_5156_, v_sz_5155_);
if (v___x_5159_ == 0)
{
lean_dec_ref(v_act_5153_);
lean_dec(v_modName_5150_);
lean_dec_ref(v_env_5149_);
lean_dec_ref(v_cctx_5148_);
return v_b_5157_;
}
else
{
lean_object* v_a_5160_; lean_object* v___x_5161_; size_t v___x_5162_; size_t v___x_5163_; 
v_a_5160_ = lean_array_uget_borrowed(v_as_5154_, v_i_5156_);
lean_inc(v_a_5160_);
lean_inc_ref(v_act_5153_);
lean_inc(v_modName_5150_);
lean_inc_ref(v_env_5149_);
lean_inc_ref(v_cctx_5148_);
v___x_5161_ = l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg(v_cctx_5148_, v_env_5149_, v_modName_5150_, v_d_5151_, v_val_5152_, v_b_5157_, v_act_5153_, v_a_5160_);
v___x_5162_ = ((size_t)1ULL);
v___x_5163_ = lean_usize_add(v_i_5156_, v___x_5162_);
v_i_5156_ = v___x_5163_;
v_b_5157_ = v___x_5161_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg___boxed(lean_object* v_cctx_5165_, lean_object* v_env_5166_, lean_object* v_modName_5167_, lean_object* v_d_5168_, lean_object* v_val_5169_, lean_object* v_act_5170_, lean_object* v_as_5171_, lean_object* v_sz_5172_, lean_object* v_i_5173_, lean_object* v_b_5174_, lean_object* v___y_5175_){
_start:
{
size_t v_sz_boxed_5176_; size_t v_i_boxed_5177_; lean_object* v_res_5178_; 
v_sz_boxed_5176_ = lean_unbox_usize(v_sz_5172_);
lean_dec(v_sz_5172_);
v_i_boxed_5177_ = lean_unbox_usize(v_i_5173_);
lean_dec(v_i_5173_);
v_res_5178_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg(v_cctx_5165_, v_env_5166_, v_modName_5167_, v_d_5168_, v_val_5169_, v_act_5170_, v_as_5171_, v_sz_boxed_5176_, v_i_boxed_5177_, v_b_5174_);
lean_dec_ref(v_as_5171_);
lean_dec(v_val_5169_);
lean_dec(v_d_5168_);
return v_res_5178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg(lean_object* v_cctx_5179_, lean_object* v_ngen_5180_, lean_object* v_env_5181_, lean_object* v_d_5182_, lean_object* v_act_5183_){
_start:
{
lean_object* v___x_5185_; lean_object* v_mainModule_5186_; lean_object* v___x_5187_; lean_object* v___x_5188_; lean_object* v___x_5189_; uint8_t v___x_5190_; lean_object* v___x_5191_; size_t v_sz_5192_; size_t v___x_5193_; lean_object* v___x_5194_; 
v___x_5185_ = l_Lean_Environment_header(v_env_5181_);
v_mainModule_5186_ = lean_ctor_get(v___x_5185_, 0);
lean_inc(v_mainModule_5186_);
lean_dec_ref(v___x_5185_);
v___x_5187_ = l_Lean_Meta_LazyDiscrTree_Cache_empty(v_ngen_5180_);
v___x_5188_ = lean_st_mk_ref(v___x_5187_);
v___x_5189_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1);
v___x_5190_ = 1;
v___x_5191_ = l_Lean_Environment_getLocalConstantInfos(v_env_5181_, v___x_5190_);
v_sz_5192_ = lean_array_size(v___x_5191_);
v___x_5193_ = ((size_t)0ULL);
v___x_5194_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg(v_cctx_5179_, v_env_5181_, v_mainModule_5186_, v_d_5182_, v___x_5188_, v_act_5183_, v___x_5191_, v_sz_5192_, v___x_5193_, v___x_5189_);
lean_dec_ref(v___x_5191_);
lean_dec(v___x_5188_);
return v___x_5194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg___boxed(lean_object* v_cctx_5195_, lean_object* v_ngen_5196_, lean_object* v_env_5197_, lean_object* v_d_5198_, lean_object* v_act_5199_, lean_object* v_a_5200_){
_start:
{
lean_object* v_res_5201_; 
v_res_5201_ = l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg(v_cctx_5195_, v_ngen_5196_, v_env_5197_, v_d_5198_, v_act_5199_);
lean_dec(v_d_5198_);
return v_res_5201_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree(lean_object* v_00_u03b1_5202_, lean_object* v_cctx_5203_, lean_object* v_ngen_5204_, lean_object* v_env_5205_, lean_object* v_d_5206_, lean_object* v_act_5207_){
_start:
{
lean_object* v___x_5209_; 
v___x_5209_ = l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg(v_cctx_5203_, v_ngen_5204_, v_env_5205_, v_d_5206_, v_act_5207_);
return v___x_5209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___boxed(lean_object* v_00_u03b1_5210_, lean_object* v_cctx_5211_, lean_object* v_ngen_5212_, lean_object* v_env_5213_, lean_object* v_d_5214_, lean_object* v_act_5215_, lean_object* v_a_5216_){
_start:
{
lean_object* v_res_5217_; 
v_res_5217_ = l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree(v_00_u03b1_5210_, v_cctx_5211_, v_ngen_5212_, v_env_5213_, v_d_5214_, v_act_5215_);
lean_dec(v_d_5214_);
return v_res_5217_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0(lean_object* v_00_u03b1_5218_, lean_object* v_cctx_5219_, lean_object* v_env_5220_, lean_object* v_modName_5221_, lean_object* v_d_5222_, lean_object* v_val_5223_, lean_object* v_act_5224_, lean_object* v_as_5225_, size_t v_sz_5226_, size_t v_i_5227_, lean_object* v_b_5228_){
_start:
{
lean_object* v___x_5230_; 
v___x_5230_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg(v_cctx_5219_, v_env_5220_, v_modName_5221_, v_d_5222_, v_val_5223_, v_act_5224_, v_as_5225_, v_sz_5226_, v_i_5227_, v_b_5228_);
return v___x_5230_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___boxed(lean_object* v_00_u03b1_5231_, lean_object* v_cctx_5232_, lean_object* v_env_5233_, lean_object* v_modName_5234_, lean_object* v_d_5235_, lean_object* v_val_5236_, lean_object* v_act_5237_, lean_object* v_as_5238_, lean_object* v_sz_5239_, lean_object* v_i_5240_, lean_object* v_b_5241_, lean_object* v___y_5242_){
_start:
{
size_t v_sz_boxed_5243_; size_t v_i_boxed_5244_; lean_object* v_res_5245_; 
v_sz_boxed_5243_ = lean_unbox_usize(v_sz_5239_);
lean_dec(v_sz_5239_);
v_i_boxed_5244_ = lean_unbox_usize(v_i_5240_);
lean_dec(v_i_5240_);
v_res_5245_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0(v_00_u03b1_5231_, v_cctx_5232_, v_env_5233_, v_modName_5234_, v_d_5235_, v_val_5236_, v_act_5237_, v_as_5238_, v_sz_boxed_5243_, v_i_boxed_5244_, v_b_5241_);
lean_dec_ref(v_as_5238_);
lean_dec(v_val_5236_);
lean_dec(v_d_5235_);
return v_res_5245_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(lean_object* v_x_5246_, lean_object* v_x_5247_, lean_object* v___y_5248_, lean_object* v___y_5249_, lean_object* v___y_5250_, lean_object* v___y_5251_){
_start:
{
if (lean_obj_tag(v_x_5247_) == 0)
{
lean_object* v___x_5253_; 
v___x_5253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5253_, 0, v_x_5246_);
return v___x_5253_;
}
else
{
lean_object* v_head_5254_; lean_object* v_tail_5255_; lean_object* v___x_5256_; 
v_head_5254_ = lean_ctor_get(v_x_5247_, 0);
lean_inc(v_head_5254_);
v_tail_5255_ = lean_ctor_get(v_x_5247_, 1);
lean_inc(v_tail_5255_);
lean_dec_ref_known(v_x_5247_, 2);
v___x_5256_ = l_Lean_Meta_LazyDiscrTree_dropKey___redArg(v_x_5246_, v_head_5254_, v___y_5248_, v___y_5249_, v___y_5250_, v___y_5251_);
if (lean_obj_tag(v___x_5256_) == 0)
{
lean_object* v_a_5257_; 
v_a_5257_ = lean_ctor_get(v___x_5256_, 0);
lean_inc(v_a_5257_);
lean_dec_ref_known(v___x_5256_, 1);
v_x_5246_ = v_a_5257_;
v_x_5247_ = v_tail_5255_;
goto _start;
}
else
{
lean_dec(v_tail_5255_);
return v___x_5256_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg___boxed(lean_object* v_x_5259_, lean_object* v_x_5260_, lean_object* v___y_5261_, lean_object* v___y_5262_, lean_object* v___y_5263_, lean_object* v___y_5264_, lean_object* v___y_5265_){
_start:
{
lean_object* v_res_5266_; 
v_res_5266_ = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v_x_5259_, v_x_5260_, v___y_5261_, v___y_5262_, v___y_5263_, v___y_5264_);
lean_dec(v___y_5264_);
lean_dec_ref(v___y_5263_);
lean_dec(v___y_5262_);
lean_dec_ref(v___y_5261_);
return v_res_5266_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeys___redArg(lean_object* v_t_5267_, lean_object* v_keys_5268_, lean_object* v_a_5269_, lean_object* v_a_5270_, lean_object* v_a_5271_, lean_object* v_a_5272_){
_start:
{
lean_object* v___x_5274_; 
v___x_5274_ = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v_t_5267_, v_keys_5268_, v_a_5269_, v_a_5270_, v_a_5271_, v_a_5272_);
return v___x_5274_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeys___redArg___boxed(lean_object* v_t_5275_, lean_object* v_keys_5276_, lean_object* v_a_5277_, lean_object* v_a_5278_, lean_object* v_a_5279_, lean_object* v_a_5280_, lean_object* v_a_5281_){
_start:
{
lean_object* v_res_5282_; 
v_res_5282_ = l_Lean_Meta_LazyDiscrTree_dropKeys___redArg(v_t_5275_, v_keys_5276_, v_a_5277_, v_a_5278_, v_a_5279_, v_a_5280_);
lean_dec(v_a_5280_);
lean_dec_ref(v_a_5279_);
lean_dec(v_a_5278_);
lean_dec_ref(v_a_5277_);
return v_res_5282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeys(lean_object* v_00_u03b1_5283_, lean_object* v_t_5284_, lean_object* v_keys_5285_, lean_object* v_a_5286_, lean_object* v_a_5287_, lean_object* v_a_5288_, lean_object* v_a_5289_){
_start:
{
lean_object* v___x_5291_; 
v___x_5291_ = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v_t_5284_, v_keys_5285_, v_a_5286_, v_a_5287_, v_a_5288_, v_a_5289_);
return v___x_5291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeys___boxed(lean_object* v_00_u03b1_5292_, lean_object* v_t_5293_, lean_object* v_keys_5294_, lean_object* v_a_5295_, lean_object* v_a_5296_, lean_object* v_a_5297_, lean_object* v_a_5298_, lean_object* v_a_5299_){
_start:
{
lean_object* v_res_5300_; 
v_res_5300_ = l_Lean_Meta_LazyDiscrTree_dropKeys(v_00_u03b1_5292_, v_t_5293_, v_keys_5294_, v_a_5295_, v_a_5296_, v_a_5297_, v_a_5298_);
lean_dec(v_a_5298_);
lean_dec_ref(v_a_5297_);
lean_dec(v_a_5296_);
lean_dec_ref(v_a_5295_);
return v_res_5300_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0(lean_object* v_00_u03b1_5301_, lean_object* v_x_5302_, lean_object* v_x_5303_, lean_object* v___y_5304_, lean_object* v___y_5305_, lean_object* v___y_5306_, lean_object* v___y_5307_){
_start:
{
lean_object* v___x_5309_; 
v___x_5309_ = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v_x_5302_, v_x_5303_, v___y_5304_, v___y_5305_, v___y_5306_, v___y_5307_);
return v___x_5309_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___boxed(lean_object* v_00_u03b1_5310_, lean_object* v_x_5311_, lean_object* v_x_5312_, lean_object* v___y_5313_, lean_object* v___y_5314_, lean_object* v___y_5315_, lean_object* v___y_5316_, lean_object* v___y_5317_){
_start:
{
lean_object* v_res_5318_; 
v_res_5318_ = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0(v_00_u03b1_5310_, v_x_5311_, v_x_5312_, v___y_5313_, v___y_5314_, v___y_5315_, v___y_5316_);
lean_dec(v___y_5316_);
lean_dec_ref(v___y_5315_);
lean_dec(v___y_5314_);
lean_dec_ref(v___y_5313_);
return v_res_5318_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg(lean_object* v_as_5319_, size_t v_sz_5320_, size_t v_i_5321_, lean_object* v_b_5322_, lean_object* v___y_5323_, lean_object* v___y_5324_, lean_object* v___y_5325_, lean_object* v___y_5326_, lean_object* v___y_5327_){
_start:
{
uint8_t v___x_5329_; 
v___x_5329_ = lean_usize_dec_lt(v_i_5321_, v_sz_5320_);
if (v___x_5329_ == 0)
{
lean_object* v___x_5330_; 
v___x_5330_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5330_, 0, v_b_5322_);
return v___x_5330_;
}
else
{
lean_object* v_a_5331_; lean_object* v___x_5332_; 
v_a_5331_ = lean_array_uget_borrowed(v_as_5319_, v_i_5321_);
v___x_5332_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg(v_a_5331_, v_b_5322_, v___y_5323_, v___y_5324_, v___y_5325_, v___y_5326_, v___y_5327_);
if (lean_obj_tag(v___x_5332_) == 0)
{
lean_object* v_a_5333_; lean_object* v___x_5335_; uint8_t v_isShared_5336_; uint8_t v_isSharedCheck_5345_; 
v_a_5333_ = lean_ctor_get(v___x_5332_, 0);
v_isSharedCheck_5345_ = !lean_is_exclusive(v___x_5332_);
if (v_isSharedCheck_5345_ == 0)
{
v___x_5335_ = v___x_5332_;
v_isShared_5336_ = v_isSharedCheck_5345_;
goto v_resetjp_5334_;
}
else
{
lean_inc(v_a_5333_);
lean_dec(v___x_5332_);
v___x_5335_ = lean_box(0);
v_isShared_5336_ = v_isSharedCheck_5345_;
goto v_resetjp_5334_;
}
v_resetjp_5334_:
{
if (lean_obj_tag(v_a_5333_) == 0)
{
lean_object* v_a_5337_; lean_object* v___x_5339_; 
v_a_5337_ = lean_ctor_get(v_a_5333_, 0);
lean_inc(v_a_5337_);
lean_dec_ref_known(v_a_5333_, 1);
if (v_isShared_5336_ == 0)
{
lean_ctor_set(v___x_5335_, 0, v_a_5337_);
v___x_5339_ = v___x_5335_;
goto v_reusejp_5338_;
}
else
{
lean_object* v_reuseFailAlloc_5340_; 
v_reuseFailAlloc_5340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5340_, 0, v_a_5337_);
v___x_5339_ = v_reuseFailAlloc_5340_;
goto v_reusejp_5338_;
}
v_reusejp_5338_:
{
return v___x_5339_;
}
}
else
{
lean_object* v_a_5341_; size_t v___x_5342_; size_t v___x_5343_; 
lean_del_object(v___x_5335_);
v_a_5341_ = lean_ctor_get(v_a_5333_, 0);
lean_inc(v_a_5341_);
lean_dec_ref_known(v_a_5333_, 1);
v___x_5342_ = ((size_t)1ULL);
v___x_5343_ = lean_usize_add(v_i_5321_, v___x_5342_);
v_i_5321_ = v___x_5343_;
v_b_5322_ = v_a_5341_;
goto _start;
}
}
}
else
{
lean_object* v_a_5346_; lean_object* v___x_5348_; uint8_t v_isShared_5349_; uint8_t v_isSharedCheck_5353_; 
v_a_5346_ = lean_ctor_get(v___x_5332_, 0);
v_isSharedCheck_5353_ = !lean_is_exclusive(v___x_5332_);
if (v_isSharedCheck_5353_ == 0)
{
v___x_5348_ = v___x_5332_;
v_isShared_5349_ = v_isSharedCheck_5353_;
goto v_resetjp_5347_;
}
else
{
lean_inc(v_a_5346_);
lean_dec(v___x_5332_);
v___x_5348_ = lean_box(0);
v_isShared_5349_ = v_isSharedCheck_5353_;
goto v_resetjp_5347_;
}
v_resetjp_5347_:
{
lean_object* v___x_5351_; 
if (v_isShared_5349_ == 0)
{
v___x_5351_ = v___x_5348_;
goto v_reusejp_5350_;
}
else
{
lean_object* v_reuseFailAlloc_5352_; 
v_reuseFailAlloc_5352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5352_, 0, v_a_5346_);
v___x_5351_ = v_reuseFailAlloc_5352_;
goto v_reusejp_5350_;
}
v_reusejp_5350_:
{
return v___x_5351_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(lean_object* v_next_5354_, lean_object* v_a_5355_, lean_object* v_a_5356_, lean_object* v_a_5357_, lean_object* v_a_5358_, lean_object* v_a_5359_){
_start:
{
lean_object* v___x_5361_; uint8_t v___x_5362_; 
v___x_5361_ = lean_unsigned_to_nat(0u);
v___x_5362_ = lean_nat_dec_eq(v_next_5354_, v___x_5361_);
if (v___x_5362_ == 0)
{
lean_object* v___x_5363_; 
v___x_5363_ = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_next_5354_, v_a_5355_, v_a_5356_, v_a_5357_, v_a_5358_, v_a_5359_);
if (lean_obj_tag(v___x_5363_) == 0)
{
lean_object* v_a_5364_; lean_object* v_snd_5365_; lean_object* v_fst_5366_; lean_object* v_fst_5367_; lean_object* v_snd_5368_; lean_object* v___x_5369_; 
v_a_5364_ = lean_ctor_get(v___x_5363_, 0);
lean_inc(v_a_5364_);
lean_dec_ref_known(v___x_5363_, 1);
v_snd_5365_ = lean_ctor_get(v_a_5364_, 1);
lean_inc(v_snd_5365_);
v_fst_5366_ = lean_ctor_get(v_a_5364_, 0);
lean_inc(v_fst_5366_);
lean_dec(v_a_5364_);
v_fst_5367_ = lean_ctor_get(v_snd_5365_, 0);
lean_inc(v_fst_5367_);
v_snd_5368_ = lean_ctor_get(v_snd_5365_, 1);
lean_inc(v_snd_5368_);
lean_dec(v_snd_5365_);
v___x_5369_ = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(v_fst_5367_, v_a_5355_, v_a_5356_, v_a_5357_, v_a_5358_, v_a_5359_);
if (lean_obj_tag(v___x_5369_) == 0)
{
lean_object* v_a_5370_; lean_object* v_buckets_5371_; lean_object* v___x_5372_; size_t v_sz_5373_; size_t v___x_5374_; lean_object* v___x_5375_; 
v_a_5370_ = lean_ctor_get(v___x_5369_, 0);
lean_inc(v_a_5370_);
lean_dec_ref_known(v___x_5369_, 1);
v_buckets_5371_ = lean_ctor_get(v_snd_5368_, 1);
v___x_5372_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v_sz_5373_ = lean_array_size(v_buckets_5371_);
v___x_5374_ = ((size_t)0ULL);
v___x_5375_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg(v_buckets_5371_, v_sz_5373_, v___x_5374_, v___x_5372_, v_a_5355_, v_a_5356_, v_a_5357_, v_a_5358_, v_a_5359_);
if (lean_obj_tag(v___x_5375_) == 0)
{
lean_object* v_a_5376_; lean_object* v___x_5378_; uint8_t v_isShared_5379_; uint8_t v_isSharedCheck_5389_; 
v_a_5376_ = lean_ctor_get(v___x_5375_, 0);
v_isSharedCheck_5389_ = !lean_is_exclusive(v___x_5375_);
if (v_isSharedCheck_5389_ == 0)
{
v___x_5378_ = v___x_5375_;
v_isShared_5379_ = v_isSharedCheck_5389_;
goto v_resetjp_5377_;
}
else
{
lean_inc(v_a_5376_);
lean_dec(v___x_5375_);
v___x_5378_ = lean_box(0);
v_isShared_5379_ = v_isSharedCheck_5389_;
goto v_resetjp_5377_;
}
v_resetjp_5377_:
{
lean_object* v___x_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; lean_object* v___x_5387_; 
v___x_5380_ = lean_st_ref_take(v_a_5355_);
v___x_5381_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5381_, 0, v___x_5372_);
lean_ctor_set(v___x_5381_, 1, v_fst_5367_);
lean_ctor_set(v___x_5381_, 2, v_snd_5368_);
lean_ctor_set(v___x_5381_, 3, v___x_5372_);
v___x_5382_ = lean_array_set(v___x_5380_, v_next_5354_, v___x_5381_);
v___x_5383_ = lean_st_ref_put(v_a_5355_, v___x_5382_);
v___x_5384_ = l_Array_append___redArg(v_fst_5366_, v_a_5370_);
lean_dec(v_a_5370_);
v___x_5385_ = l_Array_append___redArg(v___x_5384_, v_a_5376_);
lean_dec(v_a_5376_);
if (v_isShared_5379_ == 0)
{
lean_ctor_set(v___x_5378_, 0, v___x_5385_);
v___x_5387_ = v___x_5378_;
goto v_reusejp_5386_;
}
else
{
lean_object* v_reuseFailAlloc_5388_; 
v_reuseFailAlloc_5388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5388_, 0, v___x_5385_);
v___x_5387_ = v_reuseFailAlloc_5388_;
goto v_reusejp_5386_;
}
v_reusejp_5386_:
{
return v___x_5387_;
}
}
}
else
{
lean_dec(v_a_5370_);
lean_dec(v_snd_5368_);
lean_dec(v_fst_5367_);
lean_dec(v_fst_5366_);
return v___x_5375_;
}
}
else
{
lean_dec(v_snd_5368_);
lean_dec(v_fst_5367_);
lean_dec(v_fst_5366_);
return v___x_5369_;
}
}
else
{
lean_object* v_a_5390_; lean_object* v___x_5392_; uint8_t v_isShared_5393_; uint8_t v_isSharedCheck_5397_; 
v_a_5390_ = lean_ctor_get(v___x_5363_, 0);
v_isSharedCheck_5397_ = !lean_is_exclusive(v___x_5363_);
if (v_isSharedCheck_5397_ == 0)
{
v___x_5392_ = v___x_5363_;
v_isShared_5393_ = v_isSharedCheck_5397_;
goto v_resetjp_5391_;
}
else
{
lean_inc(v_a_5390_);
lean_dec(v___x_5363_);
v___x_5392_ = lean_box(0);
v_isShared_5393_ = v_isSharedCheck_5397_;
goto v_resetjp_5391_;
}
v_resetjp_5391_:
{
lean_object* v___x_5395_; 
if (v_isShared_5393_ == 0)
{
v___x_5395_ = v___x_5392_;
goto v_reusejp_5394_;
}
else
{
lean_object* v_reuseFailAlloc_5396_; 
v_reuseFailAlloc_5396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5396_, 0, v_a_5390_);
v___x_5395_ = v_reuseFailAlloc_5396_;
goto v_reusejp_5394_;
}
v_reusejp_5394_:
{
return v___x_5395_;
}
}
}
}
else
{
lean_object* v___x_5398_; lean_object* v___x_5399_; 
v___x_5398_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_5399_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5399_, 0, v___x_5398_);
return v___x_5399_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg(lean_object* v_a_5400_, lean_object* v_a_5401_, lean_object* v___y_5402_, lean_object* v___y_5403_, lean_object* v___y_5404_, lean_object* v___y_5405_, lean_object* v___y_5406_){
_start:
{
if (lean_obj_tag(v_a_5400_) == 0)
{
lean_object* v___x_5408_; lean_object* v___x_5409_; 
v___x_5408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5408_, 0, v_a_5401_);
v___x_5409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5409_, 0, v___x_5408_);
return v___x_5409_;
}
else
{
lean_object* v_value_5410_; lean_object* v_tail_5411_; lean_object* v___x_5412_; 
v_value_5410_ = lean_ctor_get(v_a_5400_, 1);
v_tail_5411_ = lean_ctor_get(v_a_5400_, 2);
v___x_5412_ = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(v_value_5410_, v___y_5402_, v___y_5403_, v___y_5404_, v___y_5405_, v___y_5406_);
if (lean_obj_tag(v___x_5412_) == 0)
{
lean_object* v_a_5413_; lean_object* v___x_5414_; 
v_a_5413_ = lean_ctor_get(v___x_5412_, 0);
lean_inc(v_a_5413_);
lean_dec_ref_known(v___x_5412_, 1);
v___x_5414_ = l_Array_append___redArg(v_a_5401_, v_a_5413_);
lean_dec(v_a_5413_);
v_a_5400_ = v_tail_5411_;
v_a_5401_ = v___x_5414_;
goto _start;
}
else
{
lean_object* v_a_5416_; lean_object* v___x_5418_; uint8_t v_isShared_5419_; uint8_t v_isSharedCheck_5423_; 
lean_dec_ref(v_a_5401_);
v_a_5416_ = lean_ctor_get(v___x_5412_, 0);
v_isSharedCheck_5423_ = !lean_is_exclusive(v___x_5412_);
if (v_isSharedCheck_5423_ == 0)
{
v___x_5418_ = v___x_5412_;
v_isShared_5419_ = v_isSharedCheck_5423_;
goto v_resetjp_5417_;
}
else
{
lean_inc(v_a_5416_);
lean_dec(v___x_5412_);
v___x_5418_ = lean_box(0);
v_isShared_5419_ = v_isSharedCheck_5423_;
goto v_resetjp_5417_;
}
v_resetjp_5417_:
{
lean_object* v___x_5421_; 
if (v_isShared_5419_ == 0)
{
v___x_5421_ = v___x_5418_;
goto v_reusejp_5420_;
}
else
{
lean_object* v_reuseFailAlloc_5422_; 
v_reuseFailAlloc_5422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5422_, 0, v_a_5416_);
v___x_5421_ = v_reuseFailAlloc_5422_;
goto v_reusejp_5420_;
}
v_reusejp_5420_:
{
return v___x_5421_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg___boxed(lean_object* v_a_5424_, lean_object* v_a_5425_, lean_object* v___y_5426_, lean_object* v___y_5427_, lean_object* v___y_5428_, lean_object* v___y_5429_, lean_object* v___y_5430_, lean_object* v___y_5431_){
_start:
{
lean_object* v_res_5432_; 
v_res_5432_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg(v_a_5424_, v_a_5425_, v___y_5426_, v___y_5427_, v___y_5428_, v___y_5429_, v___y_5430_);
lean_dec(v___y_5430_);
lean_dec_ref(v___y_5429_);
lean_dec(v___y_5428_);
lean_dec_ref(v___y_5427_);
lean_dec(v___y_5426_);
lean_dec(v_a_5424_);
return v_res_5432_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg___boxed(lean_object* v_as_5433_, lean_object* v_sz_5434_, lean_object* v_i_5435_, lean_object* v_b_5436_, lean_object* v___y_5437_, lean_object* v___y_5438_, lean_object* v___y_5439_, lean_object* v___y_5440_, lean_object* v___y_5441_, lean_object* v___y_5442_){
_start:
{
size_t v_sz_boxed_5443_; size_t v_i_boxed_5444_; lean_object* v_res_5445_; 
v_sz_boxed_5443_ = lean_unbox_usize(v_sz_5434_);
lean_dec(v_sz_5434_);
v_i_boxed_5444_ = lean_unbox_usize(v_i_5435_);
lean_dec(v_i_5435_);
v_res_5445_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg(v_as_5433_, v_sz_boxed_5443_, v_i_boxed_5444_, v_b_5436_, v___y_5437_, v___y_5438_, v___y_5439_, v___y_5440_, v___y_5441_);
lean_dec(v___y_5441_);
lean_dec_ref(v___y_5440_);
lean_dec(v___y_5439_);
lean_dec_ref(v___y_5438_);
lean_dec(v___y_5437_);
lean_dec_ref(v_as_5433_);
return v_res_5445_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg___boxed(lean_object* v_next_5446_, lean_object* v_a_5447_, lean_object* v_a_5448_, lean_object* v_a_5449_, lean_object* v_a_5450_, lean_object* v_a_5451_, lean_object* v_a_5452_){
_start:
{
lean_object* v_res_5453_; 
v_res_5453_ = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(v_next_5446_, v_a_5447_, v_a_5448_, v_a_5449_, v_a_5450_, v_a_5451_);
lean_dec(v_a_5451_);
lean_dec_ref(v_a_5450_);
lean_dec(v_a_5449_);
lean_dec_ref(v_a_5448_);
lean_dec(v_a_5447_);
lean_dec(v_next_5446_);
return v_res_5453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_collectSubtreeAux(lean_object* v_00_u03b1_5454_, lean_object* v_next_5455_, lean_object* v_a_5456_, lean_object* v_a_5457_, lean_object* v_a_5458_, lean_object* v_a_5459_, lean_object* v_a_5460_){
_start:
{
lean_object* v___x_5462_; 
v___x_5462_ = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(v_next_5455_, v_a_5456_, v_a_5457_, v_a_5458_, v_a_5459_, v_a_5460_);
return v___x_5462_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___boxed(lean_object* v_00_u03b1_5463_, lean_object* v_next_5464_, lean_object* v_a_5465_, lean_object* v_a_5466_, lean_object* v_a_5467_, lean_object* v_a_5468_, lean_object* v_a_5469_, lean_object* v_a_5470_){
_start:
{
lean_object* v_res_5471_; 
v_res_5471_ = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux(v_00_u03b1_5463_, v_next_5464_, v_a_5465_, v_a_5466_, v_a_5467_, v_a_5468_, v_a_5469_);
lean_dec(v_a_5469_);
lean_dec_ref(v_a_5468_);
lean_dec(v_a_5467_);
lean_dec_ref(v_a_5466_);
lean_dec(v_a_5465_);
lean_dec(v_next_5464_);
return v_res_5471_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0(lean_object* v_00_u03b1_5472_, lean_object* v_a_5473_, lean_object* v_a_5474_, lean_object* v___y_5475_, lean_object* v___y_5476_, lean_object* v___y_5477_, lean_object* v___y_5478_, lean_object* v___y_5479_){
_start:
{
lean_object* v___x_5481_; 
v___x_5481_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg(v_a_5473_, v_a_5474_, v___y_5475_, v___y_5476_, v___y_5477_, v___y_5478_, v___y_5479_);
return v___x_5481_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___boxed(lean_object* v_00_u03b1_5482_, lean_object* v_a_5483_, lean_object* v_a_5484_, lean_object* v___y_5485_, lean_object* v___y_5486_, lean_object* v___y_5487_, lean_object* v___y_5488_, lean_object* v___y_5489_, lean_object* v___y_5490_){
_start:
{
lean_object* v_res_5491_; 
v_res_5491_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0(v_00_u03b1_5482_, v_a_5483_, v_a_5484_, v___y_5485_, v___y_5486_, v___y_5487_, v___y_5488_, v___y_5489_);
lean_dec(v___y_5489_);
lean_dec_ref(v___y_5488_);
lean_dec(v___y_5487_);
lean_dec_ref(v___y_5486_);
lean_dec(v___y_5485_);
lean_dec(v_a_5483_);
return v_res_5491_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1(lean_object* v_00_u03b1_5492_, lean_object* v_as_5493_, size_t v_sz_5494_, size_t v_i_5495_, lean_object* v_b_5496_, lean_object* v___y_5497_, lean_object* v___y_5498_, lean_object* v___y_5499_, lean_object* v___y_5500_, lean_object* v___y_5501_){
_start:
{
lean_object* v___x_5503_; 
v___x_5503_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg(v_as_5493_, v_sz_5494_, v_i_5495_, v_b_5496_, v___y_5497_, v___y_5498_, v___y_5499_, v___y_5500_, v___y_5501_);
return v___x_5503_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___boxed(lean_object* v_00_u03b1_5504_, lean_object* v_as_5505_, lean_object* v_sz_5506_, lean_object* v_i_5507_, lean_object* v_b_5508_, lean_object* v___y_5509_, lean_object* v___y_5510_, lean_object* v___y_5511_, lean_object* v___y_5512_, lean_object* v___y_5513_, lean_object* v___y_5514_){
_start:
{
size_t v_sz_boxed_5515_; size_t v_i_boxed_5516_; lean_object* v_res_5517_; 
v_sz_boxed_5515_ = lean_unbox_usize(v_sz_5506_);
lean_dec(v_sz_5506_);
v_i_boxed_5516_ = lean_unbox_usize(v_i_5507_);
lean_dec(v_i_5507_);
v_res_5517_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1(v_00_u03b1_5504_, v_as_5505_, v_sz_boxed_5515_, v_i_boxed_5516_, v_b_5508_, v___y_5509_, v___y_5510_, v___y_5511_, v___y_5512_, v___y_5513_);
lean_dec(v___y_5513_);
lean_dec_ref(v___y_5512_);
lean_dec(v___y_5511_);
lean_dec_ref(v___y_5510_);
lean_dec(v___y_5509_);
lean_dec_ref(v_as_5505_);
return v_res_5517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeyAux___redArg(lean_object* v_next_5518_, lean_object* v_rest_5519_, lean_object* v_a_5520_, lean_object* v_a_5521_, lean_object* v_a_5522_, lean_object* v_a_5523_, lean_object* v_a_5524_){
_start:
{
lean_object* v___x_5526_; uint8_t v___x_5527_; 
v___x_5526_ = lean_unsigned_to_nat(0u);
v___x_5527_ = lean_nat_dec_eq(v_next_5518_, v___x_5526_);
if (v___x_5527_ == 0)
{
lean_object* v___x_5528_; 
v___x_5528_ = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_next_5518_, v_a_5520_, v_a_5521_, v_a_5522_, v_a_5523_, v_a_5524_);
if (lean_obj_tag(v___x_5528_) == 0)
{
lean_object* v_a_5529_; lean_object* v_snd_5530_; 
v_a_5529_ = lean_ctor_get(v___x_5528_, 0);
lean_inc(v_a_5529_);
lean_dec_ref_known(v___x_5528_, 1);
v_snd_5530_ = lean_ctor_get(v_a_5529_, 1);
lean_inc(v_snd_5530_);
lean_dec(v_a_5529_);
if (lean_obj_tag(v_rest_5519_) == 0)
{
lean_object* v___x_5531_; 
lean_dec(v_snd_5530_);
v___x_5531_ = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(v_next_5518_, v_a_5520_, v_a_5521_, v_a_5522_, v_a_5523_, v_a_5524_);
lean_dec(v_next_5518_);
return v___x_5531_;
}
else
{
lean_object* v_fst_5532_; lean_object* v_snd_5533_; lean_object* v_head_5534_; lean_object* v_tail_5535_; lean_object* v___x_5536_; uint8_t v___x_5537_; 
lean_dec(v_next_5518_);
v_fst_5532_ = lean_ctor_get(v_snd_5530_, 0);
lean_inc(v_fst_5532_);
v_snd_5533_ = lean_ctor_get(v_snd_5530_, 1);
lean_inc(v_snd_5533_);
lean_dec(v_snd_5530_);
v_head_5534_ = lean_ctor_get(v_rest_5519_, 0);
v_tail_5535_ = lean_ctor_get(v_rest_5519_, 1);
v___x_5536_ = lean_box(3);
v___x_5537_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_head_5534_, v___x_5536_);
if (v___x_5537_ == 0)
{
lean_object* v___x_5538_; 
lean_dec(v_fst_5532_);
v___x_5538_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_snd_5533_, v_head_5534_, v___x_5526_);
lean_dec(v_snd_5533_);
v_next_5518_ = v___x_5538_;
v_rest_5519_ = v_tail_5535_;
goto _start;
}
else
{
lean_dec(v_snd_5533_);
v_next_5518_ = v_fst_5532_;
v_rest_5519_ = v_tail_5535_;
goto _start;
}
}
}
else
{
lean_object* v_a_5541_; lean_object* v___x_5543_; uint8_t v_isShared_5544_; uint8_t v_isSharedCheck_5548_; 
lean_dec(v_next_5518_);
v_a_5541_ = lean_ctor_get(v___x_5528_, 0);
v_isSharedCheck_5548_ = !lean_is_exclusive(v___x_5528_);
if (v_isSharedCheck_5548_ == 0)
{
v___x_5543_ = v___x_5528_;
v_isShared_5544_ = v_isSharedCheck_5548_;
goto v_resetjp_5542_;
}
else
{
lean_inc(v_a_5541_);
lean_dec(v___x_5528_);
v___x_5543_ = lean_box(0);
v_isShared_5544_ = v_isSharedCheck_5548_;
goto v_resetjp_5542_;
}
v_resetjp_5542_:
{
lean_object* v___x_5546_; 
if (v_isShared_5544_ == 0)
{
v___x_5546_ = v___x_5543_;
goto v_reusejp_5545_;
}
else
{
lean_object* v_reuseFailAlloc_5547_; 
v_reuseFailAlloc_5547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5547_, 0, v_a_5541_);
v___x_5546_ = v_reuseFailAlloc_5547_;
goto v_reusejp_5545_;
}
v_reusejp_5545_:
{
return v___x_5546_;
}
}
}
}
else
{
lean_object* v___x_5549_; lean_object* v___x_5550_; 
lean_dec(v_next_5518_);
v___x_5549_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_5550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5550_, 0, v___x_5549_);
return v___x_5550_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeyAux___redArg___boxed(lean_object* v_next_5551_, lean_object* v_rest_5552_, lean_object* v_a_5553_, lean_object* v_a_5554_, lean_object* v_a_5555_, lean_object* v_a_5556_, lean_object* v_a_5557_, lean_object* v_a_5558_){
_start:
{
lean_object* v_res_5559_; 
v_res_5559_ = l_Lean_Meta_LazyDiscrTree_extractKeyAux___redArg(v_next_5551_, v_rest_5552_, v_a_5553_, v_a_5554_, v_a_5555_, v_a_5556_, v_a_5557_);
lean_dec(v_a_5557_);
lean_dec_ref(v_a_5556_);
lean_dec(v_a_5555_);
lean_dec_ref(v_a_5554_);
lean_dec(v_a_5553_);
lean_dec(v_rest_5552_);
return v_res_5559_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeyAux(lean_object* v_00_u03b1_5560_, lean_object* v_next_5561_, lean_object* v_rest_5562_, lean_object* v_a_5563_, lean_object* v_a_5564_, lean_object* v_a_5565_, lean_object* v_a_5566_, lean_object* v_a_5567_){
_start:
{
lean_object* v___x_5569_; 
v___x_5569_ = l_Lean_Meta_LazyDiscrTree_extractKeyAux___redArg(v_next_5561_, v_rest_5562_, v_a_5563_, v_a_5564_, v_a_5565_, v_a_5566_, v_a_5567_);
return v___x_5569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeyAux___boxed(lean_object* v_00_u03b1_5570_, lean_object* v_next_5571_, lean_object* v_rest_5572_, lean_object* v_a_5573_, lean_object* v_a_5574_, lean_object* v_a_5575_, lean_object* v_a_5576_, lean_object* v_a_5577_, lean_object* v_a_5578_){
_start:
{
lean_object* v_res_5579_; 
v_res_5579_ = l_Lean_Meta_LazyDiscrTree_extractKeyAux(v_00_u03b1_5570_, v_next_5571_, v_rest_5572_, v_a_5573_, v_a_5574_, v_a_5575_, v_a_5576_, v_a_5577_);
lean_dec(v_a_5577_);
lean_dec_ref(v_a_5576_);
lean_dec(v_a_5575_);
lean_dec_ref(v_a_5574_);
lean_dec(v_a_5573_);
lean_dec(v_rest_5572_);
return v_res_5579_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKey___redArg(lean_object* v_t_5580_, lean_object* v_path_5581_, lean_object* v_a_5582_, lean_object* v_a_5583_, lean_object* v_a_5584_, lean_object* v_a_5585_){
_start:
{
if (lean_obj_tag(v_path_5581_) == 0)
{
lean_object* v___x_5587_; lean_object* v___x_5588_; lean_object* v___x_5589_; 
v___x_5587_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_5588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5588_, 0, v___x_5587_);
lean_ctor_set(v___x_5588_, 1, v_t_5580_);
v___x_5589_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5589_, 0, v___x_5588_);
return v___x_5589_;
}
else
{
lean_object* v_head_5590_; lean_object* v_tail_5591_; lean_object* v_roots_5592_; lean_object* v___x_5593_; lean_object* v_idx_5594_; lean_object* v___x_5595_; lean_object* v___x_5596_; 
v_head_5590_ = lean_ctor_get(v_path_5581_, 0);
lean_inc(v_head_5590_);
v_tail_5591_ = lean_ctor_get(v_path_5581_, 1);
lean_inc(v_tail_5591_);
lean_dec_ref_known(v_path_5581_, 2);
v_roots_5592_ = lean_ctor_get(v_t_5580_, 1);
v___x_5593_ = lean_unsigned_to_nat(0u);
v_idx_5594_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_roots_5592_, v_head_5590_, v___x_5593_);
lean_dec(v_head_5590_);
v___x_5595_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_extractKeyAux___boxed), 9, 3);
lean_closure_set(v___x_5595_, 0, lean_box(0));
lean_closure_set(v___x_5595_, 1, v_idx_5594_);
lean_closure_set(v___x_5595_, 2, v_tail_5591_);
v___x_5596_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_t_5580_, v___x_5595_, v_a_5582_, v_a_5583_, v_a_5584_, v_a_5585_);
return v___x_5596_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKey___redArg___boxed(lean_object* v_t_5597_, lean_object* v_path_5598_, lean_object* v_a_5599_, lean_object* v_a_5600_, lean_object* v_a_5601_, lean_object* v_a_5602_, lean_object* v_a_5603_){
_start:
{
lean_object* v_res_5604_; 
v_res_5604_ = l_Lean_Meta_LazyDiscrTree_extractKey___redArg(v_t_5597_, v_path_5598_, v_a_5599_, v_a_5600_, v_a_5601_, v_a_5602_);
lean_dec(v_a_5602_);
lean_dec_ref(v_a_5601_);
lean_dec(v_a_5600_);
lean_dec_ref(v_a_5599_);
return v_res_5604_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKey(lean_object* v_00_u03b1_5605_, lean_object* v_t_5606_, lean_object* v_path_5607_, lean_object* v_a_5608_, lean_object* v_a_5609_, lean_object* v_a_5610_, lean_object* v_a_5611_){
_start:
{
lean_object* v___x_5613_; 
v___x_5613_ = l_Lean_Meta_LazyDiscrTree_extractKey___redArg(v_t_5606_, v_path_5607_, v_a_5608_, v_a_5609_, v_a_5610_, v_a_5611_);
return v___x_5613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKey___boxed(lean_object* v_00_u03b1_5614_, lean_object* v_t_5615_, lean_object* v_path_5616_, lean_object* v_a_5617_, lean_object* v_a_5618_, lean_object* v_a_5619_, lean_object* v_a_5620_, lean_object* v_a_5621_){
_start:
{
lean_object* v_res_5622_; 
v_res_5622_ = l_Lean_Meta_LazyDiscrTree_extractKey(v_00_u03b1_5614_, v_t_5615_, v_path_5616_, v_a_5617_, v_a_5618_, v_a_5619_, v_a_5620_);
lean_dec(v_a_5620_);
lean_dec_ref(v_a_5619_);
lean_dec(v_a_5618_);
lean_dec_ref(v_a_5617_);
return v_res_5622_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg(lean_object* v_as_x27_5623_, lean_object* v_b_5624_, lean_object* v___y_5625_, lean_object* v___y_5626_, lean_object* v___y_5627_, lean_object* v___y_5628_){
_start:
{
if (lean_obj_tag(v_as_x27_5623_) == 0)
{
lean_object* v___x_5630_; 
v___x_5630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5630_, 0, v_b_5624_);
return v___x_5630_;
}
else
{
lean_object* v_head_5631_; lean_object* v_tail_5632_; lean_object* v_fst_5633_; lean_object* v_snd_5634_; lean_object* v___x_5635_; 
v_head_5631_ = lean_ctor_get(v_as_x27_5623_, 0);
v_tail_5632_ = lean_ctor_get(v_as_x27_5623_, 1);
v_fst_5633_ = lean_ctor_get(v_b_5624_, 0);
lean_inc(v_fst_5633_);
v_snd_5634_ = lean_ctor_get(v_b_5624_, 1);
lean_inc(v_snd_5634_);
lean_dec_ref(v_b_5624_);
lean_inc(v_head_5631_);
v___x_5635_ = l_Lean_Meta_LazyDiscrTree_extractKey___redArg(v_snd_5634_, v_head_5631_, v___y_5625_, v___y_5626_, v___y_5627_, v___y_5628_);
if (lean_obj_tag(v___x_5635_) == 0)
{
lean_object* v_a_5636_; lean_object* v_fst_5637_; lean_object* v_snd_5638_; lean_object* v___x_5640_; uint8_t v_isShared_5641_; uint8_t v_isSharedCheck_5647_; 
v_a_5636_ = lean_ctor_get(v___x_5635_, 0);
lean_inc(v_a_5636_);
lean_dec_ref_known(v___x_5635_, 1);
v_fst_5637_ = lean_ctor_get(v_a_5636_, 0);
v_snd_5638_ = lean_ctor_get(v_a_5636_, 1);
v_isSharedCheck_5647_ = !lean_is_exclusive(v_a_5636_);
if (v_isSharedCheck_5647_ == 0)
{
v___x_5640_ = v_a_5636_;
v_isShared_5641_ = v_isSharedCheck_5647_;
goto v_resetjp_5639_;
}
else
{
lean_inc(v_snd_5638_);
lean_inc(v_fst_5637_);
lean_dec(v_a_5636_);
v___x_5640_ = lean_box(0);
v_isShared_5641_ = v_isSharedCheck_5647_;
goto v_resetjp_5639_;
}
v_resetjp_5639_:
{
lean_object* v___x_5642_; lean_object* v___x_5644_; 
v___x_5642_ = l_Array_append___redArg(v_fst_5633_, v_fst_5637_);
lean_dec(v_fst_5637_);
if (v_isShared_5641_ == 0)
{
lean_ctor_set(v___x_5640_, 0, v___x_5642_);
v___x_5644_ = v___x_5640_;
goto v_reusejp_5643_;
}
else
{
lean_object* v_reuseFailAlloc_5646_; 
v_reuseFailAlloc_5646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5646_, 0, v___x_5642_);
lean_ctor_set(v_reuseFailAlloc_5646_, 1, v_snd_5638_);
v___x_5644_ = v_reuseFailAlloc_5646_;
goto v_reusejp_5643_;
}
v_reusejp_5643_:
{
v_as_x27_5623_ = v_tail_5632_;
v_b_5624_ = v___x_5644_;
goto _start;
}
}
}
else
{
lean_dec(v_fst_5633_);
return v___x_5635_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg___boxed(lean_object* v_as_x27_5648_, lean_object* v_b_5649_, lean_object* v___y_5650_, lean_object* v___y_5651_, lean_object* v___y_5652_, lean_object* v___y_5653_, lean_object* v___y_5654_){
_start:
{
lean_object* v_res_5655_; 
v_res_5655_ = l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg(v_as_x27_5648_, v_b_5649_, v___y_5650_, v___y_5651_, v___y_5652_, v___y_5653_);
lean_dec(v___y_5653_);
lean_dec_ref(v___y_5652_);
lean_dec(v___y_5651_);
lean_dec_ref(v___y_5650_);
lean_dec(v_as_x27_5648_);
return v_res_5655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(lean_object* v_t_5656_, lean_object* v_keys_5657_, lean_object* v_a_5658_, lean_object* v_a_5659_, lean_object* v_a_5660_, lean_object* v_a_5661_){
_start:
{
lean_object* v_allExtracted_5663_; lean_object* v___x_5664_; lean_object* v___x_5665_; 
v_allExtracted_5663_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_5664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5664_, 0, v_allExtracted_5663_);
lean_ctor_set(v___x_5664_, 1, v_t_5656_);
v___x_5665_ = l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg(v_keys_5657_, v___x_5664_, v_a_5658_, v_a_5659_, v_a_5660_, v_a_5661_);
if (lean_obj_tag(v___x_5665_) == 0)
{
lean_object* v_a_5666_; lean_object* v___x_5668_; uint8_t v_isShared_5669_; uint8_t v_isSharedCheck_5682_; 
v_a_5666_ = lean_ctor_get(v___x_5665_, 0);
v_isSharedCheck_5682_ = !lean_is_exclusive(v___x_5665_);
if (v_isSharedCheck_5682_ == 0)
{
v___x_5668_ = v___x_5665_;
v_isShared_5669_ = v_isSharedCheck_5682_;
goto v_resetjp_5667_;
}
else
{
lean_inc(v_a_5666_);
lean_dec(v___x_5665_);
v___x_5668_ = lean_box(0);
v_isShared_5669_ = v_isSharedCheck_5682_;
goto v_resetjp_5667_;
}
v_resetjp_5667_:
{
lean_object* v_fst_5670_; lean_object* v_snd_5671_; lean_object* v___x_5673_; uint8_t v_isShared_5674_; uint8_t v_isSharedCheck_5681_; 
v_fst_5670_ = lean_ctor_get(v_a_5666_, 0);
v_snd_5671_ = lean_ctor_get(v_a_5666_, 1);
v_isSharedCheck_5681_ = !lean_is_exclusive(v_a_5666_);
if (v_isSharedCheck_5681_ == 0)
{
v___x_5673_ = v_a_5666_;
v_isShared_5674_ = v_isSharedCheck_5681_;
goto v_resetjp_5672_;
}
else
{
lean_inc(v_snd_5671_);
lean_inc(v_fst_5670_);
lean_dec(v_a_5666_);
v___x_5673_ = lean_box(0);
v_isShared_5674_ = v_isSharedCheck_5681_;
goto v_resetjp_5672_;
}
v_resetjp_5672_:
{
lean_object* v___x_5676_; 
if (v_isShared_5674_ == 0)
{
v___x_5676_ = v___x_5673_;
goto v_reusejp_5675_;
}
else
{
lean_object* v_reuseFailAlloc_5680_; 
v_reuseFailAlloc_5680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5680_, 0, v_fst_5670_);
lean_ctor_set(v_reuseFailAlloc_5680_, 1, v_snd_5671_);
v___x_5676_ = v_reuseFailAlloc_5680_;
goto v_reusejp_5675_;
}
v_reusejp_5675_:
{
lean_object* v___x_5678_; 
if (v_isShared_5669_ == 0)
{
lean_ctor_set(v___x_5668_, 0, v___x_5676_);
v___x_5678_ = v___x_5668_;
goto v_reusejp_5677_;
}
else
{
lean_object* v_reuseFailAlloc_5679_; 
v_reuseFailAlloc_5679_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5679_, 0, v___x_5676_);
v___x_5678_ = v_reuseFailAlloc_5679_;
goto v_reusejp_5677_;
}
v_reusejp_5677_:
{
return v___x_5678_;
}
}
}
}
}
else
{
return v___x_5665_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeys___redArg___boxed(lean_object* v_t_5683_, lean_object* v_keys_5684_, lean_object* v_a_5685_, lean_object* v_a_5686_, lean_object* v_a_5687_, lean_object* v_a_5688_, lean_object* v_a_5689_){
_start:
{
lean_object* v_res_5690_; 
v_res_5690_ = l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(v_t_5683_, v_keys_5684_, v_a_5685_, v_a_5686_, v_a_5687_, v_a_5688_);
lean_dec(v_a_5688_);
lean_dec_ref(v_a_5687_);
lean_dec(v_a_5686_);
lean_dec_ref(v_a_5685_);
lean_dec(v_keys_5684_);
return v_res_5690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeys(lean_object* v_00_u03b1_5691_, lean_object* v_t_5692_, lean_object* v_keys_5693_, lean_object* v_a_5694_, lean_object* v_a_5695_, lean_object* v_a_5696_, lean_object* v_a_5697_){
_start:
{
lean_object* v___x_5699_; 
v___x_5699_ = l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(v_t_5692_, v_keys_5693_, v_a_5694_, v_a_5695_, v_a_5696_, v_a_5697_);
return v___x_5699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeys___boxed(lean_object* v_00_u03b1_5700_, lean_object* v_t_5701_, lean_object* v_keys_5702_, lean_object* v_a_5703_, lean_object* v_a_5704_, lean_object* v_a_5705_, lean_object* v_a_5706_, lean_object* v_a_5707_){
_start:
{
lean_object* v_res_5708_; 
v_res_5708_ = l_Lean_Meta_LazyDiscrTree_extractKeys(v_00_u03b1_5700_, v_t_5701_, v_keys_5702_, v_a_5703_, v_a_5704_, v_a_5705_, v_a_5706_);
lean_dec(v_a_5706_);
lean_dec_ref(v_a_5705_);
lean_dec(v_a_5704_);
lean_dec_ref(v_a_5703_);
lean_dec(v_keys_5702_);
return v_res_5708_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0(lean_object* v_00_u03b1_5709_, lean_object* v_as_5710_, lean_object* v_as_x27_5711_, lean_object* v_b_5712_, lean_object* v_a_5713_, lean_object* v___y_5714_, lean_object* v___y_5715_, lean_object* v___y_5716_, lean_object* v___y_5717_){
_start:
{
lean_object* v___x_5719_; 
v___x_5719_ = l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg(v_as_x27_5711_, v_b_5712_, v___y_5714_, v___y_5715_, v___y_5716_, v___y_5717_);
return v___x_5719_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___boxed(lean_object* v_00_u03b1_5720_, lean_object* v_as_5721_, lean_object* v_as_x27_5722_, lean_object* v_b_5723_, lean_object* v_a_5724_, lean_object* v___y_5725_, lean_object* v___y_5726_, lean_object* v___y_5727_, lean_object* v___y_5728_, lean_object* v___y_5729_){
_start:
{
lean_object* v_res_5730_; 
v_res_5730_ = l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0(v_00_u03b1_5720_, v_as_5721_, v_as_x27_5722_, v_b_5723_, v_a_5724_, v___y_5725_, v___y_5726_, v___y_5727_, v___y_5728_);
lean_dec(v___y_5728_);
lean_dec_ref(v___y_5727_);
lean_dec(v___y_5726_);
lean_dec_ref(v___y_5725_);
lean_dec(v_as_x27_5722_);
lean_dec(v_as_5721_);
return v_res_5730_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1(void){
_start:
{
lean_object* v___x_5732_; lean_object* v___x_5733_; 
v___x_5732_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__0));
v___x_5733_ = l_Lean_stringToMessageData(v___x_5732_);
return v___x_5733_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3(void){
_start:
{
lean_object* v___x_5735_; lean_object* v___x_5736_; 
v___x_5735_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__2));
v___x_5736_ = l_Lean_stringToMessageData(v___x_5735_);
return v___x_5736_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5(void){
_start:
{
lean_object* v___x_5738_; lean_object* v___x_5739_; 
v___x_5738_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__4));
v___x_5739_ = l_Lean_stringToMessageData(v___x_5738_);
return v___x_5739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg(lean_object* v_inst_5740_, lean_object* v_inst_5741_, lean_object* v_inst_5742_, lean_object* v_inst_5743_, lean_object* v_f_5744_){
_start:
{
lean_object* v_module_5745_; lean_object* v_const_5746_; lean_object* v_exception_5747_; lean_object* v___x_5748_; lean_object* v___x_5749_; lean_object* v___x_5750_; lean_object* v___x_5751_; lean_object* v___x_5752_; lean_object* v___x_5753_; lean_object* v___x_5754_; lean_object* v___x_5755_; lean_object* v___x_5756_; lean_object* v___x_5757_; lean_object* v___x_5758_; lean_object* v___x_5759_; 
v_module_5745_ = lean_ctor_get(v_f_5744_, 0);
lean_inc(v_module_5745_);
v_const_5746_ = lean_ctor_get(v_f_5744_, 1);
lean_inc(v_const_5746_);
v_exception_5747_ = lean_ctor_get(v_f_5744_, 2);
lean_inc_ref(v_exception_5747_);
lean_dec_ref(v_f_5744_);
v___x_5748_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1);
v___x_5749_ = l_Lean_MessageData_ofName(v_const_5746_);
v___x_5750_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5750_, 0, v___x_5748_);
lean_ctor_set(v___x_5750_, 1, v___x_5749_);
v___x_5751_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3);
v___x_5752_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5752_, 0, v___x_5750_);
lean_ctor_set(v___x_5752_, 1, v___x_5751_);
v___x_5753_ = l_Lean_MessageData_ofName(v_module_5745_);
v___x_5754_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5754_, 0, v___x_5752_);
lean_ctor_set(v___x_5754_, 1, v___x_5753_);
v___x_5755_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5);
v___x_5756_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5756_, 0, v___x_5754_);
lean_ctor_set(v___x_5756_, 1, v___x_5755_);
v___x_5757_ = l_Lean_Exception_toMessageData(v_exception_5747_);
lean_dec_ref(v_exception_5747_);
v___x_5758_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5758_, 0, v___x_5756_);
lean_ctor_set(v___x_5758_, 1, v___x_5757_);
v___x_5759_ = l_Lean_logError___redArg(v_inst_5740_, v_inst_5741_, v_inst_5742_, v_inst_5743_, v___x_5758_);
return v___x_5759_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure(lean_object* v_m_5760_, lean_object* v_inst_5761_, lean_object* v_inst_5762_, lean_object* v_inst_5763_, lean_object* v_inst_5764_, lean_object* v_f_5765_){
_start:
{
lean_object* v___x_5766_; 
v___x_5766_ = l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg(v_inst_5761_, v_inst_5762_, v_inst_5763_, v_inst_5764_, v_f_5765_);
return v___x_5766_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg___lam__0(lean_object* v_tasks_5767_, lean_object* v_toPure_5768_, lean_object* v_t_5769_){
_start:
{
lean_object* v___x_5770_; lean_object* v___x_5771_; 
v___x_5770_ = lean_array_push(v_tasks_5767_, v_t_5769_);
v___x_5771_ = lean_apply_2(v_toPure_5768_, lean_box(0), v___x_5770_);
return v___x_5771_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg(lean_object* v_inst_5772_, lean_object* v_inst_5773_, lean_object* v_cctx_5774_, lean_object* v_env_5775_, lean_object* v_act_5776_, lean_object* v_constantsPerTask_5777_, lean_object* v_n_5778_, lean_object* v_ngen_5779_, lean_object* v_tasks_5780_, lean_object* v_start_5781_, lean_object* v_cnt_5782_, lean_object* v_idx_5783_){
_start:
{
lean_object* v___x_5784_; lean_object* v_toApplicative_5785_; lean_object* v_moduleData_5786_; lean_object* v_toBind_5787_; lean_object* v_toPure_5788_; lean_object* v___x_5789_; uint8_t v___x_5790_; 
v___x_5784_ = l_Lean_Environment_header(v_env_5775_);
v_toApplicative_5785_ = lean_ctor_get(v_inst_5772_, 0);
v_moduleData_5786_ = lean_ctor_get(v___x_5784_, 7);
lean_inc_ref(v_moduleData_5786_);
lean_dec_ref(v___x_5784_);
v_toBind_5787_ = lean_ctor_get(v_inst_5772_, 1);
v_toPure_5788_ = lean_ctor_get(v_toApplicative_5785_, 1);
v___x_5789_ = lean_array_get_size(v_moduleData_5786_);
v___x_5790_ = lean_nat_dec_lt(v_idx_5783_, v___x_5789_);
if (v___x_5790_ == 0)
{
uint8_t v___x_5791_; 
lean_inc(v_toPure_5788_);
lean_inc(v_toBind_5787_);
lean_dec_ref(v_moduleData_5786_);
lean_dec(v_idx_5783_);
lean_dec(v_cnt_5782_);
lean_dec(v_constantsPerTask_5777_);
lean_dec_ref(v_inst_5772_);
v___x_5791_ = lean_nat_dec_lt(v_start_5781_, v_n_5778_);
if (v___x_5791_ == 0)
{
lean_object* v___x_5792_; 
lean_dec(v_toBind_5787_);
lean_dec(v_start_5781_);
lean_dec_ref(v_ngen_5779_);
lean_dec(v_n_5778_);
lean_dec_ref(v_act_5776_);
lean_dec_ref(v_env_5775_);
lean_dec_ref(v_cctx_5774_);
lean_dec(v_inst_5773_);
v___x_5792_ = lean_apply_2(v_toPure_5788_, lean_box(0), v_tasks_5780_);
return v___x_5792_;
}
else
{
lean_object* v_namePrefix_5793_; lean_object* v_idx_5794_; lean_object* v___x_5796_; uint8_t v_isShared_5797_; uint8_t v_isSharedCheck_5809_; 
v_namePrefix_5793_ = lean_ctor_get(v_ngen_5779_, 0);
v_idx_5794_ = lean_ctor_get(v_ngen_5779_, 1);
v_isSharedCheck_5809_ = !lean_is_exclusive(v_ngen_5779_);
if (v_isSharedCheck_5809_ == 0)
{
v___x_5796_ = v_ngen_5779_;
v_isShared_5797_ = v_isSharedCheck_5809_;
goto v_resetjp_5795_;
}
else
{
lean_inc(v_idx_5794_);
lean_inc(v_namePrefix_5793_);
lean_dec(v_ngen_5779_);
v___x_5796_ = lean_box(0);
v_isShared_5797_ = v_isSharedCheck_5809_;
goto v_resetjp_5795_;
}
v_resetjp_5795_:
{
lean_object* v___f_5798_; lean_object* v___x_5799_; lean_object* v___x_5800_; lean_object* v___x_5802_; 
v___f_5798_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg___lam__0), 3, 2);
lean_closure_set(v___f_5798_, 0, v_tasks_5780_);
lean_closure_set(v___f_5798_, 1, v_toPure_5788_);
v___x_5799_ = l_Lean_Name_num___override(v_namePrefix_5793_, v_idx_5794_);
v___x_5800_ = lean_unsigned_to_nat(1u);
if (v_isShared_5797_ == 0)
{
lean_ctor_set(v___x_5796_, 1, v___x_5800_);
lean_ctor_set(v___x_5796_, 0, v___x_5799_);
v___x_5802_ = v___x_5796_;
goto v_reusejp_5801_;
}
else
{
lean_object* v_reuseFailAlloc_5808_; 
v_reuseFailAlloc_5808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5808_, 0, v___x_5799_);
lean_ctor_set(v_reuseFailAlloc_5808_, 1, v___x_5800_);
v___x_5802_ = v_reuseFailAlloc_5808_;
goto v_reusejp_5801_;
}
v_reusejp_5801_:
{
lean_object* v___x_5803_; lean_object* v___x_5804_; lean_object* v___x_5805_; lean_object* v___x_5806_; lean_object* v___x_5807_; 
v___x_5803_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___boxed), 8, 7);
lean_closure_set(v___x_5803_, 0, lean_box(0));
lean_closure_set(v___x_5803_, 1, v_cctx_5774_);
lean_closure_set(v___x_5803_, 2, v___x_5802_);
lean_closure_set(v___x_5803_, 3, v_env_5775_);
lean_closure_set(v___x_5803_, 4, v_act_5776_);
lean_closure_set(v___x_5803_, 5, v_start_5781_);
lean_closure_set(v___x_5803_, 6, v_n_5778_);
v___x_5804_ = lean_unsigned_to_nat(0u);
v___x_5805_ = lean_alloc_closure((void*)(l_BaseIO_asTask___boxed), 4, 3);
lean_closure_set(v___x_5805_, 0, lean_box(0));
lean_closure_set(v___x_5805_, 1, v___x_5803_);
lean_closure_set(v___x_5805_, 2, v___x_5804_);
v___x_5806_ = lean_apply_2(v_inst_5773_, lean_box(0), v___x_5805_);
v___x_5807_ = lean_apply_4(v_toBind_5787_, lean_box(0), lean_box(0), v___x_5806_, v___f_5798_);
return v___x_5807_;
}
}
}
}
else
{
lean_object* v_mdata_5810_; lean_object* v_constants_5811_; lean_object* v___x_5812_; lean_object* v_cnt_5813_; uint8_t v___x_5814_; 
v_mdata_5810_ = lean_array_fget(v_moduleData_5786_, v_idx_5783_);
lean_dec_ref(v_moduleData_5786_);
v_constants_5811_ = lean_ctor_get(v_mdata_5810_, 2);
lean_inc_ref(v_constants_5811_);
lean_dec(v_mdata_5810_);
v___x_5812_ = lean_array_get_size(v_constants_5811_);
lean_dec_ref(v_constants_5811_);
v_cnt_5813_ = lean_nat_add(v_cnt_5782_, v___x_5812_);
lean_dec(v_cnt_5782_);
v___x_5814_ = lean_nat_dec_lt(v_constantsPerTask_5777_, v_cnt_5813_);
if (v___x_5814_ == 0)
{
lean_object* v___x_5815_; lean_object* v___x_5816_; 
v___x_5815_ = lean_unsigned_to_nat(1u);
v___x_5816_ = lean_nat_add(v_idx_5783_, v___x_5815_);
lean_dec(v_idx_5783_);
v_cnt_5782_ = v_cnt_5813_;
v_idx_5783_ = v___x_5816_;
goto _start;
}
else
{
lean_object* v_namePrefix_5818_; lean_object* v_idx_5819_; lean_object* v___x_5821_; uint8_t v_isShared_5822_; uint8_t v_isSharedCheck_5837_; 
lean_inc(v_toBind_5787_);
lean_dec(v_cnt_5813_);
v_namePrefix_5818_ = lean_ctor_get(v_ngen_5779_, 0);
v_idx_5819_ = lean_ctor_get(v_ngen_5779_, 1);
v_isSharedCheck_5837_ = !lean_is_exclusive(v_ngen_5779_);
if (v_isSharedCheck_5837_ == 0)
{
v___x_5821_ = v_ngen_5779_;
v_isShared_5822_ = v_isSharedCheck_5837_;
goto v_resetjp_5820_;
}
else
{
lean_inc(v_idx_5819_);
lean_inc(v_namePrefix_5818_);
lean_dec(v_ngen_5779_);
v___x_5821_ = lean_box(0);
v_isShared_5822_ = v_isSharedCheck_5837_;
goto v_resetjp_5820_;
}
v_resetjp_5820_:
{
lean_object* v___x_5823_; lean_object* v___x_5824_; lean_object* v___x_5826_; 
lean_inc(v_idx_5819_);
lean_inc(v_namePrefix_5818_);
v___x_5823_ = l_Lean_Name_num___override(v_namePrefix_5818_, v_idx_5819_);
v___x_5824_ = lean_unsigned_to_nat(1u);
if (v_isShared_5822_ == 0)
{
lean_ctor_set(v___x_5821_, 1, v___x_5824_);
lean_ctor_set(v___x_5821_, 0, v___x_5823_);
v___x_5826_ = v___x_5821_;
goto v_reusejp_5825_;
}
else
{
lean_object* v_reuseFailAlloc_5836_; 
v_reuseFailAlloc_5836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5836_, 0, v___x_5823_);
lean_ctor_set(v_reuseFailAlloc_5836_, 1, v___x_5824_);
v___x_5826_ = v_reuseFailAlloc_5836_;
goto v_reusejp_5825_;
}
v_reusejp_5825_:
{
lean_object* v___x_5827_; lean_object* v___x_5828_; lean_object* v___x_5829_; lean_object* v___f_5830_; lean_object* v___x_5831_; lean_object* v___x_5832_; lean_object* v___x_5833_; lean_object* v___x_5834_; lean_object* v___x_5835_; 
v___x_5827_ = lean_nat_add(v_idx_5819_, v___x_5824_);
lean_dec(v_idx_5819_);
v___x_5828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5828_, 0, v_namePrefix_5818_);
lean_ctor_set(v___x_5828_, 1, v___x_5827_);
v___x_5829_ = lean_nat_add(v_idx_5783_, v___x_5824_);
lean_dec(v_idx_5783_);
lean_inc(v___x_5829_);
lean_inc_ref(v_act_5776_);
lean_inc_ref(v_env_5775_);
lean_inc_ref(v_cctx_5774_);
lean_inc(v_inst_5773_);
v___f_5830_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg___lam__1), 11, 10);
lean_closure_set(v___f_5830_, 0, v_tasks_5780_);
lean_closure_set(v___f_5830_, 1, v_inst_5772_);
lean_closure_set(v___f_5830_, 2, v_inst_5773_);
lean_closure_set(v___f_5830_, 3, v_cctx_5774_);
lean_closure_set(v___f_5830_, 4, v_env_5775_);
lean_closure_set(v___f_5830_, 5, v_act_5776_);
lean_closure_set(v___f_5830_, 6, v_constantsPerTask_5777_);
lean_closure_set(v___f_5830_, 7, v_n_5778_);
lean_closure_set(v___f_5830_, 8, v___x_5828_);
lean_closure_set(v___f_5830_, 9, v___x_5829_);
v___x_5831_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___boxed), 8, 7);
lean_closure_set(v___x_5831_, 0, lean_box(0));
lean_closure_set(v___x_5831_, 1, v_cctx_5774_);
lean_closure_set(v___x_5831_, 2, v___x_5826_);
lean_closure_set(v___x_5831_, 3, v_env_5775_);
lean_closure_set(v___x_5831_, 4, v_act_5776_);
lean_closure_set(v___x_5831_, 5, v_start_5781_);
lean_closure_set(v___x_5831_, 6, v___x_5829_);
v___x_5832_ = lean_unsigned_to_nat(0u);
v___x_5833_ = lean_alloc_closure((void*)(l_BaseIO_asTask___boxed), 4, 3);
lean_closure_set(v___x_5833_, 0, lean_box(0));
lean_closure_set(v___x_5833_, 1, v___x_5831_);
lean_closure_set(v___x_5833_, 2, v___x_5832_);
v___x_5834_ = lean_apply_2(v_inst_5773_, lean_box(0), v___x_5833_);
v___x_5835_ = lean_apply_4(v_toBind_5787_, lean_box(0), lean_box(0), v___x_5834_, v___f_5830_);
return v___x_5835_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg___lam__1(lean_object* v_tasks_5838_, lean_object* v_inst_5839_, lean_object* v_inst_5840_, lean_object* v_cctx_5841_, lean_object* v_env_5842_, lean_object* v_act_5843_, lean_object* v_constantsPerTask_5844_, lean_object* v_n_5845_, lean_object* v___x_5846_, lean_object* v___x_5847_, lean_object* v_t_5848_){
_start:
{
lean_object* v___x_5849_; lean_object* v___x_5850_; lean_object* v___x_5851_; 
v___x_5849_ = lean_array_push(v_tasks_5838_, v_t_5848_);
v___x_5850_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_5847_);
v___x_5851_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg(v_inst_5839_, v_inst_5840_, v_cctx_5841_, v_env_5842_, v_act_5843_, v_constantsPerTask_5844_, v_n_5845_, v___x_5846_, v___x_5849_, v___x_5847_, v___x_5850_, v___x_5847_);
return v___x_5851_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go(lean_object* v_m_5852_, lean_object* v_00_u03b1_5853_, lean_object* v_inst_5854_, lean_object* v_inst_5855_, lean_object* v_cctx_5856_, lean_object* v_env_5857_, lean_object* v_act_5858_, lean_object* v_constantsPerTask_5859_, lean_object* v_n_5860_, lean_object* v_ngen_5861_, lean_object* v_tasks_5862_, lean_object* v_start_5863_, lean_object* v_cnt_5864_, lean_object* v_idx_5865_){
_start:
{
lean_object* v___x_5866_; 
v___x_5866_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg(v_inst_5854_, v_inst_5855_, v_cctx_5856_, v_env_5857_, v_act_5858_, v_constantsPerTask_5859_, v_n_5860_, v_ngen_5861_, v_tasks_5862_, v_start_5863_, v_cnt_5864_, v_idx_5865_);
return v___x_5866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__0(lean_object* v_inst_5867_, lean_object* v_inst_5868_, lean_object* v_inst_5869_, lean_object* v_inst_5870_, lean_object* v_x_5871_, lean_object* v___y_5872_){
_start:
{
lean_object* v___x_5873_; 
v___x_5873_ = l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg(v_inst_5867_, v_inst_5868_, v_inst_5869_, v_inst_5870_, v___y_5872_);
return v___x_5873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__1(lean_object* v_tree_5874_, lean_object* v_toPure_5875_, lean_object* v_____r_5876_){
_start:
{
lean_object* v___x_5877_; lean_object* v___x_5878_; 
v___x_5877_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(v_tree_5874_);
v___x_5878_ = lean_apply_2(v_toPure_5875_, lean_box(0), v___x_5877_);
return v___x_5878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__2(lean_object* v___x_5879_, lean_object* v___x_5880_, lean_object* v_toPure_5881_, lean_object* v_toBind_5882_, lean_object* v_inst_5883_, lean_object* v___f_5884_, lean_object* v_tasks_5885_){
_start:
{
lean_object* v___x_5886_; lean_object* v___x_5887_; lean_object* v___x_5888_; lean_object* v___x_5889_; lean_object* v___x_5890_; lean_object* v_r_5891_; lean_object* v_tree_5892_; lean_object* v_errors_5893_; lean_object* v___f_5894_; lean_object* v___x_5895_; lean_object* v___x_5896_; uint8_t v___x_5897_; 
v___x_5886_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1);
lean_inc(v___x_5879_);
v___x_5887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5887_, 0, v___x_5879_);
lean_ctor_set(v___x_5887_, 1, v___x_5886_);
v___x_5888_ = lean_mk_empty_array_with_capacity(v___x_5879_);
lean_inc_ref(v___x_5888_);
v___x_5889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5889_, 0, v___x_5887_);
lean_ctor_set(v___x_5889_, 1, v___x_5888_);
v___x_5890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5890_, 0, v___x_5889_);
lean_ctor_set(v___x_5890_, 1, v___x_5888_);
v_r_5891_ = l_Lean_Meta_LazyDiscrTree_combineGet___redArg(v___x_5880_, v___x_5890_, v_tasks_5885_);
v_tree_5892_ = lean_ctor_get(v_r_5891_, 0);
lean_inc_ref(v_tree_5892_);
v_errors_5893_ = lean_ctor_get(v_r_5891_, 1);
lean_inc_ref(v_errors_5893_);
lean_dec(v_r_5891_);
lean_inc(v_toPure_5881_);
v___f_5894_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__1), 3, 2);
lean_closure_set(v___f_5894_, 0, v_tree_5892_);
lean_closure_set(v___f_5894_, 1, v_toPure_5881_);
v___x_5895_ = lean_array_get_size(v_errors_5893_);
v___x_5896_ = lean_box(0);
v___x_5897_ = lean_nat_dec_lt(v___x_5879_, v___x_5895_);
lean_dec(v___x_5879_);
if (v___x_5897_ == 0)
{
lean_object* v___x_5898_; lean_object* v___x_5899_; 
lean_dec_ref(v_errors_5893_);
lean_dec(v___f_5884_);
lean_dec_ref(v_inst_5883_);
v___x_5898_ = lean_apply_2(v_toPure_5881_, lean_box(0), v___x_5896_);
v___x_5899_ = lean_apply_4(v_toBind_5882_, lean_box(0), lean_box(0), v___x_5898_, v___f_5894_);
return v___x_5899_;
}
else
{
size_t v___x_5900_; size_t v___x_5901_; lean_object* v___x_5902_; lean_object* v___x_5903_; 
lean_dec(v_toPure_5881_);
v___x_5900_ = ((size_t)0ULL);
v___x_5901_ = lean_usize_of_nat(v___x_5895_);
v___x_5902_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_5883_, v___f_5884_, v_errors_5893_, v___x_5900_, v___x_5901_, v___x_5896_);
v___x_5903_ = lean_apply_4(v_toBind_5882_, lean_box(0), lean_box(0), v___x_5902_, v___f_5894_);
return v___x_5903_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg(lean_object* v_inst_5906_, lean_object* v_inst_5907_, lean_object* v_inst_5908_, lean_object* v_inst_5909_, lean_object* v_inst_5910_, lean_object* v_cctx_5911_, lean_object* v_ngen_5912_, lean_object* v_env_5913_, lean_object* v_act_5914_, lean_object* v_constantsPerTask_5915_){
_start:
{
lean_object* v___x_5916_; lean_object* v_moduleData_5917_; lean_object* v_toApplicative_5918_; lean_object* v_toBind_5919_; lean_object* v_n_5920_; lean_object* v___x_5921_; lean_object* v___x_5922_; lean_object* v___x_5923_; lean_object* v_toPure_5924_; lean_object* v___f_5925_; lean_object* v___x_5926_; lean_object* v___f_5927_; lean_object* v___x_5928_; 
v___x_5916_ = l_Lean_Environment_header(v_env_5913_);
v_moduleData_5917_ = lean_ctor_get(v___x_5916_, 7);
lean_inc_ref(v_moduleData_5917_);
lean_dec_ref(v___x_5916_);
v_toApplicative_5918_ = lean_ctor_get(v_inst_5906_, 0);
v_toBind_5919_ = lean_ctor_get(v_inst_5906_, 1);
lean_inc_n(v_toBind_5919_, 2);
v_n_5920_ = lean_array_get_size(v_moduleData_5917_);
lean_dec_ref(v_moduleData_5917_);
v___x_5921_ = lean_unsigned_to_nat(0u);
v___x_5922_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___closed__0));
lean_inc_ref_n(v_inst_5906_, 2);
v___x_5923_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg(v_inst_5906_, v_inst_5910_, v_cctx_5911_, v_env_5913_, v_act_5914_, v_constantsPerTask_5915_, v_n_5920_, v_ngen_5912_, v___x_5922_, v___x_5921_, v___x_5921_, v___x_5921_);
v_toPure_5924_ = lean_ctor_get(v_toApplicative_5918_, 1);
lean_inc(v_toPure_5924_);
v___f_5925_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__0), 6, 4);
lean_closure_set(v___f_5925_, 0, v_inst_5906_);
lean_closure_set(v___f_5925_, 1, v_inst_5907_);
lean_closure_set(v___f_5925_, 2, v_inst_5908_);
lean_closure_set(v___f_5925_, 3, v_inst_5909_);
v___x_5926_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg___closed__0));
v___f_5927_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__2), 7, 6);
lean_closure_set(v___f_5927_, 0, v___x_5921_);
lean_closure_set(v___f_5927_, 1, v___x_5926_);
lean_closure_set(v___f_5927_, 2, v_toPure_5924_);
lean_closure_set(v___f_5927_, 3, v_toBind_5919_);
lean_closure_set(v___f_5927_, 4, v_inst_5906_);
lean_closure_set(v___f_5927_, 5, v___f_5925_);
v___x_5928_ = lean_apply_4(v_toBind_5919_, lean_box(0), lean_box(0), v___x_5923_, v___f_5927_);
return v___x_5928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree(lean_object* v_m_5929_, lean_object* v_00_u03b1_5930_, lean_object* v_inst_5931_, lean_object* v_inst_5932_, lean_object* v_inst_5933_, lean_object* v_inst_5934_, lean_object* v_inst_5935_, lean_object* v_cctx_5936_, lean_object* v_ngen_5937_, lean_object* v_env_5938_, lean_object* v_act_5939_, lean_object* v_constantsPerTask_5940_){
_start:
{
lean_object* v___x_5941_; 
v___x_5941_ = l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg(v_inst_5931_, v_inst_5932_, v_inst_5933_, v_inst_5934_, v_inst_5935_, v_cctx_5936_, v_ngen_5937_, v_env_5938_, v_act_5939_, v_constantsPerTask_5940_);
return v___x_5941_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__0(void){
_start:
{
lean_object* v___x_5942_; lean_object* v___x_5943_; lean_object* v___x_5944_; 
v___x_5942_ = lean_box(0);
v___x_5943_ = lean_unsigned_to_nat(16u);
v___x_5944_ = lean_mk_array(v___x_5943_, v___x_5942_);
return v___x_5944_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__1(void){
_start:
{
lean_object* v___x_5945_; lean_object* v___x_5946_; lean_object* v___x_5947_; 
v___x_5945_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__0, &l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__0);
v___x_5946_ = lean_unsigned_to_nat(0u);
v___x_5947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5947_, 0, v___x_5946_);
lean_ctor_set(v___x_5947_, 1, v___x_5945_);
return v___x_5947_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createTreeCtx(lean_object* v_ctx_5948_){
_start:
{
lean_object* v_toCold_5949_; lean_object* v_ref_5950_; lean_object* v___x_5952_; uint8_t v_isShared_5953_; uint8_t v_isSharedCheck_5985_; 
v_toCold_5949_ = lean_ctor_get(v_ctx_5948_, 0);
v_ref_5950_ = lean_ctor_get(v_ctx_5948_, 2);
v_isSharedCheck_5985_ = !lean_is_exclusive(v_ctx_5948_);
if (v_isSharedCheck_5985_ == 0)
{
lean_object* v_unused_5986_; 
v_unused_5986_ = lean_ctor_get(v_ctx_5948_, 1);
lean_dec(v_unused_5986_);
v___x_5952_ = v_ctx_5948_;
v_isShared_5953_ = v_isSharedCheck_5985_;
goto v_resetjp_5951_;
}
else
{
lean_inc(v_ref_5950_);
lean_inc(v_toCold_5949_);
lean_dec(v_ctx_5948_);
v___x_5952_ = lean_box(0);
v_isShared_5953_ = v_isSharedCheck_5985_;
goto v_resetjp_5951_;
}
v_resetjp_5951_:
{
lean_object* v_fileName_5954_; lean_object* v_fileMap_5955_; lean_object* v_options_5956_; lean_object* v_maxRecDepth_5957_; lean_object* v___x_5959_; uint8_t v_isShared_5960_; uint8_t v_isSharedCheck_5976_; 
v_fileName_5954_ = lean_ctor_get(v_toCold_5949_, 0);
v_fileMap_5955_ = lean_ctor_get(v_toCold_5949_, 1);
v_options_5956_ = lean_ctor_get(v_toCold_5949_, 2);
v_maxRecDepth_5957_ = lean_ctor_get(v_toCold_5949_, 3);
v_isSharedCheck_5976_ = !lean_is_exclusive(v_toCold_5949_);
if (v_isSharedCheck_5976_ == 0)
{
lean_object* v_unused_5977_; lean_object* v_unused_5978_; lean_object* v_unused_5979_; lean_object* v_unused_5980_; lean_object* v_unused_5981_; lean_object* v_unused_5982_; lean_object* v_unused_5983_; lean_object* v_unused_5984_; 
v_unused_5977_ = lean_ctor_get(v_toCold_5949_, 11);
lean_dec(v_unused_5977_);
v_unused_5978_ = lean_ctor_get(v_toCold_5949_, 10);
lean_dec(v_unused_5978_);
v_unused_5979_ = lean_ctor_get(v_toCold_5949_, 9);
lean_dec(v_unused_5979_);
v_unused_5980_ = lean_ctor_get(v_toCold_5949_, 8);
lean_dec(v_unused_5980_);
v_unused_5981_ = lean_ctor_get(v_toCold_5949_, 7);
lean_dec(v_unused_5981_);
v_unused_5982_ = lean_ctor_get(v_toCold_5949_, 6);
lean_dec(v_unused_5982_);
v_unused_5983_ = lean_ctor_get(v_toCold_5949_, 5);
lean_dec(v_unused_5983_);
v_unused_5984_ = lean_ctor_get(v_toCold_5949_, 4);
lean_dec(v_unused_5984_);
v___x_5959_ = v_toCold_5949_;
v_isShared_5960_ = v_isSharedCheck_5976_;
goto v_resetjp_5958_;
}
else
{
lean_inc(v_maxRecDepth_5957_);
lean_inc(v_options_5956_);
lean_inc(v_fileMap_5955_);
lean_inc(v_fileName_5954_);
lean_dec(v_toCold_5949_);
v___x_5959_ = lean_box(0);
v_isShared_5960_ = v_isSharedCheck_5976_;
goto v_resetjp_5958_;
}
v_resetjp_5958_:
{
lean_object* v___x_5961_; lean_object* v___x_5962_; lean_object* v___x_5963_; lean_object* v___x_5964_; lean_object* v___x_5965_; lean_object* v___x_5966_; lean_object* v___x_5968_; 
v___x_5961_ = lean_box(0);
v___x_5962_ = lean_box(0);
v___x_5963_ = lean_unsigned_to_nat(0u);
v___x_5964_ = l_Lean_firstFrontendMacroScope;
v___x_5965_ = lean_box(0);
v___x_5966_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__1, &l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__1);
lean_inc_ref(v_options_5956_);
if (v_isShared_5960_ == 0)
{
lean_ctor_set(v___x_5959_, 11, v___x_5966_);
lean_ctor_set(v___x_5959_, 10, v___x_5965_);
lean_ctor_set(v___x_5959_, 9, v___x_5964_);
lean_ctor_set(v___x_5959_, 8, v___x_5961_);
lean_ctor_set(v___x_5959_, 7, v___x_5963_);
lean_ctor_set(v___x_5959_, 6, v___x_5963_);
lean_ctor_set(v___x_5959_, 5, v___x_5962_);
lean_ctor_set(v___x_5959_, 4, v___x_5961_);
v___x_5968_ = v___x_5959_;
goto v_reusejp_5967_;
}
else
{
lean_object* v_reuseFailAlloc_5975_; 
v_reuseFailAlloc_5975_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_5975_, 0, v_fileName_5954_);
lean_ctor_set(v_reuseFailAlloc_5975_, 1, v_fileMap_5955_);
lean_ctor_set(v_reuseFailAlloc_5975_, 2, v_options_5956_);
lean_ctor_set(v_reuseFailAlloc_5975_, 3, v_maxRecDepth_5957_);
lean_ctor_set(v_reuseFailAlloc_5975_, 4, v___x_5961_);
lean_ctor_set(v_reuseFailAlloc_5975_, 5, v___x_5962_);
lean_ctor_set(v_reuseFailAlloc_5975_, 6, v___x_5963_);
lean_ctor_set(v_reuseFailAlloc_5975_, 7, v___x_5963_);
lean_ctor_set(v_reuseFailAlloc_5975_, 8, v___x_5961_);
lean_ctor_set(v_reuseFailAlloc_5975_, 9, v___x_5964_);
lean_ctor_set(v_reuseFailAlloc_5975_, 10, v___x_5965_);
lean_ctor_set(v_reuseFailAlloc_5975_, 11, v___x_5966_);
v___x_5968_ = v_reuseFailAlloc_5975_;
goto v_reusejp_5967_;
}
v_reusejp_5967_:
{
uint16_t v___x_5969_; uint8_t v___x_5970_; uint8_t v___x_5971_; lean_object* v___x_5973_; 
v___x_5969_ = l_Lean_OptionFlags_ofOptions(v_options_5956_);
lean_dec_ref(v_options_5956_);
v___x_5970_ = 0;
v___x_5971_ = 0;
if (v_isShared_5953_ == 0)
{
lean_ctor_set(v___x_5952_, 1, v___x_5963_);
lean_ctor_set(v___x_5952_, 0, v___x_5968_);
v___x_5973_ = v___x_5952_;
goto v_reusejp_5972_;
}
else
{
lean_object* v_reuseFailAlloc_5974_; 
v_reuseFailAlloc_5974_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_5974_, 0, v___x_5968_);
lean_ctor_set(v_reuseFailAlloc_5974_, 1, v___x_5963_);
lean_ctor_set(v_reuseFailAlloc_5974_, 2, v_ref_5950_);
v___x_5973_ = v_reuseFailAlloc_5974_;
goto v_reusejp_5972_;
}
v_reusejp_5972_:
{
lean_ctor_set_uint16(v___x_5973_, sizeof(void*)*3, v___x_5969_);
lean_ctor_set_uint8(v___x_5973_, sizeof(void*)*3 + 2, v___x_5970_);
lean_ctor_set_uint8(v___x_5973_, sizeof(void*)*3 + 3, v___x_5971_);
lean_ctor_set_uint8(v___x_5973_, sizeof(void*)*3 + 4, v___x_5970_);
return v___x_5973_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(lean_object* v_category_5987_, lean_object* v_opts_5988_, lean_object* v_act_5989_, lean_object* v_decl_5990_, lean_object* v___y_5991_, lean_object* v___y_5992_, lean_object* v___y_5993_, lean_object* v___y_5994_){
_start:
{
lean_object* v___x_5996_; lean_object* v___x_5997_; 
lean_inc(v___y_5994_);
lean_inc_ref(v___y_5993_);
lean_inc(v___y_5992_);
lean_inc_ref(v___y_5991_);
v___x_5996_ = lean_apply_4(v_act_5989_, v___y_5991_, v___y_5992_, v___y_5993_, v___y_5994_);
v___x_5997_ = l_Lean_profileitIOUnsafe___redArg(v_category_5987_, v_opts_5988_, v___x_5996_, v_decl_5990_);
return v___x_5997_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg___boxed(lean_object* v_category_5998_, lean_object* v_opts_5999_, lean_object* v_act_6000_, lean_object* v_decl_6001_, lean_object* v___y_6002_, lean_object* v___y_6003_, lean_object* v___y_6004_, lean_object* v___y_6005_, lean_object* v___y_6006_){
_start:
{
lean_object* v_res_6007_; 
v_res_6007_ = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(v_category_5998_, v_opts_5999_, v_act_6000_, v_decl_6001_, v___y_6002_, v___y_6003_, v___y_6004_, v___y_6005_);
lean_dec(v___y_6005_);
lean_dec_ref(v___y_6004_);
lean_dec(v___y_6003_);
lean_dec_ref(v___y_6002_);
lean_dec_ref(v_opts_5999_);
lean_dec_ref(v_category_5998_);
return v_res_6007_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1(lean_object* v_00_u03b1_6008_, lean_object* v_category_6009_, lean_object* v_opts_6010_, lean_object* v_act_6011_, lean_object* v_decl_6012_, lean_object* v___y_6013_, lean_object* v___y_6014_, lean_object* v___y_6015_, lean_object* v___y_6016_){
_start:
{
lean_object* v___x_6018_; 
v___x_6018_ = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(v_category_6009_, v_opts_6010_, v_act_6011_, v_decl_6012_, v___y_6013_, v___y_6014_, v___y_6015_, v___y_6016_);
return v___x_6018_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___boxed(lean_object* v_00_u03b1_6019_, lean_object* v_category_6020_, lean_object* v_opts_6021_, lean_object* v_act_6022_, lean_object* v_decl_6023_, lean_object* v___y_6024_, lean_object* v___y_6025_, lean_object* v___y_6026_, lean_object* v___y_6027_, lean_object* v___y_6028_){
_start:
{
lean_object* v_res_6029_; 
v_res_6029_ = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1(v_00_u03b1_6019_, v_category_6020_, v_opts_6021_, v_act_6022_, v_decl_6023_, v___y_6024_, v___y_6025_, v___y_6026_, v___y_6027_);
lean_dec(v___y_6027_);
lean_dec_ref(v___y_6026_);
lean_dec(v___y_6025_);
lean_dec_ref(v___y_6024_);
lean_dec_ref(v_opts_6021_);
lean_dec_ref(v_category_6020_);
return v_res_6029_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg(lean_object* v_cctx_6030_, lean_object* v_env_6031_, lean_object* v_act_6032_, lean_object* v_constantsPerTask_6033_, lean_object* v_n_6034_, lean_object* v_ngen_6035_, lean_object* v_tasks_6036_, lean_object* v_start_6037_, lean_object* v_cnt_6038_, lean_object* v_idx_6039_){
_start:
{
lean_object* v___x_6041_; lean_object* v_moduleData_6042_; lean_object* v___x_6043_; uint8_t v___x_6044_; 
v___x_6041_ = l_Lean_Environment_header(v_env_6031_);
v_moduleData_6042_ = lean_ctor_get(v___x_6041_, 7);
lean_inc_ref(v_moduleData_6042_);
lean_dec_ref(v___x_6041_);
v___x_6043_ = lean_array_get_size(v_moduleData_6042_);
v___x_6044_ = lean_nat_dec_lt(v_idx_6039_, v___x_6043_);
if (v___x_6044_ == 0)
{
uint8_t v___x_6045_; 
lean_dec_ref(v_moduleData_6042_);
lean_dec(v_idx_6039_);
lean_dec(v_cnt_6038_);
v___x_6045_ = lean_nat_dec_lt(v_start_6037_, v_n_6034_);
if (v___x_6045_ == 0)
{
lean_object* v___x_6046_; 
lean_dec(v_start_6037_);
lean_dec_ref(v_ngen_6035_);
lean_dec(v_n_6034_);
lean_dec_ref(v_act_6032_);
lean_dec_ref(v_env_6031_);
lean_dec_ref(v_cctx_6030_);
v___x_6046_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6046_, 0, v_tasks_6036_);
return v___x_6046_;
}
else
{
lean_object* v_namePrefix_6047_; lean_object* v_idx_6048_; lean_object* v___x_6050_; uint8_t v_isShared_6051_; uint8_t v_isSharedCheck_6062_; 
v_namePrefix_6047_ = lean_ctor_get(v_ngen_6035_, 0);
v_idx_6048_ = lean_ctor_get(v_ngen_6035_, 1);
v_isSharedCheck_6062_ = !lean_is_exclusive(v_ngen_6035_);
if (v_isSharedCheck_6062_ == 0)
{
v___x_6050_ = v_ngen_6035_;
v_isShared_6051_ = v_isSharedCheck_6062_;
goto v_resetjp_6049_;
}
else
{
lean_inc(v_idx_6048_);
lean_inc(v_namePrefix_6047_);
lean_dec(v_ngen_6035_);
v___x_6050_ = lean_box(0);
v_isShared_6051_ = v_isSharedCheck_6062_;
goto v_resetjp_6049_;
}
v_resetjp_6049_:
{
lean_object* v___x_6052_; lean_object* v___x_6053_; lean_object* v___x_6055_; 
v___x_6052_ = l_Lean_Name_num___override(v_namePrefix_6047_, v_idx_6048_);
v___x_6053_ = lean_unsigned_to_nat(1u);
if (v_isShared_6051_ == 0)
{
lean_ctor_set(v___x_6050_, 1, v___x_6053_);
lean_ctor_set(v___x_6050_, 0, v___x_6052_);
v___x_6055_ = v___x_6050_;
goto v_reusejp_6054_;
}
else
{
lean_object* v_reuseFailAlloc_6061_; 
v_reuseFailAlloc_6061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6061_, 0, v___x_6052_);
lean_ctor_set(v_reuseFailAlloc_6061_, 1, v___x_6053_);
v___x_6055_ = v_reuseFailAlloc_6061_;
goto v_reusejp_6054_;
}
v_reusejp_6054_:
{
lean_object* v___x_6056_; lean_object* v___x_6057_; lean_object* v___x_6058_; lean_object* v___x_6059_; lean_object* v___x_6060_; 
v___x_6056_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___boxed), 8, 7);
lean_closure_set(v___x_6056_, 0, lean_box(0));
lean_closure_set(v___x_6056_, 1, v_cctx_6030_);
lean_closure_set(v___x_6056_, 2, v___x_6055_);
lean_closure_set(v___x_6056_, 3, v_env_6031_);
lean_closure_set(v___x_6056_, 4, v_act_6032_);
lean_closure_set(v___x_6056_, 5, v_start_6037_);
lean_closure_set(v___x_6056_, 6, v_n_6034_);
v___x_6057_ = lean_unsigned_to_nat(0u);
v___x_6058_ = lean_io_as_task(v___x_6056_, v___x_6057_);
v___x_6059_ = lean_array_push(v_tasks_6036_, v___x_6058_);
v___x_6060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6060_, 0, v___x_6059_);
return v___x_6060_;
}
}
}
}
else
{
lean_object* v_mdata_6063_; lean_object* v_constants_6064_; lean_object* v___x_6065_; lean_object* v_cnt_6066_; uint8_t v___x_6067_; 
v_mdata_6063_ = lean_array_fget(v_moduleData_6042_, v_idx_6039_);
lean_dec_ref(v_moduleData_6042_);
v_constants_6064_ = lean_ctor_get(v_mdata_6063_, 2);
lean_inc_ref(v_constants_6064_);
lean_dec(v_mdata_6063_);
v___x_6065_ = lean_array_get_size(v_constants_6064_);
lean_dec_ref(v_constants_6064_);
v_cnt_6066_ = lean_nat_add(v_cnt_6038_, v___x_6065_);
lean_dec(v_cnt_6038_);
v___x_6067_ = lean_nat_dec_lt(v_constantsPerTask_6033_, v_cnt_6066_);
if (v___x_6067_ == 0)
{
lean_object* v___x_6068_; lean_object* v___x_6069_; 
v___x_6068_ = lean_unsigned_to_nat(1u);
v___x_6069_ = lean_nat_add(v_idx_6039_, v___x_6068_);
lean_dec(v_idx_6039_);
v_cnt_6038_ = v_cnt_6066_;
v_idx_6039_ = v___x_6069_;
goto _start;
}
else
{
lean_object* v_namePrefix_6071_; lean_object* v_idx_6072_; lean_object* v___x_6074_; uint8_t v_isShared_6075_; uint8_t v_isSharedCheck_6089_; 
lean_dec(v_cnt_6066_);
v_namePrefix_6071_ = lean_ctor_get(v_ngen_6035_, 0);
v_idx_6072_ = lean_ctor_get(v_ngen_6035_, 1);
v_isSharedCheck_6089_ = !lean_is_exclusive(v_ngen_6035_);
if (v_isSharedCheck_6089_ == 0)
{
v___x_6074_ = v_ngen_6035_;
v_isShared_6075_ = v_isSharedCheck_6089_;
goto v_resetjp_6073_;
}
else
{
lean_inc(v_idx_6072_);
lean_inc(v_namePrefix_6071_);
lean_dec(v_ngen_6035_);
v___x_6074_ = lean_box(0);
v_isShared_6075_ = v_isSharedCheck_6089_;
goto v_resetjp_6073_;
}
v_resetjp_6073_:
{
lean_object* v___x_6076_; lean_object* v___x_6077_; lean_object* v___x_6079_; 
lean_inc(v_idx_6072_);
lean_inc(v_namePrefix_6071_);
v___x_6076_ = l_Lean_Name_num___override(v_namePrefix_6071_, v_idx_6072_);
v___x_6077_ = lean_unsigned_to_nat(1u);
if (v_isShared_6075_ == 0)
{
lean_ctor_set(v___x_6074_, 1, v___x_6077_);
lean_ctor_set(v___x_6074_, 0, v___x_6076_);
v___x_6079_ = v___x_6074_;
goto v_reusejp_6078_;
}
else
{
lean_object* v_reuseFailAlloc_6088_; 
v_reuseFailAlloc_6088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6088_, 0, v___x_6076_);
lean_ctor_set(v_reuseFailAlloc_6088_, 1, v___x_6077_);
v___x_6079_ = v_reuseFailAlloc_6088_;
goto v_reusejp_6078_;
}
v_reusejp_6078_:
{
lean_object* v___x_6080_; lean_object* v___x_6081_; lean_object* v___x_6082_; lean_object* v___x_6083_; lean_object* v___x_6084_; lean_object* v___x_6085_; lean_object* v___x_6086_; 
v___x_6080_ = lean_nat_add(v_idx_6072_, v___x_6077_);
lean_dec(v_idx_6072_);
v___x_6081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6081_, 0, v_namePrefix_6071_);
lean_ctor_set(v___x_6081_, 1, v___x_6080_);
v___x_6082_ = lean_nat_add(v_idx_6039_, v___x_6077_);
lean_dec(v_idx_6039_);
lean_inc_n(v___x_6082_, 2);
lean_inc_ref(v_act_6032_);
lean_inc_ref(v_env_6031_);
lean_inc_ref(v_cctx_6030_);
v___x_6083_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___boxed), 8, 7);
lean_closure_set(v___x_6083_, 0, lean_box(0));
lean_closure_set(v___x_6083_, 1, v_cctx_6030_);
lean_closure_set(v___x_6083_, 2, v___x_6079_);
lean_closure_set(v___x_6083_, 3, v_env_6031_);
lean_closure_set(v___x_6083_, 4, v_act_6032_);
lean_closure_set(v___x_6083_, 5, v_start_6037_);
lean_closure_set(v___x_6083_, 6, v___x_6082_);
v___x_6084_ = lean_unsigned_to_nat(0u);
v___x_6085_ = lean_io_as_task(v___x_6083_, v___x_6084_);
v___x_6086_ = lean_array_push(v_tasks_6036_, v___x_6085_);
v_ngen_6035_ = v___x_6081_;
v_tasks_6036_ = v___x_6086_;
v_start_6037_ = v___x_6082_;
v_cnt_6038_ = v___x_6084_;
v_idx_6039_ = v___x_6082_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg___boxed(lean_object* v_cctx_6090_, lean_object* v_env_6091_, lean_object* v_act_6092_, lean_object* v_constantsPerTask_6093_, lean_object* v_n_6094_, lean_object* v_ngen_6095_, lean_object* v_tasks_6096_, lean_object* v_start_6097_, lean_object* v_cnt_6098_, lean_object* v_idx_6099_, lean_object* v___y_6100_){
_start:
{
lean_object* v_res_6101_; 
v_res_6101_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg(v_cctx_6090_, v_env_6091_, v_act_6092_, v_constantsPerTask_6093_, v_n_6094_, v_ngen_6095_, v_tasks_6096_, v_start_6097_, v_cnt_6098_, v_idx_6099_);
lean_dec(v_constantsPerTask_6093_);
return v_res_6101_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0(uint8_t v_suppressElabErrors_6110_, lean_object* v_x_6111_){
_start:
{
if (lean_obj_tag(v_x_6111_) == 1)
{
lean_object* v_pre_6112_; 
v_pre_6112_ = lean_ctor_get(v_x_6111_, 0);
switch(lean_obj_tag(v_pre_6112_))
{
case 1:
{
lean_object* v_pre_6113_; 
v_pre_6113_ = lean_ctor_get(v_pre_6112_, 0);
switch(lean_obj_tag(v_pre_6113_))
{
case 0:
{
lean_object* v_str_6114_; lean_object* v_str_6115_; lean_object* v___x_6116_; uint8_t v___x_6117_; 
v_str_6114_ = lean_ctor_get(v_x_6111_, 1);
v_str_6115_ = lean_ctor_get(v_pre_6112_, 1);
v___x_6116_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__0));
v___x_6117_ = lean_string_dec_eq(v_str_6115_, v___x_6116_);
if (v___x_6117_ == 0)
{
lean_object* v___x_6118_; uint8_t v___x_6119_; 
v___x_6118_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__1));
v___x_6119_ = lean_string_dec_eq(v_str_6115_, v___x_6118_);
if (v___x_6119_ == 0)
{
return v___x_6119_;
}
else
{
lean_object* v___x_6120_; uint8_t v___x_6121_; 
v___x_6120_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__2));
v___x_6121_ = lean_string_dec_eq(v_str_6114_, v___x_6120_);
if (v___x_6121_ == 0)
{
return v___x_6121_;
}
else
{
return v_suppressElabErrors_6110_;
}
}
}
else
{
lean_object* v___x_6122_; uint8_t v___x_6123_; 
v___x_6122_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__3));
v___x_6123_ = lean_string_dec_eq(v_str_6114_, v___x_6122_);
if (v___x_6123_ == 0)
{
return v___x_6123_;
}
else
{
return v_suppressElabErrors_6110_;
}
}
}
case 1:
{
lean_object* v_pre_6124_; 
v_pre_6124_ = lean_ctor_get(v_pre_6113_, 0);
if (lean_obj_tag(v_pre_6124_) == 0)
{
lean_object* v_str_6125_; lean_object* v_str_6126_; lean_object* v_str_6127_; lean_object* v___x_6128_; uint8_t v___x_6129_; 
v_str_6125_ = lean_ctor_get(v_x_6111_, 1);
v_str_6126_ = lean_ctor_get(v_pre_6112_, 1);
v_str_6127_ = lean_ctor_get(v_pre_6113_, 1);
v___x_6128_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__4));
v___x_6129_ = lean_string_dec_eq(v_str_6127_, v___x_6128_);
if (v___x_6129_ == 0)
{
return v___x_6129_;
}
else
{
lean_object* v___x_6130_; uint8_t v___x_6131_; 
v___x_6130_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__5));
v___x_6131_ = lean_string_dec_eq(v_str_6126_, v___x_6130_);
if (v___x_6131_ == 0)
{
return v___x_6131_;
}
else
{
lean_object* v___x_6132_; uint8_t v___x_6133_; 
v___x_6132_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__6));
v___x_6133_ = lean_string_dec_eq(v_str_6125_, v___x_6132_);
if (v___x_6133_ == 0)
{
return v___x_6133_;
}
else
{
return v_suppressElabErrors_6110_;
}
}
}
}
else
{
uint8_t v___x_6134_; 
v___x_6134_ = 0;
return v___x_6134_;
}
}
default: 
{
uint8_t v___x_6135_; 
v___x_6135_ = 0;
return v___x_6135_;
}
}
}
case 0:
{
lean_object* v_str_6136_; lean_object* v___x_6137_; uint8_t v___x_6138_; 
v_str_6136_ = lean_ctor_get(v_x_6111_, 1);
v___x_6137_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__7));
v___x_6138_ = lean_string_dec_eq(v_str_6136_, v___x_6137_);
if (v___x_6138_ == 0)
{
return v___x_6138_;
}
else
{
return v_suppressElabErrors_6110_;
}
}
default: 
{
uint8_t v___x_6139_; 
v___x_6139_ = 0;
return v___x_6139_;
}
}
}
else
{
uint8_t v___x_6140_; 
v___x_6140_ = 0;
return v___x_6140_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___boxed(lean_object* v_suppressElabErrors_6141_, lean_object* v_x_6142_){
_start:
{
uint8_t v_suppressElabErrors_boxed_6143_; uint8_t v_res_6144_; lean_object* v_r_6145_; 
v_suppressElabErrors_boxed_6143_ = lean_unbox(v_suppressElabErrors_6141_);
v_res_6144_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0(v_suppressElabErrors_boxed_6143_, v_x_6142_);
lean_dec(v_x_6142_);
v_r_6145_ = lean_box(v_res_6144_);
return v_r_6145_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9(lean_object* v_opts_6146_, lean_object* v_opt_6147_){
_start:
{
lean_object* v_name_6148_; lean_object* v_defValue_6149_; lean_object* v_map_6150_; lean_object* v___x_6151_; 
v_name_6148_ = lean_ctor_get(v_opt_6147_, 0);
v_defValue_6149_ = lean_ctor_get(v_opt_6147_, 1);
v_map_6150_ = lean_ctor_get(v_opts_6146_, 0);
v___x_6151_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_6150_, v_name_6148_);
if (lean_obj_tag(v___x_6151_) == 0)
{
uint8_t v___x_6152_; 
v___x_6152_ = lean_unbox(v_defValue_6149_);
return v___x_6152_;
}
else
{
lean_object* v_val_6153_; 
v_val_6153_ = lean_ctor_get(v___x_6151_, 0);
lean_inc(v_val_6153_);
lean_dec_ref_known(v___x_6151_, 1);
if (lean_obj_tag(v_val_6153_) == 1)
{
uint8_t v_v_6154_; 
v_v_6154_ = lean_ctor_get_uint8(v_val_6153_, 0);
lean_dec_ref_known(v_val_6153_, 0);
return v_v_6154_;
}
else
{
uint8_t v___x_6155_; 
lean_dec(v_val_6153_);
v___x_6155_ = lean_unbox(v_defValue_6149_);
return v___x_6155_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9___boxed(lean_object* v_opts_6156_, lean_object* v_opt_6157_){
_start:
{
uint8_t v_res_6158_; lean_object* v_r_6159_; 
v_res_6158_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9(v_opts_6156_, v_opt_6157_);
lean_dec_ref(v_opt_6157_);
lean_dec_ref(v_opts_6156_);
v_r_6159_ = lean_box(v_res_6158_);
return v_r_6159_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7(lean_object* v_ref_6161_, lean_object* v_msgData_6162_, uint8_t v_severity_6163_, uint8_t v_isSilent_6164_, lean_object* v___y_6165_, lean_object* v___y_6166_, lean_object* v___y_6167_, lean_object* v___y_6168_){
_start:
{
uint8_t v___y_6171_; lean_object* v___y_6172_; lean_object* v___y_6173_; lean_object* v___y_6174_; lean_object* v___y_6175_; uint8_t v___y_6176_; lean_object* v___y_6177_; lean_object* v_toCold_6178_; lean_object* v___y_6179_; lean_object* v___y_6208_; lean_object* v___y_6209_; uint8_t v___y_6210_; uint8_t v___y_6211_; lean_object* v___y_6212_; lean_object* v___y_6213_; uint8_t v___y_6214_; lean_object* v___y_6215_; lean_object* v___y_6235_; uint8_t v___y_6236_; lean_object* v___y_6237_; uint8_t v___y_6238_; lean_object* v___y_6239_; uint8_t v___y_6240_; lean_object* v___y_6241_; uint8_t v___y_6245_; uint8_t v___y_6246_; uint8_t v___x_6256_; uint8_t v___y_6258_; uint8_t v___x_6264_; 
v___x_6256_ = 2;
v___x_6264_ = l_Lean_instBEqMessageSeverity_beq(v_severity_6163_, v___x_6256_);
if (v___x_6264_ == 0)
{
v___y_6258_ = v___x_6264_;
goto v___jp_6257_;
}
else
{
uint8_t v___x_6265_; 
lean_inc_ref(v_msgData_6162_);
v___x_6265_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_6162_);
if (v___x_6265_ == 0)
{
v___y_6258_ = v___x_6265_;
goto v___jp_6257_;
}
else
{
lean_object* v___x_6266_; lean_object* v___x_6267_; 
lean_dec_ref(v_msgData_6162_);
v___x_6266_ = lean_box(0);
v___x_6267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6267_, 0, v___x_6266_);
return v___x_6267_;
}
}
v___jp_6170_:
{
lean_object* v_currNamespace_6180_; lean_object* v_openDecls_6181_; lean_object* v___x_6182_; lean_object* v___x_6183_; lean_object* v___x_6184_; lean_object* v___x_6185_; lean_object* v_env_6186_; lean_object* v_nextMacroScope_6187_; lean_object* v_ngen_6188_; lean_object* v_auxDeclNGen_6189_; lean_object* v_traceState_6190_; lean_object* v_cache_6191_; lean_object* v_recordedDeps_6192_; lean_object* v_messages_6193_; lean_object* v_infoState_6194_; lean_object* v_snapshotTasks_6195_; lean_object* v___x_6197_; uint8_t v_isShared_6198_; uint8_t v_isSharedCheck_6206_; 
v_currNamespace_6180_ = lean_ctor_get(v_toCold_6178_, 4);
v_openDecls_6181_ = lean_ctor_get(v_toCold_6178_, 5);
lean_inc(v_openDecls_6181_);
lean_inc(v_currNamespace_6180_);
v___x_6182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6182_, 0, v_currNamespace_6180_);
lean_ctor_set(v___x_6182_, 1, v_openDecls_6181_);
v___x_6183_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6183_, 0, v___x_6182_);
lean_ctor_set(v___x_6183_, 1, v___y_6177_);
lean_inc_ref(v___y_6175_);
lean_inc_ref(v___y_6173_);
v___x_6184_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_6184_, 0, v___y_6173_);
lean_ctor_set(v___x_6184_, 1, v___y_6172_);
lean_ctor_set(v___x_6184_, 2, v___y_6174_);
lean_ctor_set(v___x_6184_, 3, v___y_6175_);
lean_ctor_set(v___x_6184_, 4, v___x_6183_);
lean_ctor_set_uint8(v___x_6184_, sizeof(void*)*5, v___y_6171_);
lean_ctor_set_uint8(v___x_6184_, sizeof(void*)*5 + 1, v___y_6176_);
lean_ctor_set_uint8(v___x_6184_, sizeof(void*)*5 + 2, v_isSilent_6164_);
v___x_6185_ = lean_st_ref_take(v___y_6179_);
v_env_6186_ = lean_ctor_get(v___x_6185_, 0);
v_nextMacroScope_6187_ = lean_ctor_get(v___x_6185_, 1);
v_ngen_6188_ = lean_ctor_get(v___x_6185_, 2);
v_auxDeclNGen_6189_ = lean_ctor_get(v___x_6185_, 3);
v_traceState_6190_ = lean_ctor_get(v___x_6185_, 4);
v_cache_6191_ = lean_ctor_get(v___x_6185_, 5);
v_recordedDeps_6192_ = lean_ctor_get(v___x_6185_, 6);
v_messages_6193_ = lean_ctor_get(v___x_6185_, 7);
v_infoState_6194_ = lean_ctor_get(v___x_6185_, 8);
v_snapshotTasks_6195_ = lean_ctor_get(v___x_6185_, 9);
v_isSharedCheck_6206_ = !lean_is_exclusive(v___x_6185_);
if (v_isSharedCheck_6206_ == 0)
{
v___x_6197_ = v___x_6185_;
v_isShared_6198_ = v_isSharedCheck_6206_;
goto v_resetjp_6196_;
}
else
{
lean_inc(v_snapshotTasks_6195_);
lean_inc(v_infoState_6194_);
lean_inc(v_messages_6193_);
lean_inc(v_recordedDeps_6192_);
lean_inc(v_cache_6191_);
lean_inc(v_traceState_6190_);
lean_inc(v_auxDeclNGen_6189_);
lean_inc(v_ngen_6188_);
lean_inc(v_nextMacroScope_6187_);
lean_inc(v_env_6186_);
lean_dec(v___x_6185_);
v___x_6197_ = lean_box(0);
v_isShared_6198_ = v_isSharedCheck_6206_;
goto v_resetjp_6196_;
}
v_resetjp_6196_:
{
lean_object* v___x_6199_; lean_object* v___x_6200_; lean_object* v___x_6202_; 
v___x_6199_ = lean_box(0);
v___x_6200_ = l_Lean_MessageLog_add(v___x_6184_, v_messages_6193_);
if (v_isShared_6198_ == 0)
{
lean_ctor_set(v___x_6197_, 7, v___x_6200_);
v___x_6202_ = v___x_6197_;
goto v_reusejp_6201_;
}
else
{
lean_object* v_reuseFailAlloc_6205_; 
v_reuseFailAlloc_6205_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6205_, 0, v_env_6186_);
lean_ctor_set(v_reuseFailAlloc_6205_, 1, v_nextMacroScope_6187_);
lean_ctor_set(v_reuseFailAlloc_6205_, 2, v_ngen_6188_);
lean_ctor_set(v_reuseFailAlloc_6205_, 3, v_auxDeclNGen_6189_);
lean_ctor_set(v_reuseFailAlloc_6205_, 4, v_traceState_6190_);
lean_ctor_set(v_reuseFailAlloc_6205_, 5, v_cache_6191_);
lean_ctor_set(v_reuseFailAlloc_6205_, 6, v_recordedDeps_6192_);
lean_ctor_set(v_reuseFailAlloc_6205_, 7, v___x_6200_);
lean_ctor_set(v_reuseFailAlloc_6205_, 8, v_infoState_6194_);
lean_ctor_set(v_reuseFailAlloc_6205_, 9, v_snapshotTasks_6195_);
v___x_6202_ = v_reuseFailAlloc_6205_;
goto v_reusejp_6201_;
}
v_reusejp_6201_:
{
lean_object* v___x_6203_; lean_object* v___x_6204_; 
v___x_6203_ = lean_st_ref_put(v___y_6179_, v___x_6202_);
v___x_6204_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6204_, 0, v___x_6199_);
return v___x_6204_;
}
}
}
v___jp_6207_:
{
lean_object* v_fileName_6216_; lean_object* v_fileMap_6217_; lean_object* v___x_6218_; lean_object* v___x_6219_; lean_object* v_a_6220_; lean_object* v___x_6222_; uint8_t v_isShared_6223_; uint8_t v_isSharedCheck_6233_; 
v_fileName_6216_ = lean_ctor_get(v___y_6212_, 0);
v_fileMap_6217_ = lean_ctor_get(v___y_6212_, 1);
v___x_6218_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_6162_);
v___x_6219_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0(v___x_6218_, v___y_6165_, v___y_6166_, v___y_6167_, v___y_6168_);
v_a_6220_ = lean_ctor_get(v___x_6219_, 0);
v_isSharedCheck_6233_ = !lean_is_exclusive(v___x_6219_);
if (v_isSharedCheck_6233_ == 0)
{
v___x_6222_ = v___x_6219_;
v_isShared_6223_ = v_isSharedCheck_6233_;
goto v_resetjp_6221_;
}
else
{
lean_inc(v_a_6220_);
lean_dec(v___x_6219_);
v___x_6222_ = lean_box(0);
v_isShared_6223_ = v_isSharedCheck_6233_;
goto v_resetjp_6221_;
}
v_resetjp_6221_:
{
lean_object* v___x_6224_; lean_object* v___x_6225_; lean_object* v___x_6226_; lean_object* v___x_6227_; 
lean_inc_ref_n(v_fileMap_6217_, 2);
v___x_6224_ = l_Lean_FileMap_toPosition(v_fileMap_6217_, v___y_6213_);
lean_dec(v___y_6213_);
v___x_6225_ = l_Lean_FileMap_toPosition(v_fileMap_6217_, v___y_6215_);
lean_dec(v___y_6215_);
v___x_6226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6226_, 0, v___x_6225_);
v___x_6227_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___closed__0));
if (v___y_6211_ == 0)
{
lean_del_object(v___x_6222_);
lean_dec_ref(v___y_6208_);
v___y_6171_ = v___y_6210_;
v___y_6172_ = v___x_6224_;
v___y_6173_ = v_fileName_6216_;
v___y_6174_ = v___x_6226_;
v___y_6175_ = v___x_6227_;
v___y_6176_ = v___y_6214_;
v___y_6177_ = v_a_6220_;
v_toCold_6178_ = v___y_6209_;
v___y_6179_ = v___y_6168_;
goto v___jp_6170_;
}
else
{
uint8_t v___x_6228_; 
lean_inc(v_a_6220_);
v___x_6228_ = l_Lean_MessageData_hasTag(v___y_6208_, v_a_6220_);
if (v___x_6228_ == 0)
{
lean_object* v___x_6229_; lean_object* v___x_6231_; 
lean_dec_ref_known(v___x_6226_, 1);
lean_dec_ref(v___x_6224_);
lean_dec(v_a_6220_);
v___x_6229_ = lean_box(0);
if (v_isShared_6223_ == 0)
{
lean_ctor_set(v___x_6222_, 0, v___x_6229_);
v___x_6231_ = v___x_6222_;
goto v_reusejp_6230_;
}
else
{
lean_object* v_reuseFailAlloc_6232_; 
v_reuseFailAlloc_6232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6232_, 0, v___x_6229_);
v___x_6231_ = v_reuseFailAlloc_6232_;
goto v_reusejp_6230_;
}
v_reusejp_6230_:
{
return v___x_6231_;
}
}
else
{
lean_del_object(v___x_6222_);
v___y_6171_ = v___y_6210_;
v___y_6172_ = v___x_6224_;
v___y_6173_ = v_fileName_6216_;
v___y_6174_ = v___x_6226_;
v___y_6175_ = v___x_6227_;
v___y_6176_ = v___y_6214_;
v___y_6177_ = v_a_6220_;
v_toCold_6178_ = v___y_6209_;
v___y_6179_ = v___y_6168_;
goto v___jp_6170_;
}
}
}
}
v___jp_6234_:
{
lean_object* v___x_6242_; 
v___x_6242_ = l_Lean_Syntax_getTailPos_x3f(v___y_6239_, v___y_6238_);
lean_dec(v___y_6239_);
if (lean_obj_tag(v___x_6242_) == 0)
{
lean_inc(v___y_6241_);
v___y_6208_ = v___y_6235_;
v___y_6209_ = v___y_6237_;
v___y_6210_ = v___y_6238_;
v___y_6211_ = v___y_6236_;
v___y_6212_ = v___y_6237_;
v___y_6213_ = v___y_6241_;
v___y_6214_ = v___y_6240_;
v___y_6215_ = v___y_6241_;
goto v___jp_6207_;
}
else
{
lean_object* v_val_6243_; 
v_val_6243_ = lean_ctor_get(v___x_6242_, 0);
lean_inc(v_val_6243_);
lean_dec_ref_known(v___x_6242_, 1);
v___y_6208_ = v___y_6235_;
v___y_6209_ = v___y_6237_;
v___y_6210_ = v___y_6238_;
v___y_6211_ = v___y_6236_;
v___y_6212_ = v___y_6237_;
v___y_6213_ = v___y_6241_;
v___y_6214_ = v___y_6240_;
v___y_6215_ = v_val_6243_;
goto v___jp_6207_;
}
}
v___jp_6244_:
{
lean_object* v_toCold_6247_; lean_object* v_ref_6248_; uint8_t v_suppressElabErrors_6249_; lean_object* v___x_6250_; lean_object* v___f_6251_; lean_object* v_ref_6252_; lean_object* v___x_6253_; 
v_toCold_6247_ = lean_ctor_get(v___y_6167_, 0);
v_ref_6248_ = lean_ctor_get(v___y_6167_, 2);
v_suppressElabErrors_6249_ = lean_ctor_get_uint8(v___y_6167_, sizeof(void*)*3 + 2);
v___x_6250_ = lean_box(v_suppressElabErrors_6249_);
v___f_6251_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___boxed), 2, 1);
lean_closure_set(v___f_6251_, 0, v___x_6250_);
v_ref_6252_ = l_Lean_replaceRef(v_ref_6161_, v_ref_6248_);
v___x_6253_ = l_Lean_Syntax_getPos_x3f(v_ref_6252_, v___y_6245_);
if (lean_obj_tag(v___x_6253_) == 0)
{
lean_object* v___x_6254_; 
v___x_6254_ = lean_unsigned_to_nat(0u);
v___y_6235_ = v___f_6251_;
v___y_6236_ = v_suppressElabErrors_6249_;
v___y_6237_ = v_toCold_6247_;
v___y_6238_ = v___y_6245_;
v___y_6239_ = v_ref_6252_;
v___y_6240_ = v___y_6246_;
v___y_6241_ = v___x_6254_;
goto v___jp_6234_;
}
else
{
lean_object* v_val_6255_; 
v_val_6255_ = lean_ctor_get(v___x_6253_, 0);
lean_inc(v_val_6255_);
lean_dec_ref_known(v___x_6253_, 1);
v___y_6235_ = v___f_6251_;
v___y_6236_ = v_suppressElabErrors_6249_;
v___y_6237_ = v_toCold_6247_;
v___y_6238_ = v___y_6245_;
v___y_6239_ = v_ref_6252_;
v___y_6240_ = v___y_6246_;
v___y_6241_ = v_val_6255_;
goto v___jp_6234_;
}
}
v___jp_6257_:
{
uint8_t v___x_6259_; uint8_t v___x_6260_; 
v___x_6259_ = 1;
v___x_6260_ = l_Lean_instBEqMessageSeverity_beq(v_severity_6163_, v___x_6259_);
if (v___x_6260_ == 0)
{
v___y_6245_ = v___y_6258_;
v___y_6246_ = v_severity_6163_;
goto v___jp_6244_;
}
else
{
lean_object* v___x_6261_; lean_object* v___x_6262_; uint8_t v___x_6263_; 
v___x_6261_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_6167_);
v___x_6262_ = l_Lean_warningAsError;
v___x_6263_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9(v___x_6261_, v___x_6262_);
lean_dec_ref(v___x_6261_);
if (v___x_6263_ == 0)
{
v___y_6245_ = v___y_6258_;
v___y_6246_ = v_severity_6163_;
goto v___jp_6244_;
}
else
{
v___y_6245_ = v___y_6258_;
v___y_6246_ = v___x_6256_;
goto v___jp_6244_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___boxed(lean_object* v_ref_6268_, lean_object* v_msgData_6269_, lean_object* v_severity_6270_, lean_object* v_isSilent_6271_, lean_object* v___y_6272_, lean_object* v___y_6273_, lean_object* v___y_6274_, lean_object* v___y_6275_, lean_object* v___y_6276_){
_start:
{
uint8_t v_severity_boxed_6277_; uint8_t v_isSilent_boxed_6278_; lean_object* v_res_6279_; 
v_severity_boxed_6277_ = lean_unbox(v_severity_6270_);
v_isSilent_boxed_6278_ = lean_unbox(v_isSilent_6271_);
v_res_6279_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7(v_ref_6268_, v_msgData_6269_, v_severity_boxed_6277_, v_isSilent_boxed_6278_, v___y_6272_, v___y_6273_, v___y_6274_, v___y_6275_);
lean_dec(v___y_6275_);
lean_dec_ref(v___y_6274_);
lean_dec(v___y_6273_);
lean_dec_ref(v___y_6272_);
lean_dec(v_ref_6268_);
return v_res_6279_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3(lean_object* v_msgData_6280_, uint8_t v_severity_6281_, uint8_t v_isSilent_6282_, lean_object* v___y_6283_, lean_object* v___y_6284_, lean_object* v___y_6285_, lean_object* v___y_6286_){
_start:
{
lean_object* v_ref_6288_; lean_object* v___x_6289_; 
v_ref_6288_ = lean_ctor_get(v___y_6285_, 2);
v___x_6289_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7(v_ref_6288_, v_msgData_6280_, v_severity_6281_, v_isSilent_6282_, v___y_6283_, v___y_6284_, v___y_6285_, v___y_6286_);
return v___x_6289_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_msgData_6290_, lean_object* v_severity_6291_, lean_object* v_isSilent_6292_, lean_object* v___y_6293_, lean_object* v___y_6294_, lean_object* v___y_6295_, lean_object* v___y_6296_, lean_object* v___y_6297_){
_start:
{
uint8_t v_severity_boxed_6298_; uint8_t v_isSilent_boxed_6299_; lean_object* v_res_6300_; 
v_severity_boxed_6298_ = lean_unbox(v_severity_6291_);
v_isSilent_boxed_6299_ = lean_unbox(v_isSilent_6292_);
v_res_6300_ = l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3(v_msgData_6290_, v_severity_boxed_6298_, v_isSilent_boxed_6299_, v___y_6293_, v___y_6294_, v___y_6295_, v___y_6296_);
lean_dec(v___y_6296_);
lean_dec_ref(v___y_6295_);
lean_dec(v___y_6294_);
lean_dec_ref(v___y_6293_);
return v_res_6300_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2(lean_object* v_msgData_6301_, lean_object* v___y_6302_, lean_object* v___y_6303_, lean_object* v___y_6304_, lean_object* v___y_6305_){
_start:
{
uint8_t v___x_6307_; uint8_t v___x_6308_; lean_object* v___x_6309_; 
v___x_6307_ = 2;
v___x_6308_ = 0;
v___x_6309_ = l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3(v_msgData_6301_, v___x_6307_, v___x_6308_, v___y_6302_, v___y_6303_, v___y_6304_, v___y_6305_);
return v___x_6309_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2___boxed(lean_object* v_msgData_6310_, lean_object* v___y_6311_, lean_object* v___y_6312_, lean_object* v___y_6313_, lean_object* v___y_6314_, lean_object* v___y_6315_){
_start:
{
lean_object* v_res_6316_; 
v_res_6316_ = l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2(v_msgData_6310_, v___y_6311_, v___y_6312_, v___y_6313_, v___y_6314_);
lean_dec(v___y_6314_);
lean_dec_ref(v___y_6313_);
lean_dec(v___y_6312_);
lean_dec_ref(v___y_6311_);
return v_res_6316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0(lean_object* v_f_6317_, lean_object* v___y_6318_, lean_object* v___y_6319_, lean_object* v___y_6320_, lean_object* v___y_6321_){
_start:
{
lean_object* v_module_6323_; lean_object* v_const_6324_; lean_object* v_exception_6325_; lean_object* v___x_6326_; lean_object* v___x_6327_; lean_object* v___x_6328_; lean_object* v___x_6329_; lean_object* v___x_6330_; lean_object* v___x_6331_; lean_object* v___x_6332_; lean_object* v___x_6333_; lean_object* v___x_6334_; lean_object* v___x_6335_; lean_object* v___x_6336_; lean_object* v___x_6337_; 
v_module_6323_ = lean_ctor_get(v_f_6317_, 0);
lean_inc(v_module_6323_);
v_const_6324_ = lean_ctor_get(v_f_6317_, 1);
lean_inc(v_const_6324_);
v_exception_6325_ = lean_ctor_get(v_f_6317_, 2);
lean_inc_ref(v_exception_6325_);
lean_dec_ref(v_f_6317_);
v___x_6326_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1);
v___x_6327_ = l_Lean_MessageData_ofName(v_const_6324_);
v___x_6328_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6328_, 0, v___x_6326_);
lean_ctor_set(v___x_6328_, 1, v___x_6327_);
v___x_6329_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3);
v___x_6330_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6330_, 0, v___x_6328_);
lean_ctor_set(v___x_6330_, 1, v___x_6329_);
v___x_6331_ = l_Lean_MessageData_ofName(v_module_6323_);
v___x_6332_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6332_, 0, v___x_6330_);
lean_ctor_set(v___x_6332_, 1, v___x_6331_);
v___x_6333_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5);
v___x_6334_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6334_, 0, v___x_6332_);
lean_ctor_set(v___x_6334_, 1, v___x_6333_);
v___x_6335_ = l_Lean_Exception_toMessageData(v_exception_6325_);
lean_dec_ref(v_exception_6325_);
v___x_6336_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6336_, 0, v___x_6334_);
lean_ctor_set(v___x_6336_, 1, v___x_6335_);
v___x_6337_ = l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2(v___x_6336_, v___y_6318_, v___y_6319_, v___y_6320_, v___y_6321_);
return v___x_6337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0___boxed(lean_object* v_f_6338_, lean_object* v___y_6339_, lean_object* v___y_6340_, lean_object* v___y_6341_, lean_object* v___y_6342_, lean_object* v___y_6343_){
_start:
{
lean_object* v_res_6344_; 
v_res_6344_ = l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0(v_f_6338_, v___y_6339_, v___y_6340_, v___y_6341_, v___y_6342_);
lean_dec(v___y_6342_);
lean_dec_ref(v___y_6341_);
lean_dec(v___y_6340_);
lean_dec_ref(v___y_6339_);
return v_res_6344_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__3(lean_object* v_as_6345_, size_t v_i_6346_, size_t v_stop_6347_, lean_object* v_b_6348_, lean_object* v___y_6349_, lean_object* v___y_6350_, lean_object* v___y_6351_, lean_object* v___y_6352_){
_start:
{
uint8_t v___x_6354_; 
v___x_6354_ = lean_usize_dec_eq(v_i_6346_, v_stop_6347_);
if (v___x_6354_ == 0)
{
lean_object* v___x_6355_; lean_object* v___x_6356_; 
v___x_6355_ = lean_array_uget_borrowed(v_as_6345_, v_i_6346_);
lean_inc(v___x_6355_);
v___x_6356_ = l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0(v___x_6355_, v___y_6349_, v___y_6350_, v___y_6351_, v___y_6352_);
if (lean_obj_tag(v___x_6356_) == 0)
{
lean_object* v_a_6357_; size_t v___x_6358_; size_t v___x_6359_; 
v_a_6357_ = lean_ctor_get(v___x_6356_, 0);
lean_inc(v_a_6357_);
lean_dec_ref_known(v___x_6356_, 1);
v___x_6358_ = ((size_t)1ULL);
v___x_6359_ = lean_usize_add(v_i_6346_, v___x_6358_);
v_i_6346_ = v___x_6359_;
v_b_6348_ = v_a_6357_;
goto _start;
}
else
{
return v___x_6356_;
}
}
else
{
lean_object* v___x_6361_; 
v___x_6361_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6361_, 0, v_b_6348_);
return v___x_6361_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__3___boxed(lean_object* v_as_6362_, lean_object* v_i_6363_, lean_object* v_stop_6364_, lean_object* v_b_6365_, lean_object* v___y_6366_, lean_object* v___y_6367_, lean_object* v___y_6368_, lean_object* v___y_6369_, lean_object* v___y_6370_){
_start:
{
size_t v_i_boxed_6371_; size_t v_stop_boxed_6372_; lean_object* v_res_6373_; 
v_i_boxed_6371_ = lean_unbox_usize(v_i_6363_);
lean_dec(v_i_6363_);
v_stop_boxed_6372_ = lean_unbox_usize(v_stop_6364_);
lean_dec(v_stop_6364_);
v_res_6373_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__3(v_as_6362_, v_i_boxed_6371_, v_stop_boxed_6372_, v_b_6365_, v___y_6366_, v___y_6367_, v___y_6368_, v___y_6369_);
lean_dec(v___y_6369_);
lean_dec_ref(v___y_6368_);
lean_dec(v___y_6367_);
lean_dec_ref(v___y_6366_);
lean_dec_ref(v_as_6362_);
return v_res_6373_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg(lean_object* v_as_6374_, size_t v_i_6375_, size_t v_stop_6376_, lean_object* v_b_6377_){
_start:
{
uint8_t v___x_6378_; 
v___x_6378_ = lean_usize_dec_eq(v_i_6375_, v_stop_6376_);
if (v___x_6378_ == 0)
{
lean_object* v___x_6379_; lean_object* v___x_6380_; lean_object* v___x_6381_; size_t v___x_6382_; size_t v___x_6383_; 
v___x_6379_ = lean_array_uget_borrowed(v_as_6374_, v_i_6375_);
lean_inc(v___x_6379_);
v___x_6380_ = lean_task_get_own(v___x_6379_);
v___x_6381_ = l_Lean_Meta_LazyDiscrTree_InitResults_append___redArg(v_b_6377_, v___x_6380_);
v___x_6382_ = ((size_t)1ULL);
v___x_6383_ = lean_usize_add(v_i_6375_, v___x_6382_);
v_i_6375_ = v___x_6383_;
v_b_6377_ = v___x_6381_;
goto _start;
}
else
{
return v_b_6377_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_as_6385_, lean_object* v_i_6386_, lean_object* v_stop_6387_, lean_object* v_b_6388_){
_start:
{
size_t v_i_boxed_6389_; size_t v_stop_boxed_6390_; lean_object* v_res_6391_; 
v_i_boxed_6389_ = lean_unbox_usize(v_i_6386_);
lean_dec(v_i_6386_);
v_stop_boxed_6390_ = lean_unbox_usize(v_stop_6387_);
lean_dec(v_stop_6387_);
v_res_6391_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg(v_as_6385_, v_i_boxed_6389_, v_stop_boxed_6390_, v_b_6388_);
lean_dec_ref(v_as_6385_);
return v_res_6391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg(lean_object* v_z_6392_, lean_object* v_tasks_6393_){
_start:
{
lean_object* v___x_6394_; lean_object* v___x_6395_; uint8_t v___x_6396_; 
v___x_6394_ = lean_unsigned_to_nat(0u);
v___x_6395_ = lean_array_get_size(v_tasks_6393_);
v___x_6396_ = lean_nat_dec_lt(v___x_6394_, v___x_6395_);
if (v___x_6396_ == 0)
{
return v_z_6392_;
}
else
{
size_t v___x_6397_; size_t v___x_6398_; lean_object* v___x_6399_; 
v___x_6397_ = ((size_t)0ULL);
v___x_6398_ = lean_usize_of_nat(v___x_6395_);
v___x_6399_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg(v_tasks_6393_, v___x_6397_, v___x_6398_, v_z_6392_);
return v___x_6399_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg___boxed(lean_object* v_z_6400_, lean_object* v_tasks_6401_){
_start:
{
lean_object* v_res_6402_; 
v_res_6402_ = l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg(v_z_6400_, v_tasks_6401_);
lean_dec_ref(v_tasks_6401_);
return v_res_6402_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_6403_; lean_object* v___x_6404_; lean_object* v___x_6405_; 
v___x_6403_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___closed__0));
v___x_6404_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_6405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6405_, 0, v___x_6404_);
lean_ctor_set(v___x_6405_, 1, v___x_6403_);
return v___x_6405_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_6406_; lean_object* v___x_6407_; lean_object* v___x_6408_; 
v___x_6406_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___closed__0));
v___x_6407_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__0);
v___x_6408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6408_, 0, v___x_6407_);
lean_ctor_set(v___x_6408_, 1, v___x_6406_);
return v___x_6408_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg(lean_object* v_cctx_6409_, lean_object* v_ngen_6410_, lean_object* v_env_6411_, lean_object* v_act_6412_, lean_object* v_constantsPerTask_6413_, lean_object* v___y_6414_, lean_object* v___y_6415_, lean_object* v___y_6416_, lean_object* v___y_6417_){
_start:
{
lean_object* v___x_6419_; lean_object* v_moduleData_6420_; lean_object* v_n_6421_; lean_object* v___x_6422_; lean_object* v___x_6423_; lean_object* v___x_6424_; lean_object* v_a_6425_; lean_object* v___x_6427_; uint8_t v_isShared_6428_; uint8_t v_isSharedCheck_6460_; 
v___x_6419_ = l_Lean_Environment_header(v_env_6411_);
v_moduleData_6420_ = lean_ctor_get(v___x_6419_, 7);
lean_inc_ref(v_moduleData_6420_);
lean_dec_ref(v___x_6419_);
v_n_6421_ = lean_array_get_size(v_moduleData_6420_);
lean_dec_ref(v_moduleData_6420_);
v___x_6422_ = lean_unsigned_to_nat(0u);
v___x_6423_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___closed__0));
v___x_6424_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg(v_cctx_6409_, v_env_6411_, v_act_6412_, v_constantsPerTask_6413_, v_n_6421_, v_ngen_6410_, v___x_6423_, v___x_6422_, v___x_6422_, v___x_6422_);
v_a_6425_ = lean_ctor_get(v___x_6424_, 0);
v_isSharedCheck_6460_ = !lean_is_exclusive(v___x_6424_);
if (v_isSharedCheck_6460_ == 0)
{
v___x_6427_ = v___x_6424_;
v_isShared_6428_ = v_isSharedCheck_6460_;
goto v_resetjp_6426_;
}
else
{
lean_inc(v_a_6425_);
lean_dec(v___x_6424_);
v___x_6427_ = lean_box(0);
v_isShared_6428_ = v_isSharedCheck_6460_;
goto v_resetjp_6426_;
}
v_resetjp_6426_:
{
lean_object* v___x_6429_; lean_object* v_r_6430_; lean_object* v_tree_6431_; lean_object* v_errors_6432_; lean_object* v___x_6433_; uint8_t v___x_6434_; 
v___x_6429_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__1);
v_r_6430_ = l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg(v___x_6429_, v_a_6425_);
lean_dec(v_a_6425_);
v_tree_6431_ = lean_ctor_get(v_r_6430_, 0);
lean_inc_ref(v_tree_6431_);
v_errors_6432_ = lean_ctor_get(v_r_6430_, 1);
lean_inc_ref(v_errors_6432_);
lean_dec_ref(v_r_6430_);
v___x_6433_ = lean_array_get_size(v_errors_6432_);
v___x_6434_ = lean_nat_dec_lt(v___x_6422_, v___x_6433_);
if (v___x_6434_ == 0)
{
lean_object* v___x_6435_; lean_object* v___x_6437_; 
lean_dec_ref(v_errors_6432_);
v___x_6435_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(v_tree_6431_);
if (v_isShared_6428_ == 0)
{
lean_ctor_set(v___x_6427_, 0, v___x_6435_);
v___x_6437_ = v___x_6427_;
goto v_reusejp_6436_;
}
else
{
lean_object* v_reuseFailAlloc_6438_; 
v_reuseFailAlloc_6438_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6438_, 0, v___x_6435_);
v___x_6437_ = v_reuseFailAlloc_6438_;
goto v_reusejp_6436_;
}
v_reusejp_6436_:
{
return v___x_6437_;
}
}
else
{
lean_object* v___x_6439_; size_t v___x_6440_; size_t v___x_6441_; lean_object* v___x_6442_; 
lean_del_object(v___x_6427_);
v___x_6439_ = lean_box(0);
v___x_6440_ = ((size_t)0ULL);
v___x_6441_ = lean_usize_of_nat(v___x_6433_);
v___x_6442_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__3(v_errors_6432_, v___x_6440_, v___x_6441_, v___x_6439_, v___y_6414_, v___y_6415_, v___y_6416_, v___y_6417_);
lean_dec_ref(v_errors_6432_);
if (lean_obj_tag(v___x_6442_) == 0)
{
lean_object* v___x_6444_; uint8_t v_isShared_6445_; uint8_t v_isSharedCheck_6450_; 
v_isSharedCheck_6450_ = !lean_is_exclusive(v___x_6442_);
if (v_isSharedCheck_6450_ == 0)
{
lean_object* v_unused_6451_; 
v_unused_6451_ = lean_ctor_get(v___x_6442_, 0);
lean_dec(v_unused_6451_);
v___x_6444_ = v___x_6442_;
v_isShared_6445_ = v_isSharedCheck_6450_;
goto v_resetjp_6443_;
}
else
{
lean_dec(v___x_6442_);
v___x_6444_ = lean_box(0);
v_isShared_6445_ = v_isSharedCheck_6450_;
goto v_resetjp_6443_;
}
v_resetjp_6443_:
{
lean_object* v___x_6446_; lean_object* v___x_6448_; 
v___x_6446_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(v_tree_6431_);
if (v_isShared_6445_ == 0)
{
lean_ctor_set(v___x_6444_, 0, v___x_6446_);
v___x_6448_ = v___x_6444_;
goto v_reusejp_6447_;
}
else
{
lean_object* v_reuseFailAlloc_6449_; 
v_reuseFailAlloc_6449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6449_, 0, v___x_6446_);
v___x_6448_ = v_reuseFailAlloc_6449_;
goto v_reusejp_6447_;
}
v_reusejp_6447_:
{
return v___x_6448_;
}
}
}
else
{
lean_object* v_a_6452_; lean_object* v___x_6454_; uint8_t v_isShared_6455_; uint8_t v_isSharedCheck_6459_; 
lean_dec_ref(v_tree_6431_);
v_a_6452_ = lean_ctor_get(v___x_6442_, 0);
v_isSharedCheck_6459_ = !lean_is_exclusive(v___x_6442_);
if (v_isSharedCheck_6459_ == 0)
{
v___x_6454_ = v___x_6442_;
v_isShared_6455_ = v_isSharedCheck_6459_;
goto v_resetjp_6453_;
}
else
{
lean_inc(v_a_6452_);
lean_dec(v___x_6442_);
v___x_6454_ = lean_box(0);
v_isShared_6455_ = v_isSharedCheck_6459_;
goto v_resetjp_6453_;
}
v_resetjp_6453_:
{
lean_object* v___x_6457_; 
if (v_isShared_6455_ == 0)
{
v___x_6457_ = v___x_6454_;
goto v_reusejp_6456_;
}
else
{
lean_object* v_reuseFailAlloc_6458_; 
v_reuseFailAlloc_6458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6458_, 0, v_a_6452_);
v___x_6457_ = v_reuseFailAlloc_6458_;
goto v_reusejp_6456_;
}
v_reusejp_6456_:
{
return v___x_6457_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___boxed(lean_object* v_cctx_6461_, lean_object* v_ngen_6462_, lean_object* v_env_6463_, lean_object* v_act_6464_, lean_object* v_constantsPerTask_6465_, lean_object* v___y_6466_, lean_object* v___y_6467_, lean_object* v___y_6468_, lean_object* v___y_6469_, lean_object* v___y_6470_){
_start:
{
lean_object* v_res_6471_; 
v_res_6471_ = l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg(v_cctx_6461_, v_ngen_6462_, v_env_6463_, v_act_6464_, v_constantsPerTask_6465_, v___y_6466_, v___y_6467_, v___y_6468_, v___y_6469_);
lean_dec(v___y_6469_);
lean_dec_ref(v___y_6468_);
lean_dec(v___y_6467_);
lean_dec_ref(v___y_6466_);
lean_dec(v_constantsPerTask_6465_);
return v_res_6471_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___lam__0(lean_object* v_a_6472_, lean_object* v___x_6473_, lean_object* v_addEntry_6474_, lean_object* v_constantsPerTask_6475_, lean_object* v_droppedEntriesRef_6476_, lean_object* v_droppedKeys_6477_, lean_object* v___y_6478_, lean_object* v___y_6479_, lean_object* v___y_6480_, lean_object* v___y_6481_){
_start:
{
lean_object* v___x_6483_; lean_object* v_env_6484_; lean_object* v___x_6485_; lean_object* v___x_6486_; 
v___x_6483_ = lean_st_ref_get(v___y_6481_);
v_env_6484_ = lean_ctor_get(v___x_6483_, 0);
lean_inc_ref(v_env_6484_);
lean_dec(v___x_6483_);
lean_inc_ref(v_a_6472_);
v___x_6485_ = l_Lean_Meta_LazyDiscrTree_createTreeCtx(v_a_6472_);
v___x_6486_ = l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg(v___x_6485_, v___x_6473_, v_env_6484_, v_addEntry_6474_, v_constantsPerTask_6475_, v___y_6478_, v___y_6479_, v___y_6480_, v___y_6481_);
if (lean_obj_tag(v___x_6486_) == 0)
{
if (lean_obj_tag(v_droppedEntriesRef_6476_) == 1)
{
lean_object* v_a_6487_; lean_object* v_val_6488_; lean_object* v___x_6490_; uint8_t v_isShared_6491_; uint8_t v_isSharedCheck_6521_; 
v_a_6487_ = lean_ctor_get(v___x_6486_, 0);
lean_inc(v_a_6487_);
lean_dec_ref_known(v___x_6486_, 1);
v_val_6488_ = lean_ctor_get(v_droppedEntriesRef_6476_, 0);
v_isSharedCheck_6521_ = !lean_is_exclusive(v_droppedEntriesRef_6476_);
if (v_isSharedCheck_6521_ == 0)
{
v___x_6490_ = v_droppedEntriesRef_6476_;
v_isShared_6491_ = v_isSharedCheck_6521_;
goto v_resetjp_6489_;
}
else
{
lean_inc(v_val_6488_);
lean_dec(v_droppedEntriesRef_6476_);
v___x_6490_ = lean_box(0);
v_isShared_6491_ = v_isSharedCheck_6521_;
goto v_resetjp_6489_;
}
v_resetjp_6489_:
{
lean_object* v___x_6492_; 
v___x_6492_ = l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(v_a_6487_, v_droppedKeys_6477_, v___y_6478_, v___y_6479_, v___y_6480_, v___y_6481_);
lean_dec(v_droppedKeys_6477_);
if (lean_obj_tag(v___x_6492_) == 0)
{
lean_object* v_a_6493_; lean_object* v___x_6495_; uint8_t v_isShared_6496_; uint8_t v_isSharedCheck_6512_; 
v_a_6493_ = lean_ctor_get(v___x_6492_, 0);
v_isSharedCheck_6512_ = !lean_is_exclusive(v___x_6492_);
if (v_isSharedCheck_6512_ == 0)
{
v___x_6495_ = v___x_6492_;
v_isShared_6496_ = v_isSharedCheck_6512_;
goto v_resetjp_6494_;
}
else
{
lean_inc(v_a_6493_);
lean_dec(v___x_6492_);
v___x_6495_ = lean_box(0);
v_isShared_6496_ = v_isSharedCheck_6512_;
goto v_resetjp_6494_;
}
v_resetjp_6494_:
{
lean_object* v_fst_6497_; lean_object* v_snd_6498_; lean_object* v___x_6499_; lean_object* v___y_6501_; 
v_fst_6497_ = lean_ctor_get(v_a_6493_, 0);
lean_inc(v_fst_6497_);
v_snd_6498_ = lean_ctor_get(v_a_6493_, 1);
lean_inc(v_snd_6498_);
lean_dec(v_a_6493_);
v___x_6499_ = lean_st_ref_get(v_val_6488_);
if (lean_obj_tag(v___x_6499_) == 0)
{
lean_object* v___x_6510_; 
v___x_6510_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___y_6501_ = v___x_6510_;
goto v___jp_6500_;
}
else
{
lean_object* v_val_6511_; 
v_val_6511_ = lean_ctor_get(v___x_6499_, 0);
lean_inc(v_val_6511_);
lean_dec_ref_known(v___x_6499_, 1);
v___y_6501_ = v_val_6511_;
goto v___jp_6500_;
}
v___jp_6500_:
{
lean_object* v___x_6502_; lean_object* v___x_6504_; 
v___x_6502_ = l_Array_append___redArg(v___y_6501_, v_fst_6497_);
lean_dec(v_fst_6497_);
if (v_isShared_6491_ == 0)
{
lean_ctor_set(v___x_6490_, 0, v___x_6502_);
v___x_6504_ = v___x_6490_;
goto v_reusejp_6503_;
}
else
{
lean_object* v_reuseFailAlloc_6509_; 
v_reuseFailAlloc_6509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6509_, 0, v___x_6502_);
v___x_6504_ = v_reuseFailAlloc_6509_;
goto v_reusejp_6503_;
}
v_reusejp_6503_:
{
lean_object* v___x_6505_; lean_object* v___x_6507_; 
v___x_6505_ = lean_st_ref_swap(v_val_6488_, v___x_6504_);
lean_dec(v_val_6488_);
lean_dec(v___x_6505_);
if (v_isShared_6496_ == 0)
{
lean_ctor_set(v___x_6495_, 0, v_snd_6498_);
v___x_6507_ = v___x_6495_;
goto v_reusejp_6506_;
}
else
{
lean_object* v_reuseFailAlloc_6508_; 
v_reuseFailAlloc_6508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6508_, 0, v_snd_6498_);
v___x_6507_ = v_reuseFailAlloc_6508_;
goto v_reusejp_6506_;
}
v_reusejp_6506_:
{
return v___x_6507_;
}
}
}
}
}
else
{
lean_object* v_a_6513_; lean_object* v___x_6515_; uint8_t v_isShared_6516_; uint8_t v_isSharedCheck_6520_; 
lean_del_object(v___x_6490_);
lean_dec(v_val_6488_);
v_a_6513_ = lean_ctor_get(v___x_6492_, 0);
v_isSharedCheck_6520_ = !lean_is_exclusive(v___x_6492_);
if (v_isSharedCheck_6520_ == 0)
{
v___x_6515_ = v___x_6492_;
v_isShared_6516_ = v_isSharedCheck_6520_;
goto v_resetjp_6514_;
}
else
{
lean_inc(v_a_6513_);
lean_dec(v___x_6492_);
v___x_6515_ = lean_box(0);
v_isShared_6516_ = v_isSharedCheck_6520_;
goto v_resetjp_6514_;
}
v_resetjp_6514_:
{
lean_object* v___x_6518_; 
if (v_isShared_6516_ == 0)
{
v___x_6518_ = v___x_6515_;
goto v_reusejp_6517_;
}
else
{
lean_object* v_reuseFailAlloc_6519_; 
v_reuseFailAlloc_6519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6519_, 0, v_a_6513_);
v___x_6518_ = v_reuseFailAlloc_6519_;
goto v_reusejp_6517_;
}
v_reusejp_6517_:
{
return v___x_6518_;
}
}
}
}
}
else
{
lean_object* v_a_6522_; lean_object* v___x_6523_; 
lean_dec(v_droppedEntriesRef_6476_);
v_a_6522_ = lean_ctor_get(v___x_6486_, 0);
lean_inc(v_a_6522_);
lean_dec_ref_known(v___x_6486_, 1);
v___x_6523_ = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v_a_6522_, v_droppedKeys_6477_, v___y_6478_, v___y_6479_, v___y_6480_, v___y_6481_);
return v___x_6523_;
}
}
else
{
lean_dec(v_droppedKeys_6477_);
lean_dec(v_droppedEntriesRef_6476_);
return v___x_6486_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___lam__0___boxed(lean_object* v_a_6524_, lean_object* v___x_6525_, lean_object* v_addEntry_6526_, lean_object* v_constantsPerTask_6527_, lean_object* v_droppedEntriesRef_6528_, lean_object* v_droppedKeys_6529_, lean_object* v___y_6530_, lean_object* v___y_6531_, lean_object* v___y_6532_, lean_object* v___y_6533_, lean_object* v___y_6534_){
_start:
{
lean_object* v_res_6535_; 
v_res_6535_ = l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___lam__0(v_a_6524_, v___x_6525_, v_addEntry_6526_, v_constantsPerTask_6527_, v_droppedEntriesRef_6528_, v_droppedKeys_6529_, v___y_6530_, v___y_6531_, v___y_6532_, v___y_6533_);
lean_dec(v___y_6533_);
lean_dec_ref(v___y_6532_);
lean_dec(v___y_6531_);
lean_dec_ref(v___y_6530_);
lean_dec(v_constantsPerTask_6527_);
lean_dec_ref(v_a_6524_);
return v_res_6535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg(lean_object* v_ref_6537_, lean_object* v_addEntry_6538_, lean_object* v_droppedKeys_6539_, lean_object* v_constantsPerTask_6540_, lean_object* v_droppedEntriesRef_6541_, lean_object* v_ty_6542_, lean_object* v_a_6543_, lean_object* v_a_6544_, lean_object* v_a_6545_, lean_object* v_a_6546_){
_start:
{
lean_object* v_a_6549_; lean_object* v___x_6571_; lean_object* v_ngen_6572_; lean_object* v_namePrefix_6573_; lean_object* v_idx_6574_; lean_object* v___x_6576_; uint8_t v_isShared_6577_; uint8_t v_isSharedCheck_6620_; 
v___x_6571_ = lean_st_ref_get(v_a_6546_);
v_ngen_6572_ = lean_ctor_get(v___x_6571_, 2);
lean_inc_ref(v_ngen_6572_);
lean_dec(v___x_6571_);
v_namePrefix_6573_ = lean_ctor_get(v_ngen_6572_, 0);
v_idx_6574_ = lean_ctor_get(v_ngen_6572_, 1);
v_isSharedCheck_6620_ = !lean_is_exclusive(v_ngen_6572_);
if (v_isSharedCheck_6620_ == 0)
{
v___x_6576_ = v_ngen_6572_;
v_isShared_6577_ = v_isSharedCheck_6620_;
goto v_resetjp_6575_;
}
else
{
lean_inc(v_idx_6574_);
lean_inc(v_namePrefix_6573_);
lean_dec(v_ngen_6572_);
v___x_6576_ = lean_box(0);
v_isShared_6577_ = v_isSharedCheck_6620_;
goto v_resetjp_6575_;
}
v___jp_6548_:
{
lean_object* v___x_6550_; 
v___x_6550_ = l_Lean_Meta_LazyDiscrTree_getMatch___redArg(v_a_6549_, v_ty_6542_, v_a_6543_, v_a_6544_, v_a_6545_, v_a_6546_);
if (lean_obj_tag(v___x_6550_) == 0)
{
lean_object* v_a_6551_; lean_object* v___x_6553_; uint8_t v_isShared_6554_; uint8_t v_isSharedCheck_6562_; 
v_a_6551_ = lean_ctor_get(v___x_6550_, 0);
v_isSharedCheck_6562_ = !lean_is_exclusive(v___x_6550_);
if (v_isSharedCheck_6562_ == 0)
{
v___x_6553_ = v___x_6550_;
v_isShared_6554_ = v_isSharedCheck_6562_;
goto v_resetjp_6552_;
}
else
{
lean_inc(v_a_6551_);
lean_dec(v___x_6550_);
v___x_6553_ = lean_box(0);
v_isShared_6554_ = v_isSharedCheck_6562_;
goto v_resetjp_6552_;
}
v_resetjp_6552_:
{
lean_object* v_fst_6555_; lean_object* v_snd_6556_; lean_object* v___x_6557_; lean_object* v___x_6558_; lean_object* v___x_6560_; 
v_fst_6555_ = lean_ctor_get(v_a_6551_, 0);
lean_inc(v_fst_6555_);
v_snd_6556_ = lean_ctor_get(v_a_6551_, 1);
lean_inc(v_snd_6556_);
lean_dec(v_a_6551_);
v___x_6557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6557_, 0, v_snd_6556_);
v___x_6558_ = lean_st_ref_swap(v_ref_6537_, v___x_6557_);
lean_dec(v___x_6558_);
if (v_isShared_6554_ == 0)
{
lean_ctor_set(v___x_6553_, 0, v_fst_6555_);
v___x_6560_ = v___x_6553_;
goto v_reusejp_6559_;
}
else
{
lean_object* v_reuseFailAlloc_6561_; 
v_reuseFailAlloc_6561_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6561_, 0, v_fst_6555_);
v___x_6560_ = v_reuseFailAlloc_6561_;
goto v_reusejp_6559_;
}
v_reusejp_6559_:
{
return v___x_6560_;
}
}
}
else
{
lean_object* v_a_6563_; lean_object* v___x_6565_; uint8_t v_isShared_6566_; uint8_t v_isSharedCheck_6570_; 
v_a_6563_ = lean_ctor_get(v___x_6550_, 0);
v_isSharedCheck_6570_ = !lean_is_exclusive(v___x_6550_);
if (v_isSharedCheck_6570_ == 0)
{
v___x_6565_ = v___x_6550_;
v_isShared_6566_ = v_isSharedCheck_6570_;
goto v_resetjp_6564_;
}
else
{
lean_inc(v_a_6563_);
lean_dec(v___x_6550_);
v___x_6565_ = lean_box(0);
v_isShared_6566_ = v_isSharedCheck_6570_;
goto v_resetjp_6564_;
}
v_resetjp_6564_:
{
lean_object* v___x_6568_; 
if (v_isShared_6566_ == 0)
{
v___x_6568_ = v___x_6565_;
goto v_reusejp_6567_;
}
else
{
lean_object* v_reuseFailAlloc_6569_; 
v_reuseFailAlloc_6569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6569_, 0, v_a_6563_);
v___x_6568_ = v_reuseFailAlloc_6569_;
goto v_reusejp_6567_;
}
v_reusejp_6567_:
{
return v___x_6568_;
}
}
}
}
v_resetjp_6575_:
{
lean_object* v___x_6578_; lean_object* v___x_6579_; lean_object* v___x_6581_; 
lean_inc(v_idx_6574_);
lean_inc(v_namePrefix_6573_);
v___x_6578_ = l_Lean_Name_num___override(v_namePrefix_6573_, v_idx_6574_);
v___x_6579_ = lean_unsigned_to_nat(1u);
if (v_isShared_6577_ == 0)
{
lean_ctor_set(v___x_6576_, 1, v___x_6579_);
lean_ctor_set(v___x_6576_, 0, v___x_6578_);
v___x_6581_ = v___x_6576_;
goto v_reusejp_6580_;
}
else
{
lean_object* v_reuseFailAlloc_6619_; 
v_reuseFailAlloc_6619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6619_, 0, v___x_6578_);
lean_ctor_set(v_reuseFailAlloc_6619_, 1, v___x_6579_);
v___x_6581_ = v_reuseFailAlloc_6619_;
goto v_reusejp_6580_;
}
v_reusejp_6580_:
{
lean_object* v___f_6582_; lean_object* v___x_6583_; lean_object* v___x_6584_; lean_object* v___x_6585_; lean_object* v_env_6586_; lean_object* v_nextMacroScope_6587_; lean_object* v_auxDeclNGen_6588_; lean_object* v_traceState_6589_; lean_object* v_cache_6590_; lean_object* v_recordedDeps_6591_; lean_object* v_messages_6592_; lean_object* v_infoState_6593_; lean_object* v_snapshotTasks_6594_; lean_object* v___x_6596_; uint8_t v_isShared_6597_; uint8_t v_isSharedCheck_6617_; 
lean_inc_ref(v_a_6545_);
v___f_6582_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_6582_, 0, v_a_6545_);
lean_closure_set(v___f_6582_, 1, v___x_6581_);
lean_closure_set(v___f_6582_, 2, v_addEntry_6538_);
lean_closure_set(v___f_6582_, 3, v_constantsPerTask_6540_);
lean_closure_set(v___f_6582_, 4, v_droppedEntriesRef_6541_);
lean_closure_set(v___f_6582_, 5, v_droppedKeys_6539_);
v___x_6583_ = lean_nat_add(v_idx_6574_, v___x_6579_);
lean_dec(v_idx_6574_);
v___x_6584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6584_, 0, v_namePrefix_6573_);
lean_ctor_set(v___x_6584_, 1, v___x_6583_);
v___x_6585_ = lean_st_ref_take(v_a_6546_);
v_env_6586_ = lean_ctor_get(v___x_6585_, 0);
v_nextMacroScope_6587_ = lean_ctor_get(v___x_6585_, 1);
v_auxDeclNGen_6588_ = lean_ctor_get(v___x_6585_, 3);
v_traceState_6589_ = lean_ctor_get(v___x_6585_, 4);
v_cache_6590_ = lean_ctor_get(v___x_6585_, 5);
v_recordedDeps_6591_ = lean_ctor_get(v___x_6585_, 6);
v_messages_6592_ = lean_ctor_get(v___x_6585_, 7);
v_infoState_6593_ = lean_ctor_get(v___x_6585_, 8);
v_snapshotTasks_6594_ = lean_ctor_get(v___x_6585_, 9);
v_isSharedCheck_6617_ = !lean_is_exclusive(v___x_6585_);
if (v_isSharedCheck_6617_ == 0)
{
lean_object* v_unused_6618_; 
v_unused_6618_ = lean_ctor_get(v___x_6585_, 2);
lean_dec(v_unused_6618_);
v___x_6596_ = v___x_6585_;
v_isShared_6597_ = v_isSharedCheck_6617_;
goto v_resetjp_6595_;
}
else
{
lean_inc(v_snapshotTasks_6594_);
lean_inc(v_infoState_6593_);
lean_inc(v_messages_6592_);
lean_inc(v_recordedDeps_6591_);
lean_inc(v_cache_6590_);
lean_inc(v_traceState_6589_);
lean_inc(v_auxDeclNGen_6588_);
lean_inc(v_nextMacroScope_6587_);
lean_inc(v_env_6586_);
lean_dec(v___x_6585_);
v___x_6596_ = lean_box(0);
v_isShared_6597_ = v_isSharedCheck_6617_;
goto v_resetjp_6595_;
}
v_resetjp_6595_:
{
lean_object* v___x_6599_; 
if (v_isShared_6597_ == 0)
{
lean_ctor_set(v___x_6596_, 2, v___x_6584_);
v___x_6599_ = v___x_6596_;
goto v_reusejp_6598_;
}
else
{
lean_object* v_reuseFailAlloc_6616_; 
v_reuseFailAlloc_6616_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6616_, 0, v_env_6586_);
lean_ctor_set(v_reuseFailAlloc_6616_, 1, v_nextMacroScope_6587_);
lean_ctor_set(v_reuseFailAlloc_6616_, 2, v___x_6584_);
lean_ctor_set(v_reuseFailAlloc_6616_, 3, v_auxDeclNGen_6588_);
lean_ctor_set(v_reuseFailAlloc_6616_, 4, v_traceState_6589_);
lean_ctor_set(v_reuseFailAlloc_6616_, 5, v_cache_6590_);
lean_ctor_set(v_reuseFailAlloc_6616_, 6, v_recordedDeps_6591_);
lean_ctor_set(v_reuseFailAlloc_6616_, 7, v_messages_6592_);
lean_ctor_set(v_reuseFailAlloc_6616_, 8, v_infoState_6593_);
lean_ctor_set(v_reuseFailAlloc_6616_, 9, v_snapshotTasks_6594_);
v___x_6599_ = v_reuseFailAlloc_6616_;
goto v_reusejp_6598_;
}
v_reusejp_6598_:
{
lean_object* v___x_6600_; lean_object* v___x_6601_; 
v___x_6600_ = lean_st_ref_put(v_a_6546_, v___x_6599_);
v___x_6601_ = lean_st_ref_get(v_ref_6537_);
if (lean_obj_tag(v___x_6601_) == 0)
{
lean_object* v___x_6602_; lean_object* v___x_6603_; lean_object* v___x_6604_; lean_object* v___x_6605_; 
v___x_6602_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_6545_);
v___x_6603_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___closed__0));
v___x_6604_ = lean_box(0);
v___x_6605_ = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(v___x_6603_, v___x_6602_, v___f_6582_, v___x_6604_, v_a_6543_, v_a_6544_, v_a_6545_, v_a_6546_);
lean_dec_ref(v___x_6602_);
if (lean_obj_tag(v___x_6605_) == 0)
{
lean_object* v_a_6606_; 
v_a_6606_ = lean_ctor_get(v___x_6605_, 0);
lean_inc(v_a_6606_);
lean_dec_ref_known(v___x_6605_, 1);
v_a_6549_ = v_a_6606_;
goto v___jp_6548_;
}
else
{
lean_object* v_a_6607_; lean_object* v___x_6609_; uint8_t v_isShared_6610_; uint8_t v_isSharedCheck_6614_; 
lean_dec_ref(v_ty_6542_);
v_a_6607_ = lean_ctor_get(v___x_6605_, 0);
v_isSharedCheck_6614_ = !lean_is_exclusive(v___x_6605_);
if (v_isSharedCheck_6614_ == 0)
{
v___x_6609_ = v___x_6605_;
v_isShared_6610_ = v_isSharedCheck_6614_;
goto v_resetjp_6608_;
}
else
{
lean_inc(v_a_6607_);
lean_dec(v___x_6605_);
v___x_6609_ = lean_box(0);
v_isShared_6610_ = v_isSharedCheck_6614_;
goto v_resetjp_6608_;
}
v_resetjp_6608_:
{
lean_object* v___x_6612_; 
if (v_isShared_6610_ == 0)
{
v___x_6612_ = v___x_6609_;
goto v_reusejp_6611_;
}
else
{
lean_object* v_reuseFailAlloc_6613_; 
v_reuseFailAlloc_6613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6613_, 0, v_a_6607_);
v___x_6612_ = v_reuseFailAlloc_6613_;
goto v_reusejp_6611_;
}
v_reusejp_6611_:
{
return v___x_6612_;
}
}
}
}
else
{
lean_object* v_val_6615_; 
lean_dec_ref(v___f_6582_);
v_val_6615_ = lean_ctor_get(v___x_6601_, 0);
lean_inc(v_val_6615_);
lean_dec_ref_known(v___x_6601_, 1);
v_a_6549_ = v_val_6615_;
goto v___jp_6548_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___boxed(lean_object* v_ref_6621_, lean_object* v_addEntry_6622_, lean_object* v_droppedKeys_6623_, lean_object* v_constantsPerTask_6624_, lean_object* v_droppedEntriesRef_6625_, lean_object* v_ty_6626_, lean_object* v_a_6627_, lean_object* v_a_6628_, lean_object* v_a_6629_, lean_object* v_a_6630_, lean_object* v_a_6631_){
_start:
{
lean_object* v_res_6632_; 
v_res_6632_ = l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg(v_ref_6621_, v_addEntry_6622_, v_droppedKeys_6623_, v_constantsPerTask_6624_, v_droppedEntriesRef_6625_, v_ty_6626_, v_a_6627_, v_a_6628_, v_a_6629_, v_a_6630_);
lean_dec(v_a_6630_);
lean_dec_ref(v_a_6629_);
lean_dec(v_a_6628_);
lean_dec_ref(v_a_6627_);
lean_dec(v_ref_6621_);
return v_res_6632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches(lean_object* v_00_u03b1_6633_, lean_object* v_ref_6634_, lean_object* v_addEntry_6635_, lean_object* v_droppedKeys_6636_, lean_object* v_constantsPerTask_6637_, lean_object* v_droppedEntriesRef_6638_, lean_object* v_ty_6639_, lean_object* v_a_6640_, lean_object* v_a_6641_, lean_object* v_a_6642_, lean_object* v_a_6643_){
_start:
{
lean_object* v___x_6645_; 
v___x_6645_ = l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg(v_ref_6634_, v_addEntry_6635_, v_droppedKeys_6636_, v_constantsPerTask_6637_, v_droppedEntriesRef_6638_, v_ty_6639_, v_a_6640_, v_a_6641_, v_a_6642_, v_a_6643_);
return v___x_6645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___boxed(lean_object* v_00_u03b1_6646_, lean_object* v_ref_6647_, lean_object* v_addEntry_6648_, lean_object* v_droppedKeys_6649_, lean_object* v_constantsPerTask_6650_, lean_object* v_droppedEntriesRef_6651_, lean_object* v_ty_6652_, lean_object* v_a_6653_, lean_object* v_a_6654_, lean_object* v_a_6655_, lean_object* v_a_6656_, lean_object* v_a_6657_){
_start:
{
lean_object* v_res_6658_; 
v_res_6658_ = l_Lean_Meta_LazyDiscrTree_findImportMatches(v_00_u03b1_6646_, v_ref_6647_, v_addEntry_6648_, v_droppedKeys_6649_, v_constantsPerTask_6650_, v_droppedEntriesRef_6651_, v_ty_6652_, v_a_6653_, v_a_6654_, v_a_6655_, v_a_6656_);
lean_dec(v_a_6656_);
lean_dec_ref(v_a_6655_);
lean_dec(v_a_6654_);
lean_dec_ref(v_a_6653_);
lean_dec(v_ref_6647_);
return v_res_6658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0(lean_object* v_00_u03b1_6659_, lean_object* v_cctx_6660_, lean_object* v_ngen_6661_, lean_object* v_env_6662_, lean_object* v_act_6663_, lean_object* v_constantsPerTask_6664_, lean_object* v___y_6665_, lean_object* v___y_6666_, lean_object* v___y_6667_, lean_object* v___y_6668_){
_start:
{
lean_object* v___x_6670_; 
v___x_6670_ = l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg(v_cctx_6660_, v_ngen_6661_, v_env_6662_, v_act_6663_, v_constantsPerTask_6664_, v___y_6665_, v___y_6666_, v___y_6667_, v___y_6668_);
return v___x_6670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___boxed(lean_object* v_00_u03b1_6671_, lean_object* v_cctx_6672_, lean_object* v_ngen_6673_, lean_object* v_env_6674_, lean_object* v_act_6675_, lean_object* v_constantsPerTask_6676_, lean_object* v___y_6677_, lean_object* v___y_6678_, lean_object* v___y_6679_, lean_object* v___y_6680_, lean_object* v___y_6681_){
_start:
{
lean_object* v_res_6682_; 
v_res_6682_ = l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0(v_00_u03b1_6671_, v_cctx_6672_, v_ngen_6673_, v_env_6674_, v_act_6675_, v_constantsPerTask_6676_, v___y_6677_, v___y_6678_, v___y_6679_, v___y_6680_);
lean_dec(v___y_6680_);
lean_dec_ref(v___y_6679_);
lean_dec(v___y_6678_);
lean_dec_ref(v___y_6677_);
lean_dec(v_constantsPerTask_6676_);
return v_res_6682_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1(lean_object* v_00_u03b1_6683_, lean_object* v_cctx_6684_, lean_object* v_env_6685_, lean_object* v_act_6686_, lean_object* v_constantsPerTask_6687_, lean_object* v_n_6688_, lean_object* v_ngen_6689_, lean_object* v_tasks_6690_, lean_object* v_start_6691_, lean_object* v_cnt_6692_, lean_object* v_idx_6693_, lean_object* v___y_6694_, lean_object* v___y_6695_, lean_object* v___y_6696_, lean_object* v___y_6697_){
_start:
{
lean_object* v___x_6699_; 
v___x_6699_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg(v_cctx_6684_, v_env_6685_, v_act_6686_, v_constantsPerTask_6687_, v_n_6688_, v_ngen_6689_, v_tasks_6690_, v_start_6691_, v_cnt_6692_, v_idx_6693_);
return v___x_6699_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___boxed(lean_object* v_00_u03b1_6700_, lean_object* v_cctx_6701_, lean_object* v_env_6702_, lean_object* v_act_6703_, lean_object* v_constantsPerTask_6704_, lean_object* v_n_6705_, lean_object* v_ngen_6706_, lean_object* v_tasks_6707_, lean_object* v_start_6708_, lean_object* v_cnt_6709_, lean_object* v_idx_6710_, lean_object* v___y_6711_, lean_object* v___y_6712_, lean_object* v___y_6713_, lean_object* v___y_6714_, lean_object* v___y_6715_){
_start:
{
lean_object* v_res_6716_; 
v_res_6716_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1(v_00_u03b1_6700_, v_cctx_6701_, v_env_6702_, v_act_6703_, v_constantsPerTask_6704_, v_n_6705_, v_ngen_6706_, v_tasks_6707_, v_start_6708_, v_cnt_6709_, v_idx_6710_, v___y_6711_, v___y_6712_, v___y_6713_, v___y_6714_);
lean_dec(v___y_6714_);
lean_dec_ref(v___y_6713_);
lean_dec(v___y_6712_);
lean_dec_ref(v___y_6711_);
lean_dec(v_constantsPerTask_6704_);
return v_res_6716_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2(lean_object* v_00_u03b1_6717_, lean_object* v_z_6718_, lean_object* v_tasks_6719_){
_start:
{
lean_object* v___x_6720_; 
v___x_6720_ = l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg(v_z_6718_, v_tasks_6719_);
return v___x_6720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___boxed(lean_object* v_00_u03b1_6721_, lean_object* v_z_6722_, lean_object* v_tasks_6723_){
_start:
{
lean_object* v_res_6724_; 
v_res_6724_ = l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2(v_00_u03b1_6721_, v_z_6722_, v_tasks_6723_);
lean_dec_ref(v_tasks_6723_);
return v_res_6724_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5(lean_object* v_00_u03b1_6725_, lean_object* v_as_6726_, size_t v_i_6727_, size_t v_stop_6728_, lean_object* v_b_6729_){
_start:
{
lean_object* v___x_6730_; 
v___x_6730_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg(v_as_6726_, v_i_6727_, v_stop_6728_, v_b_6729_);
return v___x_6730_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b1_6731_, lean_object* v_as_6732_, lean_object* v_i_6733_, lean_object* v_stop_6734_, lean_object* v_b_6735_){
_start:
{
size_t v_i_boxed_6736_; size_t v_stop_boxed_6737_; lean_object* v_res_6738_; 
v_i_boxed_6736_ = lean_unbox_usize(v_i_6733_);
lean_dec(v_i_6733_);
v_stop_boxed_6737_ = lean_unbox_usize(v_stop_6734_);
lean_dec(v_stop_6734_);
v_res_6738_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5(v_00_u03b1_6731_, v_as_6732_, v_i_boxed_6736_, v_stop_boxed_6737_, v_b_6735_);
lean_dec_ref(v_as_6732_);
return v_res_6738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg(lean_object* v___y_6739_){
_start:
{
lean_object* v___x_6741_; lean_object* v_ngen_6742_; lean_object* v_namePrefix_6743_; lean_object* v_idx_6744_; lean_object* v___x_6746_; uint8_t v_isShared_6747_; uint8_t v_isSharedCheck_6775_; 
v___x_6741_ = lean_st_ref_get(v___y_6739_);
v_ngen_6742_ = lean_ctor_get(v___x_6741_, 2);
lean_inc_ref(v_ngen_6742_);
lean_dec(v___x_6741_);
v_namePrefix_6743_ = lean_ctor_get(v_ngen_6742_, 0);
v_idx_6744_ = lean_ctor_get(v_ngen_6742_, 1);
v_isSharedCheck_6775_ = !lean_is_exclusive(v_ngen_6742_);
if (v_isSharedCheck_6775_ == 0)
{
v___x_6746_ = v_ngen_6742_;
v_isShared_6747_ = v_isSharedCheck_6775_;
goto v_resetjp_6745_;
}
else
{
lean_inc(v_idx_6744_);
lean_inc(v_namePrefix_6743_);
lean_dec(v_ngen_6742_);
v___x_6746_ = lean_box(0);
v_isShared_6747_ = v_isSharedCheck_6775_;
goto v_resetjp_6745_;
}
v_resetjp_6745_:
{
lean_object* v___x_6748_; lean_object* v___x_6749_; lean_object* v___x_6751_; 
lean_inc(v_idx_6744_);
lean_inc(v_namePrefix_6743_);
v___x_6748_ = l_Lean_Name_num___override(v_namePrefix_6743_, v_idx_6744_);
v___x_6749_ = lean_unsigned_to_nat(1u);
if (v_isShared_6747_ == 0)
{
lean_ctor_set(v___x_6746_, 1, v___x_6749_);
lean_ctor_set(v___x_6746_, 0, v___x_6748_);
v___x_6751_ = v___x_6746_;
goto v_reusejp_6750_;
}
else
{
lean_object* v_reuseFailAlloc_6774_; 
v_reuseFailAlloc_6774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6774_, 0, v___x_6748_);
lean_ctor_set(v_reuseFailAlloc_6774_, 1, v___x_6749_);
v___x_6751_ = v_reuseFailAlloc_6774_;
goto v_reusejp_6750_;
}
v_reusejp_6750_:
{
lean_object* v___x_6752_; lean_object* v___x_6753_; lean_object* v___x_6754_; lean_object* v_env_6755_; lean_object* v_nextMacroScope_6756_; lean_object* v_auxDeclNGen_6757_; lean_object* v_traceState_6758_; lean_object* v_cache_6759_; lean_object* v_recordedDeps_6760_; lean_object* v_messages_6761_; lean_object* v_infoState_6762_; lean_object* v_snapshotTasks_6763_; lean_object* v___x_6765_; uint8_t v_isShared_6766_; uint8_t v_isSharedCheck_6772_; 
v___x_6752_ = lean_nat_add(v_idx_6744_, v___x_6749_);
lean_dec(v_idx_6744_);
v___x_6753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6753_, 0, v_namePrefix_6743_);
lean_ctor_set(v___x_6753_, 1, v___x_6752_);
v___x_6754_ = lean_st_ref_take(v___y_6739_);
v_env_6755_ = lean_ctor_get(v___x_6754_, 0);
v_nextMacroScope_6756_ = lean_ctor_get(v___x_6754_, 1);
v_auxDeclNGen_6757_ = lean_ctor_get(v___x_6754_, 3);
v_traceState_6758_ = lean_ctor_get(v___x_6754_, 4);
v_cache_6759_ = lean_ctor_get(v___x_6754_, 5);
v_recordedDeps_6760_ = lean_ctor_get(v___x_6754_, 6);
v_messages_6761_ = lean_ctor_get(v___x_6754_, 7);
v_infoState_6762_ = lean_ctor_get(v___x_6754_, 8);
v_snapshotTasks_6763_ = lean_ctor_get(v___x_6754_, 9);
v_isSharedCheck_6772_ = !lean_is_exclusive(v___x_6754_);
if (v_isSharedCheck_6772_ == 0)
{
lean_object* v_unused_6773_; 
v_unused_6773_ = lean_ctor_get(v___x_6754_, 2);
lean_dec(v_unused_6773_);
v___x_6765_ = v___x_6754_;
v_isShared_6766_ = v_isSharedCheck_6772_;
goto v_resetjp_6764_;
}
else
{
lean_inc(v_snapshotTasks_6763_);
lean_inc(v_infoState_6762_);
lean_inc(v_messages_6761_);
lean_inc(v_recordedDeps_6760_);
lean_inc(v_cache_6759_);
lean_inc(v_traceState_6758_);
lean_inc(v_auxDeclNGen_6757_);
lean_inc(v_nextMacroScope_6756_);
lean_inc(v_env_6755_);
lean_dec(v___x_6754_);
v___x_6765_ = lean_box(0);
v_isShared_6766_ = v_isSharedCheck_6772_;
goto v_resetjp_6764_;
}
v_resetjp_6764_:
{
lean_object* v___x_6768_; 
if (v_isShared_6766_ == 0)
{
lean_ctor_set(v___x_6765_, 2, v___x_6753_);
v___x_6768_ = v___x_6765_;
goto v_reusejp_6767_;
}
else
{
lean_object* v_reuseFailAlloc_6771_; 
v_reuseFailAlloc_6771_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6771_, 0, v_env_6755_);
lean_ctor_set(v_reuseFailAlloc_6771_, 1, v_nextMacroScope_6756_);
lean_ctor_set(v_reuseFailAlloc_6771_, 2, v___x_6753_);
lean_ctor_set(v_reuseFailAlloc_6771_, 3, v_auxDeclNGen_6757_);
lean_ctor_set(v_reuseFailAlloc_6771_, 4, v_traceState_6758_);
lean_ctor_set(v_reuseFailAlloc_6771_, 5, v_cache_6759_);
lean_ctor_set(v_reuseFailAlloc_6771_, 6, v_recordedDeps_6760_);
lean_ctor_set(v_reuseFailAlloc_6771_, 7, v_messages_6761_);
lean_ctor_set(v_reuseFailAlloc_6771_, 8, v_infoState_6762_);
lean_ctor_set(v_reuseFailAlloc_6771_, 9, v_snapshotTasks_6763_);
v___x_6768_ = v_reuseFailAlloc_6771_;
goto v_reusejp_6767_;
}
v_reusejp_6767_:
{
lean_object* v___x_6769_; lean_object* v___x_6770_; 
v___x_6769_ = lean_st_ref_put(v___y_6739_, v___x_6768_);
v___x_6770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6770_, 0, v___x_6751_);
return v___x_6770_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg___boxed(lean_object* v___y_6776_, lean_object* v___y_6777_){
_start:
{
lean_object* v_res_6778_; 
v_res_6778_ = l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg(v___y_6776_);
lean_dec(v___y_6776_);
return v_res_6778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1(lean_object* v___y_6779_, lean_object* v___y_6780_){
_start:
{
lean_object* v___x_6782_; 
v___x_6782_ = l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg(v___y_6780_);
return v___x_6782_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___boxed(lean_object* v___y_6783_, lean_object* v___y_6784_, lean_object* v___y_6785_){
_start:
{
lean_object* v_res_6786_; 
v_res_6786_ = l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1(v___y_6783_, v___y_6784_);
lean_dec(v___y_6784_);
lean_dec_ref(v___y_6783_);
return v_res_6786_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__0(void){
_start:
{
lean_object* v___x_6787_; lean_object* v___x_6788_; lean_object* v___x_6789_; 
v___x_6787_ = lean_unsigned_to_nat(32u);
v___x_6788_ = lean_mk_empty_array_with_capacity(v___x_6787_);
v___x_6789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6789_, 0, v___x_6788_);
return v___x_6789_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__1(void){
_start:
{
size_t v___x_6790_; lean_object* v___x_6791_; lean_object* v___x_6792_; lean_object* v___x_6793_; lean_object* v___x_6794_; lean_object* v___x_6795_; 
v___x_6790_ = ((size_t)5ULL);
v___x_6791_ = lean_unsigned_to_nat(0u);
v___x_6792_ = lean_unsigned_to_nat(32u);
v___x_6793_ = lean_mk_empty_array_with_capacity(v___x_6792_);
v___x_6794_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__0);
v___x_6795_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_6795_, 0, v___x_6794_);
lean_ctor_set(v___x_6795_, 1, v___x_6793_);
lean_ctor_set(v___x_6795_, 2, v___x_6791_);
lean_ctor_set(v___x_6795_, 3, v___x_6791_);
lean_ctor_set_usize(v___x_6795_, 4, v___x_6790_);
return v___x_6795_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__2(void){
_start:
{
lean_object* v___x_6796_; lean_object* v___x_6797_; lean_object* v___x_6798_; lean_object* v___x_6799_; 
v___x_6796_ = lean_box(1);
v___x_6797_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__1);
v___x_6798_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_6799_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6799_, 0, v___x_6798_);
lean_ctor_set(v___x_6799_, 1, v___x_6797_);
lean_ctor_set(v___x_6799_, 2, v___x_6796_);
return v___x_6799_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object* v_msgData_6800_, lean_object* v___y_6801_, lean_object* v___y_6802_){
_start:
{
lean_object* v___x_6804_; lean_object* v_toCold_6805_; lean_object* v_env_6806_; lean_object* v_options_6807_; uint8_t v___x_6808_; lean_object* v_env_6809_; lean_object* v___x_6810_; lean_object* v___x_6811_; lean_object* v___x_6812_; lean_object* v___x_6813_; lean_object* v___x_6814_; 
v___x_6804_ = lean_st_ref_get(v___y_6802_);
v_toCold_6805_ = lean_ctor_get(v___y_6801_, 0);
v_env_6806_ = lean_ctor_get(v___x_6804_, 0);
lean_inc_ref(v_env_6806_);
lean_dec(v___x_6804_);
v_options_6807_ = lean_ctor_get(v_toCold_6805_, 2);
v___x_6808_ = 0;
v_env_6809_ = l_Lean_Environment_setRecordingDeps(v_env_6806_, v___x_6808_);
v___x_6810_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1);
v___x_6811_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__2);
lean_inc_ref(v_options_6807_);
v___x_6812_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_6812_, 0, v_env_6809_);
lean_ctor_set(v___x_6812_, 1, v___x_6810_);
lean_ctor_set(v___x_6812_, 2, v___x_6811_);
lean_ctor_set(v___x_6812_, 3, v_options_6807_);
v___x_6813_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_6813_, 0, v___x_6812_);
lean_ctor_set(v___x_6813_, 1, v_msgData_6800_);
v___x_6814_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6814_, 0, v___x_6813_);
return v___x_6814_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___boxed(lean_object* v_msgData_6815_, lean_object* v___y_6816_, lean_object* v___y_6817_, lean_object* v___y_6818_){
_start:
{
lean_object* v_res_6819_; 
v_res_6819_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5(v_msgData_6815_, v___y_6816_, v___y_6817_);
lean_dec(v___y_6817_);
lean_dec_ref(v___y_6816_);
return v_res_6819_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4(lean_object* v_ref_6820_, lean_object* v_msgData_6821_, uint8_t v_severity_6822_, uint8_t v_isSilent_6823_, lean_object* v___y_6824_, lean_object* v___y_6825_){
_start:
{
uint8_t v___y_6828_; lean_object* v___y_6829_; lean_object* v___y_6830_; uint8_t v___y_6831_; lean_object* v___y_6832_; lean_object* v___y_6833_; lean_object* v___y_6834_; lean_object* v_toCold_6835_; lean_object* v___y_6836_; lean_object* v___y_6865_; lean_object* v___y_6866_; uint8_t v___y_6867_; lean_object* v___y_6868_; uint8_t v___y_6869_; lean_object* v___y_6870_; uint8_t v___y_6871_; lean_object* v___y_6872_; uint8_t v___y_6892_; lean_object* v___y_6893_; lean_object* v___y_6894_; lean_object* v___y_6895_; uint8_t v___y_6896_; uint8_t v___y_6897_; lean_object* v___y_6898_; uint8_t v___y_6902_; uint8_t v___y_6903_; uint8_t v___x_6913_; uint8_t v___y_6915_; uint8_t v___x_6921_; 
v___x_6913_ = 2;
v___x_6921_ = l_Lean_instBEqMessageSeverity_beq(v_severity_6822_, v___x_6913_);
if (v___x_6921_ == 0)
{
v___y_6915_ = v___x_6921_;
goto v___jp_6914_;
}
else
{
uint8_t v___x_6922_; 
lean_inc_ref(v_msgData_6821_);
v___x_6922_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_6821_);
if (v___x_6922_ == 0)
{
v___y_6915_ = v___x_6922_;
goto v___jp_6914_;
}
else
{
lean_object* v___x_6923_; lean_object* v___x_6924_; 
lean_dec_ref(v_msgData_6821_);
v___x_6923_ = lean_box(0);
v___x_6924_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6924_, 0, v___x_6923_);
return v___x_6924_;
}
}
v___jp_6827_:
{
lean_object* v_currNamespace_6837_; lean_object* v_openDecls_6838_; lean_object* v___x_6839_; lean_object* v___x_6840_; lean_object* v___x_6841_; lean_object* v___x_6842_; lean_object* v_env_6843_; lean_object* v_nextMacroScope_6844_; lean_object* v_ngen_6845_; lean_object* v_auxDeclNGen_6846_; lean_object* v_traceState_6847_; lean_object* v_cache_6848_; lean_object* v_recordedDeps_6849_; lean_object* v_messages_6850_; lean_object* v_infoState_6851_; lean_object* v_snapshotTasks_6852_; lean_object* v___x_6854_; uint8_t v_isShared_6855_; uint8_t v_isSharedCheck_6863_; 
v_currNamespace_6837_ = lean_ctor_get(v_toCold_6835_, 4);
v_openDecls_6838_ = lean_ctor_get(v_toCold_6835_, 5);
lean_inc(v_openDecls_6838_);
lean_inc(v_currNamespace_6837_);
v___x_6839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6839_, 0, v_currNamespace_6837_);
lean_ctor_set(v___x_6839_, 1, v_openDecls_6838_);
v___x_6840_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6840_, 0, v___x_6839_);
lean_ctor_set(v___x_6840_, 1, v___y_6834_);
lean_inc_ref(v___y_6833_);
lean_inc_ref(v___y_6830_);
v___x_6841_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_6841_, 0, v___y_6830_);
lean_ctor_set(v___x_6841_, 1, v___y_6832_);
lean_ctor_set(v___x_6841_, 2, v___y_6829_);
lean_ctor_set(v___x_6841_, 3, v___y_6833_);
lean_ctor_set(v___x_6841_, 4, v___x_6840_);
lean_ctor_set_uint8(v___x_6841_, sizeof(void*)*5, v___y_6828_);
lean_ctor_set_uint8(v___x_6841_, sizeof(void*)*5 + 1, v___y_6831_);
lean_ctor_set_uint8(v___x_6841_, sizeof(void*)*5 + 2, v_isSilent_6823_);
v___x_6842_ = lean_st_ref_take(v___y_6836_);
v_env_6843_ = lean_ctor_get(v___x_6842_, 0);
v_nextMacroScope_6844_ = lean_ctor_get(v___x_6842_, 1);
v_ngen_6845_ = lean_ctor_get(v___x_6842_, 2);
v_auxDeclNGen_6846_ = lean_ctor_get(v___x_6842_, 3);
v_traceState_6847_ = lean_ctor_get(v___x_6842_, 4);
v_cache_6848_ = lean_ctor_get(v___x_6842_, 5);
v_recordedDeps_6849_ = lean_ctor_get(v___x_6842_, 6);
v_messages_6850_ = lean_ctor_get(v___x_6842_, 7);
v_infoState_6851_ = lean_ctor_get(v___x_6842_, 8);
v_snapshotTasks_6852_ = lean_ctor_get(v___x_6842_, 9);
v_isSharedCheck_6863_ = !lean_is_exclusive(v___x_6842_);
if (v_isSharedCheck_6863_ == 0)
{
v___x_6854_ = v___x_6842_;
v_isShared_6855_ = v_isSharedCheck_6863_;
goto v_resetjp_6853_;
}
else
{
lean_inc(v_snapshotTasks_6852_);
lean_inc(v_infoState_6851_);
lean_inc(v_messages_6850_);
lean_inc(v_recordedDeps_6849_);
lean_inc(v_cache_6848_);
lean_inc(v_traceState_6847_);
lean_inc(v_auxDeclNGen_6846_);
lean_inc(v_ngen_6845_);
lean_inc(v_nextMacroScope_6844_);
lean_inc(v_env_6843_);
lean_dec(v___x_6842_);
v___x_6854_ = lean_box(0);
v_isShared_6855_ = v_isSharedCheck_6863_;
goto v_resetjp_6853_;
}
v_resetjp_6853_:
{
lean_object* v___x_6856_; lean_object* v___x_6857_; lean_object* v___x_6859_; 
v___x_6856_ = lean_box(0);
v___x_6857_ = l_Lean_MessageLog_add(v___x_6841_, v_messages_6850_);
if (v_isShared_6855_ == 0)
{
lean_ctor_set(v___x_6854_, 7, v___x_6857_);
v___x_6859_ = v___x_6854_;
goto v_reusejp_6858_;
}
else
{
lean_object* v_reuseFailAlloc_6862_; 
v_reuseFailAlloc_6862_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6862_, 0, v_env_6843_);
lean_ctor_set(v_reuseFailAlloc_6862_, 1, v_nextMacroScope_6844_);
lean_ctor_set(v_reuseFailAlloc_6862_, 2, v_ngen_6845_);
lean_ctor_set(v_reuseFailAlloc_6862_, 3, v_auxDeclNGen_6846_);
lean_ctor_set(v_reuseFailAlloc_6862_, 4, v_traceState_6847_);
lean_ctor_set(v_reuseFailAlloc_6862_, 5, v_cache_6848_);
lean_ctor_set(v_reuseFailAlloc_6862_, 6, v_recordedDeps_6849_);
lean_ctor_set(v_reuseFailAlloc_6862_, 7, v___x_6857_);
lean_ctor_set(v_reuseFailAlloc_6862_, 8, v_infoState_6851_);
lean_ctor_set(v_reuseFailAlloc_6862_, 9, v_snapshotTasks_6852_);
v___x_6859_ = v_reuseFailAlloc_6862_;
goto v_reusejp_6858_;
}
v_reusejp_6858_:
{
lean_object* v___x_6860_; lean_object* v___x_6861_; 
v___x_6860_ = lean_st_ref_put(v___y_6836_, v___x_6859_);
v___x_6861_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6861_, 0, v___x_6856_);
return v___x_6861_;
}
}
}
v___jp_6864_:
{
lean_object* v_fileName_6873_; lean_object* v_fileMap_6874_; lean_object* v___x_6875_; lean_object* v___x_6876_; lean_object* v_a_6877_; lean_object* v___x_6879_; uint8_t v_isShared_6880_; uint8_t v_isSharedCheck_6890_; 
v_fileName_6873_ = lean_ctor_get(v___y_6870_, 0);
v_fileMap_6874_ = lean_ctor_get(v___y_6870_, 1);
v___x_6875_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_6821_);
v___x_6876_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5(v___x_6875_, v___y_6824_, v___y_6825_);
v_a_6877_ = lean_ctor_get(v___x_6876_, 0);
v_isSharedCheck_6890_ = !lean_is_exclusive(v___x_6876_);
if (v_isSharedCheck_6890_ == 0)
{
v___x_6879_ = v___x_6876_;
v_isShared_6880_ = v_isSharedCheck_6890_;
goto v_resetjp_6878_;
}
else
{
lean_inc(v_a_6877_);
lean_dec(v___x_6876_);
v___x_6879_ = lean_box(0);
v_isShared_6880_ = v_isSharedCheck_6890_;
goto v_resetjp_6878_;
}
v_resetjp_6878_:
{
lean_object* v___x_6881_; lean_object* v___x_6882_; lean_object* v___x_6883_; lean_object* v___x_6884_; 
lean_inc_ref_n(v_fileMap_6874_, 2);
v___x_6881_ = l_Lean_FileMap_toPosition(v_fileMap_6874_, v___y_6868_);
lean_dec(v___y_6868_);
v___x_6882_ = l_Lean_FileMap_toPosition(v_fileMap_6874_, v___y_6872_);
lean_dec(v___y_6872_);
v___x_6883_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6883_, 0, v___x_6882_);
v___x_6884_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___closed__0));
if (v___y_6869_ == 0)
{
lean_del_object(v___x_6879_);
lean_dec_ref(v___y_6866_);
v___y_6828_ = v___y_6867_;
v___y_6829_ = v___x_6883_;
v___y_6830_ = v_fileName_6873_;
v___y_6831_ = v___y_6871_;
v___y_6832_ = v___x_6881_;
v___y_6833_ = v___x_6884_;
v___y_6834_ = v_a_6877_;
v_toCold_6835_ = v___y_6865_;
v___y_6836_ = v___y_6825_;
goto v___jp_6827_;
}
else
{
uint8_t v___x_6885_; 
lean_inc(v_a_6877_);
v___x_6885_ = l_Lean_MessageData_hasTag(v___y_6866_, v_a_6877_);
if (v___x_6885_ == 0)
{
lean_object* v___x_6886_; lean_object* v___x_6888_; 
lean_dec_ref_known(v___x_6883_, 1);
lean_dec_ref(v___x_6881_);
lean_dec(v_a_6877_);
v___x_6886_ = lean_box(0);
if (v_isShared_6880_ == 0)
{
lean_ctor_set(v___x_6879_, 0, v___x_6886_);
v___x_6888_ = v___x_6879_;
goto v_reusejp_6887_;
}
else
{
lean_object* v_reuseFailAlloc_6889_; 
v_reuseFailAlloc_6889_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6889_, 0, v___x_6886_);
v___x_6888_ = v_reuseFailAlloc_6889_;
goto v_reusejp_6887_;
}
v_reusejp_6887_:
{
return v___x_6888_;
}
}
else
{
lean_del_object(v___x_6879_);
v___y_6828_ = v___y_6867_;
v___y_6829_ = v___x_6883_;
v___y_6830_ = v_fileName_6873_;
v___y_6831_ = v___y_6871_;
v___y_6832_ = v___x_6881_;
v___y_6833_ = v___x_6884_;
v___y_6834_ = v_a_6877_;
v_toCold_6835_ = v___y_6865_;
v___y_6836_ = v___y_6825_;
goto v___jp_6827_;
}
}
}
}
v___jp_6891_:
{
lean_object* v___x_6899_; 
v___x_6899_ = l_Lean_Syntax_getTailPos_x3f(v___y_6895_, v___y_6896_);
lean_dec(v___y_6895_);
if (lean_obj_tag(v___x_6899_) == 0)
{
lean_inc(v___y_6898_);
v___y_6865_ = v___y_6893_;
v___y_6866_ = v___y_6894_;
v___y_6867_ = v___y_6896_;
v___y_6868_ = v___y_6898_;
v___y_6869_ = v___y_6892_;
v___y_6870_ = v___y_6893_;
v___y_6871_ = v___y_6897_;
v___y_6872_ = v___y_6898_;
goto v___jp_6864_;
}
else
{
lean_object* v_val_6900_; 
v_val_6900_ = lean_ctor_get(v___x_6899_, 0);
lean_inc(v_val_6900_);
lean_dec_ref_known(v___x_6899_, 1);
v___y_6865_ = v___y_6893_;
v___y_6866_ = v___y_6894_;
v___y_6867_ = v___y_6896_;
v___y_6868_ = v___y_6898_;
v___y_6869_ = v___y_6892_;
v___y_6870_ = v___y_6893_;
v___y_6871_ = v___y_6897_;
v___y_6872_ = v_val_6900_;
goto v___jp_6864_;
}
}
v___jp_6901_:
{
lean_object* v_toCold_6904_; lean_object* v_ref_6905_; uint8_t v_suppressElabErrors_6906_; lean_object* v___x_6907_; lean_object* v___f_6908_; lean_object* v_ref_6909_; lean_object* v___x_6910_; 
v_toCold_6904_ = lean_ctor_get(v___y_6824_, 0);
v_ref_6905_ = lean_ctor_get(v___y_6824_, 2);
v_suppressElabErrors_6906_ = lean_ctor_get_uint8(v___y_6824_, sizeof(void*)*3 + 2);
v___x_6907_ = lean_box(v_suppressElabErrors_6906_);
v___f_6908_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___boxed), 2, 1);
lean_closure_set(v___f_6908_, 0, v___x_6907_);
v_ref_6909_ = l_Lean_replaceRef(v_ref_6820_, v_ref_6905_);
v___x_6910_ = l_Lean_Syntax_getPos_x3f(v_ref_6909_, v___y_6902_);
if (lean_obj_tag(v___x_6910_) == 0)
{
lean_object* v___x_6911_; 
v___x_6911_ = lean_unsigned_to_nat(0u);
v___y_6892_ = v_suppressElabErrors_6906_;
v___y_6893_ = v_toCold_6904_;
v___y_6894_ = v___f_6908_;
v___y_6895_ = v_ref_6909_;
v___y_6896_ = v___y_6902_;
v___y_6897_ = v___y_6903_;
v___y_6898_ = v___x_6911_;
goto v___jp_6891_;
}
else
{
lean_object* v_val_6912_; 
v_val_6912_ = lean_ctor_get(v___x_6910_, 0);
lean_inc(v_val_6912_);
lean_dec_ref_known(v___x_6910_, 1);
v___y_6892_ = v_suppressElabErrors_6906_;
v___y_6893_ = v_toCold_6904_;
v___y_6894_ = v___f_6908_;
v___y_6895_ = v_ref_6909_;
v___y_6896_ = v___y_6902_;
v___y_6897_ = v___y_6903_;
v___y_6898_ = v_val_6912_;
goto v___jp_6891_;
}
}
v___jp_6914_:
{
uint8_t v___x_6916_; uint8_t v___x_6917_; 
v___x_6916_ = 1;
v___x_6917_ = l_Lean_instBEqMessageSeverity_beq(v_severity_6822_, v___x_6916_);
if (v___x_6917_ == 0)
{
v___y_6902_ = v___y_6915_;
v___y_6903_ = v_severity_6822_;
goto v___jp_6901_;
}
else
{
lean_object* v___x_6918_; lean_object* v___x_6919_; uint8_t v___x_6920_; 
v___x_6918_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_6824_);
v___x_6919_ = l_Lean_warningAsError;
v___x_6920_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9(v___x_6918_, v___x_6919_);
lean_dec_ref(v___x_6918_);
if (v___x_6920_ == 0)
{
v___y_6902_ = v___y_6915_;
v___y_6903_ = v_severity_6822_;
goto v___jp_6901_;
}
else
{
v___y_6902_ = v___y_6915_;
v___y_6903_ = v___x_6913_;
goto v___jp_6901_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_ref_6925_, lean_object* v_msgData_6926_, lean_object* v_severity_6927_, lean_object* v_isSilent_6928_, lean_object* v___y_6929_, lean_object* v___y_6930_, lean_object* v___y_6931_){
_start:
{
uint8_t v_severity_boxed_6932_; uint8_t v_isSilent_boxed_6933_; lean_object* v_res_6934_; 
v_severity_boxed_6932_ = lean_unbox(v_severity_6927_);
v_isSilent_boxed_6933_ = lean_unbox(v_isSilent_6928_);
v_res_6934_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4(v_ref_6925_, v_msgData_6926_, v_severity_boxed_6932_, v_isSilent_boxed_6933_, v___y_6929_, v___y_6930_);
lean_dec(v___y_6930_);
lean_dec_ref(v___y_6929_);
lean_dec(v_ref_6925_);
return v_res_6934_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2(lean_object* v_msgData_6935_, uint8_t v_severity_6936_, uint8_t v_isSilent_6937_, lean_object* v___y_6938_, lean_object* v___y_6939_){
_start:
{
lean_object* v_ref_6941_; lean_object* v___x_6942_; 
v_ref_6941_ = lean_ctor_get(v___y_6938_, 2);
v___x_6942_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4(v_ref_6941_, v_msgData_6935_, v_severity_6936_, v_isSilent_6937_, v___y_6938_, v___y_6939_);
return v___x_6942_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2___boxed(lean_object* v_msgData_6943_, lean_object* v_severity_6944_, lean_object* v_isSilent_6945_, lean_object* v___y_6946_, lean_object* v___y_6947_, lean_object* v___y_6948_){
_start:
{
uint8_t v_severity_boxed_6949_; uint8_t v_isSilent_boxed_6950_; lean_object* v_res_6951_; 
v_severity_boxed_6949_ = lean_unbox(v_severity_6944_);
v_isSilent_boxed_6950_ = lean_unbox(v_isSilent_6945_);
v_res_6951_ = l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2(v_msgData_6943_, v_severity_boxed_6949_, v_isSilent_boxed_6950_, v___y_6946_, v___y_6947_);
lean_dec(v___y_6947_);
lean_dec_ref(v___y_6946_);
return v_res_6951_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0(lean_object* v_msgData_6952_, lean_object* v___y_6953_, lean_object* v___y_6954_){
_start:
{
uint8_t v___x_6956_; uint8_t v___x_6957_; lean_object* v___x_6958_; 
v___x_6956_ = 2;
v___x_6957_ = 0;
v___x_6958_ = l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2(v_msgData_6952_, v___x_6956_, v___x_6957_, v___y_6953_, v___y_6954_);
return v___x_6958_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0___boxed(lean_object* v_msgData_6959_, lean_object* v___y_6960_, lean_object* v___y_6961_, lean_object* v___y_6962_){
_start:
{
lean_object* v_res_6963_; 
v_res_6963_ = l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0(v_msgData_6959_, v___y_6960_, v___y_6961_);
lean_dec(v___y_6961_);
lean_dec_ref(v___y_6960_);
return v_res_6963_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0(lean_object* v_f_6964_, lean_object* v___y_6965_, lean_object* v___y_6966_){
_start:
{
lean_object* v_module_6968_; lean_object* v_const_6969_; lean_object* v_exception_6970_; lean_object* v___x_6971_; lean_object* v___x_6972_; lean_object* v___x_6973_; lean_object* v___x_6974_; lean_object* v___x_6975_; lean_object* v___x_6976_; lean_object* v___x_6977_; lean_object* v___x_6978_; lean_object* v___x_6979_; lean_object* v___x_6980_; lean_object* v___x_6981_; lean_object* v___x_6982_; 
v_module_6968_ = lean_ctor_get(v_f_6964_, 0);
lean_inc(v_module_6968_);
v_const_6969_ = lean_ctor_get(v_f_6964_, 1);
lean_inc(v_const_6969_);
v_exception_6970_ = lean_ctor_get(v_f_6964_, 2);
lean_inc_ref(v_exception_6970_);
lean_dec_ref(v_f_6964_);
v___x_6971_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1);
v___x_6972_ = l_Lean_MessageData_ofName(v_const_6969_);
v___x_6973_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6973_, 0, v___x_6971_);
lean_ctor_set(v___x_6973_, 1, v___x_6972_);
v___x_6974_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3);
v___x_6975_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6975_, 0, v___x_6973_);
lean_ctor_set(v___x_6975_, 1, v___x_6974_);
v___x_6976_ = l_Lean_MessageData_ofName(v_module_6968_);
v___x_6977_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6977_, 0, v___x_6975_);
lean_ctor_set(v___x_6977_, 1, v___x_6976_);
v___x_6978_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5);
v___x_6979_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6979_, 0, v___x_6977_);
lean_ctor_set(v___x_6979_, 1, v___x_6978_);
v___x_6980_ = l_Lean_Exception_toMessageData(v_exception_6970_);
lean_dec_ref(v_exception_6970_);
v___x_6981_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6981_, 0, v___x_6979_);
lean_ctor_set(v___x_6981_, 1, v___x_6980_);
v___x_6982_ = l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0(v___x_6981_, v___y_6965_, v___y_6966_);
return v___x_6982_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0___boxed(lean_object* v_f_6983_, lean_object* v___y_6984_, lean_object* v___y_6985_, lean_object* v___y_6986_){
_start:
{
lean_object* v_res_6987_; 
v_res_6987_ = l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0(v_f_6983_, v___y_6984_, v___y_6985_);
lean_dec(v___y_6985_);
lean_dec_ref(v___y_6984_);
return v_res_6987_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__2(lean_object* v_as_6988_, size_t v_i_6989_, size_t v_stop_6990_, lean_object* v_b_6991_, lean_object* v___y_6992_, lean_object* v___y_6993_){
_start:
{
uint8_t v___x_6995_; 
v___x_6995_ = lean_usize_dec_eq(v_i_6989_, v_stop_6990_);
if (v___x_6995_ == 0)
{
lean_object* v___x_6996_; lean_object* v___x_6997_; 
v___x_6996_ = lean_array_uget_borrowed(v_as_6988_, v_i_6989_);
lean_inc(v___x_6996_);
v___x_6997_ = l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0(v___x_6996_, v___y_6992_, v___y_6993_);
if (lean_obj_tag(v___x_6997_) == 0)
{
lean_object* v_a_6998_; size_t v___x_6999_; size_t v___x_7000_; 
v_a_6998_ = lean_ctor_get(v___x_6997_, 0);
lean_inc(v_a_6998_);
lean_dec_ref_known(v___x_6997_, 1);
v___x_6999_ = ((size_t)1ULL);
v___x_7000_ = lean_usize_add(v_i_6989_, v___x_6999_);
v_i_6989_ = v___x_7000_;
v_b_6991_ = v_a_6998_;
goto _start;
}
else
{
return v___x_6997_;
}
}
else
{
lean_object* v___x_7002_; 
v___x_7002_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_7002_, 0, v_b_6991_);
return v___x_7002_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__2___boxed(lean_object* v_as_7003_, lean_object* v_i_7004_, lean_object* v_stop_7005_, lean_object* v_b_7006_, lean_object* v___y_7007_, lean_object* v___y_7008_, lean_object* v___y_7009_){
_start:
{
size_t v_i_boxed_7010_; size_t v_stop_boxed_7011_; lean_object* v_res_7012_; 
v_i_boxed_7010_ = lean_unbox_usize(v_i_7004_);
lean_dec(v_i_7004_);
v_stop_boxed_7011_ = lean_unbox_usize(v_stop_7005_);
lean_dec(v_stop_7005_);
v_res_7012_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__2(v_as_7003_, v_i_boxed_7010_, v_stop_boxed_7011_, v_b_7006_, v___y_7007_, v___y_7008_);
lean_dec(v___y_7008_);
lean_dec_ref(v___y_7007_);
lean_dec_ref(v_as_7003_);
return v_res_7012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg(lean_object* v_entriesForConst_7013_, lean_object* v_a_7014_, lean_object* v_a_7015_){
_start:
{
lean_object* v___x_7017_; lean_object* v_env_7018_; lean_object* v___x_7019_; lean_object* v_a_7020_; lean_object* v___x_7022_; uint8_t v_isShared_7023_; uint8_t v_isSharedCheck_7047_; 
v___x_7017_ = lean_st_ref_get(v_a_7015_);
v_env_7018_ = lean_ctor_get(v___x_7017_, 0);
lean_inc_ref(v_env_7018_);
lean_dec(v___x_7017_);
v___x_7019_ = l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg(v_a_7015_);
v_a_7020_ = lean_ctor_get(v___x_7019_, 0);
v_isSharedCheck_7047_ = !lean_is_exclusive(v___x_7019_);
if (v_isSharedCheck_7047_ == 0)
{
v___x_7022_ = v___x_7019_;
v_isShared_7023_ = v_isSharedCheck_7047_;
goto v_resetjp_7021_;
}
else
{
lean_inc(v_a_7020_);
lean_dec(v___x_7019_);
v___x_7022_ = lean_box(0);
v_isShared_7023_ = v_isSharedCheck_7047_;
goto v_resetjp_7021_;
}
v_resetjp_7021_:
{
lean_object* v___x_7024_; lean_object* v___x_7025_; lean_object* v___x_7031_; lean_object* v___x_7032_; lean_object* v___x_7033_; uint8_t v___x_7034_; 
v___x_7024_ = l_Lean_Meta_LazyDiscrTree_ImportData_new();
lean_inc_ref(v_a_7014_);
v___x_7025_ = l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg(v_a_7014_, v_a_7020_, v_env_7018_, v___x_7024_, v_entriesForConst_7013_);
v___x_7031_ = lean_st_ref_get(v___x_7024_);
lean_dec(v___x_7024_);
v___x_7032_ = lean_unsigned_to_nat(0u);
v___x_7033_ = lean_array_get_size(v___x_7031_);
v___x_7034_ = lean_nat_dec_lt(v___x_7032_, v___x_7033_);
if (v___x_7034_ == 0)
{
lean_dec(v___x_7031_);
goto v___jp_7026_;
}
else
{
lean_object* v___x_7035_; size_t v___x_7036_; size_t v___x_7037_; lean_object* v___x_7038_; 
v___x_7035_ = lean_box(0);
v___x_7036_ = ((size_t)0ULL);
v___x_7037_ = lean_usize_of_nat(v___x_7033_);
v___x_7038_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__2(v___x_7031_, v___x_7036_, v___x_7037_, v___x_7035_, v_a_7014_, v_a_7015_);
lean_dec(v___x_7031_);
if (lean_obj_tag(v___x_7038_) == 0)
{
lean_dec_ref_known(v___x_7038_, 1);
goto v___jp_7026_;
}
else
{
lean_object* v_a_7039_; lean_object* v___x_7041_; uint8_t v_isShared_7042_; uint8_t v_isSharedCheck_7046_; 
lean_dec_ref(v___x_7025_);
lean_del_object(v___x_7022_);
v_a_7039_ = lean_ctor_get(v___x_7038_, 0);
v_isSharedCheck_7046_ = !lean_is_exclusive(v___x_7038_);
if (v_isSharedCheck_7046_ == 0)
{
v___x_7041_ = v___x_7038_;
v_isShared_7042_ = v_isSharedCheck_7046_;
goto v_resetjp_7040_;
}
else
{
lean_inc(v_a_7039_);
lean_dec(v___x_7038_);
v___x_7041_ = lean_box(0);
v_isShared_7042_ = v_isSharedCheck_7046_;
goto v_resetjp_7040_;
}
v_resetjp_7040_:
{
lean_object* v___x_7044_; 
if (v_isShared_7042_ == 0)
{
v___x_7044_ = v___x_7041_;
goto v_reusejp_7043_;
}
else
{
lean_object* v_reuseFailAlloc_7045_; 
v_reuseFailAlloc_7045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7045_, 0, v_a_7039_);
v___x_7044_ = v_reuseFailAlloc_7045_;
goto v_reusejp_7043_;
}
v_reusejp_7043_:
{
return v___x_7044_;
}
}
}
}
v___jp_7026_:
{
lean_object* v___x_7027_; lean_object* v___x_7029_; 
v___x_7027_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(v___x_7025_);
if (v_isShared_7023_ == 0)
{
lean_ctor_set(v___x_7022_, 0, v___x_7027_);
v___x_7029_ = v___x_7022_;
goto v_reusejp_7028_;
}
else
{
lean_object* v_reuseFailAlloc_7030_; 
v_reuseFailAlloc_7030_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7030_, 0, v___x_7027_);
v___x_7029_ = v_reuseFailAlloc_7030_;
goto v_reusejp_7028_;
}
v_reusejp_7028_:
{
return v___x_7029_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg___boxed(lean_object* v_entriesForConst_7048_, lean_object* v_a_7049_, lean_object* v_a_7050_, lean_object* v_a_7051_){
_start:
{
lean_object* v_res_7052_; 
v_res_7052_ = l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg(v_entriesForConst_7048_, v_a_7049_, v_a_7050_);
lean_dec(v_a_7050_);
lean_dec_ref(v_a_7049_);
return v_res_7052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree(lean_object* v_00_u03b1_7053_, lean_object* v_entriesForConst_7054_, lean_object* v_a_7055_, lean_object* v_a_7056_){
_start:
{
lean_object* v___x_7058_; 
v___x_7058_ = l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg(v_entriesForConst_7054_, v_a_7055_, v_a_7056_);
return v___x_7058_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___boxed(lean_object* v_00_u03b1_7059_, lean_object* v_entriesForConst_7060_, lean_object* v_a_7061_, lean_object* v_a_7062_, lean_object* v_a_7063_){
_start:
{
lean_object* v_res_7064_; 
v_res_7064_ = l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree(v_00_u03b1_7059_, v_entriesForConst_7060_, v_a_7061_, v_a_7062_);
lean_dec(v_a_7062_);
lean_dec_ref(v_a_7061_);
return v_res_7064_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___lam__0(lean_object* v_entriesForConst_7065_, lean_object* v_droppedEntriesRef_7066_, lean_object* v_droppedKeys_7067_, lean_object* v___y_7068_, lean_object* v___y_7069_, lean_object* v___y_7070_, lean_object* v___y_7071_){
_start:
{
lean_object* v_t_7074_; lean_object* v___x_7077_; 
v___x_7077_ = l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg(v_entriesForConst_7065_, v___y_7070_, v___y_7071_);
if (lean_obj_tag(v___x_7077_) == 0)
{
if (lean_obj_tag(v_droppedEntriesRef_7066_) == 1)
{
lean_object* v_a_7078_; lean_object* v_val_7079_; lean_object* v___x_7081_; uint8_t v_isShared_7082_; uint8_t v_isSharedCheck_7105_; 
v_a_7078_ = lean_ctor_get(v___x_7077_, 0);
lean_inc(v_a_7078_);
lean_dec_ref_known(v___x_7077_, 1);
v_val_7079_ = lean_ctor_get(v_droppedEntriesRef_7066_, 0);
v_isSharedCheck_7105_ = !lean_is_exclusive(v_droppedEntriesRef_7066_);
if (v_isSharedCheck_7105_ == 0)
{
v___x_7081_ = v_droppedEntriesRef_7066_;
v_isShared_7082_ = v_isSharedCheck_7105_;
goto v_resetjp_7080_;
}
else
{
lean_inc(v_val_7079_);
lean_dec(v_droppedEntriesRef_7066_);
v___x_7081_ = lean_box(0);
v_isShared_7082_ = v_isSharedCheck_7105_;
goto v_resetjp_7080_;
}
v_resetjp_7080_:
{
lean_object* v___x_7083_; 
v___x_7083_ = l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(v_a_7078_, v_droppedKeys_7067_, v___y_7068_, v___y_7069_, v___y_7070_, v___y_7071_);
lean_dec(v_droppedKeys_7067_);
if (lean_obj_tag(v___x_7083_) == 0)
{
lean_object* v_a_7084_; lean_object* v_fst_7085_; lean_object* v_snd_7086_; lean_object* v___x_7087_; lean_object* v___y_7089_; 
v_a_7084_ = lean_ctor_get(v___x_7083_, 0);
lean_inc(v_a_7084_);
lean_dec_ref_known(v___x_7083_, 1);
v_fst_7085_ = lean_ctor_get(v_a_7084_, 0);
lean_inc(v_fst_7085_);
v_snd_7086_ = lean_ctor_get(v_a_7084_, 1);
lean_inc(v_snd_7086_);
lean_dec(v_a_7084_);
v___x_7087_ = lean_st_ref_get(v_val_7079_);
if (lean_obj_tag(v___x_7087_) == 0)
{
lean_object* v___x_7095_; 
v___x_7095_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___y_7089_ = v___x_7095_;
goto v___jp_7088_;
}
else
{
lean_object* v_val_7096_; 
v_val_7096_ = lean_ctor_get(v___x_7087_, 0);
lean_inc(v_val_7096_);
lean_dec_ref_known(v___x_7087_, 1);
v___y_7089_ = v_val_7096_;
goto v___jp_7088_;
}
v___jp_7088_:
{
lean_object* v___x_7090_; lean_object* v___x_7092_; 
v___x_7090_ = l_Array_append___redArg(v___y_7089_, v_fst_7085_);
lean_dec(v_fst_7085_);
if (v_isShared_7082_ == 0)
{
lean_ctor_set(v___x_7081_, 0, v___x_7090_);
v___x_7092_ = v___x_7081_;
goto v_reusejp_7091_;
}
else
{
lean_object* v_reuseFailAlloc_7094_; 
v_reuseFailAlloc_7094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7094_, 0, v___x_7090_);
v___x_7092_ = v_reuseFailAlloc_7094_;
goto v_reusejp_7091_;
}
v_reusejp_7091_:
{
lean_object* v___x_7093_; 
v___x_7093_ = lean_st_ref_swap(v_val_7079_, v___x_7092_);
lean_dec(v_val_7079_);
lean_dec(v___x_7093_);
v_t_7074_ = v_snd_7086_;
goto v___jp_7073_;
}
}
}
else
{
lean_object* v_a_7097_; lean_object* v___x_7099_; uint8_t v_isShared_7100_; uint8_t v_isSharedCheck_7104_; 
lean_del_object(v___x_7081_);
lean_dec(v_val_7079_);
v_a_7097_ = lean_ctor_get(v___x_7083_, 0);
v_isSharedCheck_7104_ = !lean_is_exclusive(v___x_7083_);
if (v_isSharedCheck_7104_ == 0)
{
v___x_7099_ = v___x_7083_;
v_isShared_7100_ = v_isSharedCheck_7104_;
goto v_resetjp_7098_;
}
else
{
lean_inc(v_a_7097_);
lean_dec(v___x_7083_);
v___x_7099_ = lean_box(0);
v_isShared_7100_ = v_isSharedCheck_7104_;
goto v_resetjp_7098_;
}
v_resetjp_7098_:
{
lean_object* v___x_7102_; 
if (v_isShared_7100_ == 0)
{
v___x_7102_ = v___x_7099_;
goto v_reusejp_7101_;
}
else
{
lean_object* v_reuseFailAlloc_7103_; 
v_reuseFailAlloc_7103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7103_, 0, v_a_7097_);
v___x_7102_ = v_reuseFailAlloc_7103_;
goto v_reusejp_7101_;
}
v_reusejp_7101_:
{
return v___x_7102_;
}
}
}
}
}
else
{
lean_object* v_a_7106_; lean_object* v___x_7107_; 
lean_dec(v_droppedEntriesRef_7066_);
v_a_7106_ = lean_ctor_get(v___x_7077_, 0);
lean_inc(v_a_7106_);
lean_dec_ref_known(v___x_7077_, 1);
v___x_7107_ = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v_a_7106_, v_droppedKeys_7067_, v___y_7068_, v___y_7069_, v___y_7070_, v___y_7071_);
if (lean_obj_tag(v___x_7107_) == 0)
{
lean_object* v_a_7108_; 
v_a_7108_ = lean_ctor_get(v___x_7107_, 0);
lean_inc(v_a_7108_);
lean_dec_ref_known(v___x_7107_, 1);
v_t_7074_ = v_a_7108_;
goto v___jp_7073_;
}
else
{
lean_object* v_a_7109_; lean_object* v___x_7111_; uint8_t v_isShared_7112_; uint8_t v_isSharedCheck_7116_; 
v_a_7109_ = lean_ctor_get(v___x_7107_, 0);
v_isSharedCheck_7116_ = !lean_is_exclusive(v___x_7107_);
if (v_isSharedCheck_7116_ == 0)
{
v___x_7111_ = v___x_7107_;
v_isShared_7112_ = v_isSharedCheck_7116_;
goto v_resetjp_7110_;
}
else
{
lean_inc(v_a_7109_);
lean_dec(v___x_7107_);
v___x_7111_ = lean_box(0);
v_isShared_7112_ = v_isSharedCheck_7116_;
goto v_resetjp_7110_;
}
v_resetjp_7110_:
{
lean_object* v___x_7114_; 
if (v_isShared_7112_ == 0)
{
v___x_7114_ = v___x_7111_;
goto v_reusejp_7113_;
}
else
{
lean_object* v_reuseFailAlloc_7115_; 
v_reuseFailAlloc_7115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7115_, 0, v_a_7109_);
v___x_7114_ = v_reuseFailAlloc_7115_;
goto v_reusejp_7113_;
}
v_reusejp_7113_:
{
return v___x_7114_;
}
}
}
}
}
else
{
lean_object* v_a_7117_; lean_object* v___x_7119_; uint8_t v_isShared_7120_; uint8_t v_isSharedCheck_7124_; 
lean_dec(v_droppedKeys_7067_);
lean_dec(v_droppedEntriesRef_7066_);
v_a_7117_ = lean_ctor_get(v___x_7077_, 0);
v_isSharedCheck_7124_ = !lean_is_exclusive(v___x_7077_);
if (v_isSharedCheck_7124_ == 0)
{
v___x_7119_ = v___x_7077_;
v_isShared_7120_ = v_isSharedCheck_7124_;
goto v_resetjp_7118_;
}
else
{
lean_inc(v_a_7117_);
lean_dec(v___x_7077_);
v___x_7119_ = lean_box(0);
v_isShared_7120_ = v_isSharedCheck_7124_;
goto v_resetjp_7118_;
}
v_resetjp_7118_:
{
lean_object* v___x_7122_; 
if (v_isShared_7120_ == 0)
{
v___x_7122_ = v___x_7119_;
goto v_reusejp_7121_;
}
else
{
lean_object* v_reuseFailAlloc_7123_; 
v_reuseFailAlloc_7123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7123_, 0, v_a_7117_);
v___x_7122_ = v_reuseFailAlloc_7123_;
goto v_reusejp_7121_;
}
v_reusejp_7121_:
{
return v___x_7122_;
}
}
}
v___jp_7073_:
{
lean_object* v___x_7075_; lean_object* v___x_7076_; 
v___x_7075_ = lean_st_mk_ref(v_t_7074_);
v___x_7076_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_7076_, 0, v___x_7075_);
return v___x_7076_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___lam__0___boxed(lean_object* v_entriesForConst_7125_, lean_object* v_droppedEntriesRef_7126_, lean_object* v_droppedKeys_7127_, lean_object* v___y_7128_, lean_object* v___y_7129_, lean_object* v___y_7130_, lean_object* v___y_7131_, lean_object* v___y_7132_){
_start:
{
lean_object* v_res_7133_; 
v_res_7133_ = l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___lam__0(v_entriesForConst_7125_, v_droppedEntriesRef_7126_, v_droppedKeys_7127_, v___y_7128_, v___y_7129_, v___y_7130_, v___y_7131_);
lean_dec(v___y_7131_);
lean_dec_ref(v___y_7130_);
lean_dec(v___y_7129_);
lean_dec_ref(v___y_7128_);
return v_res_7133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg(lean_object* v_entriesForConst_7135_, lean_object* v_droppedKeys_7136_, lean_object* v_droppedEntriesRef_7137_, lean_object* v_a_7138_, lean_object* v_a_7139_, lean_object* v_a_7140_, lean_object* v_a_7141_){
_start:
{
lean_object* v___f_7143_; lean_object* v___x_7144_; lean_object* v___x_7145_; lean_object* v___x_7146_; lean_object* v___x_7147_; 
v___f_7143_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_7143_, 0, v_entriesForConst_7135_);
lean_closure_set(v___f_7143_, 1, v_droppedEntriesRef_7137_);
lean_closure_set(v___f_7143_, 2, v_droppedKeys_7136_);
v___x_7144_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_7140_);
v___x_7145_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___closed__0));
v___x_7146_ = lean_box(0);
v___x_7147_ = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(v___x_7145_, v___x_7144_, v___f_7143_, v___x_7146_, v_a_7138_, v_a_7139_, v_a_7140_, v_a_7141_);
lean_dec_ref(v___x_7144_);
return v___x_7147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___boxed(lean_object* v_entriesForConst_7148_, lean_object* v_droppedKeys_7149_, lean_object* v_droppedEntriesRef_7150_, lean_object* v_a_7151_, lean_object* v_a_7152_, lean_object* v_a_7153_, lean_object* v_a_7154_, lean_object* v_a_7155_){
_start:
{
lean_object* v_res_7156_; 
v_res_7156_ = l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg(v_entriesForConst_7148_, v_droppedKeys_7149_, v_droppedEntriesRef_7150_, v_a_7151_, v_a_7152_, v_a_7153_, v_a_7154_);
lean_dec(v_a_7154_);
lean_dec_ref(v_a_7153_);
lean_dec(v_a_7152_);
lean_dec_ref(v_a_7151_);
return v_res_7156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef(lean_object* v_00_u03b1_7157_, lean_object* v_entriesForConst_7158_, lean_object* v_droppedKeys_7159_, lean_object* v_droppedEntriesRef_7160_, lean_object* v_a_7161_, lean_object* v_a_7162_, lean_object* v_a_7163_, lean_object* v_a_7164_){
_start:
{
lean_object* v___x_7166_; 
v___x_7166_ = l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg(v_entriesForConst_7158_, v_droppedKeys_7159_, v_droppedEntriesRef_7160_, v_a_7161_, v_a_7162_, v_a_7163_, v_a_7164_);
return v___x_7166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___boxed(lean_object* v_00_u03b1_7167_, lean_object* v_entriesForConst_7168_, lean_object* v_droppedKeys_7169_, lean_object* v_droppedEntriesRef_7170_, lean_object* v_a_7171_, lean_object* v_a_7172_, lean_object* v_a_7173_, lean_object* v_a_7174_, lean_object* v_a_7175_){
_start:
{
lean_object* v_res_7176_; 
v_res_7176_ = l_Lean_Meta_LazyDiscrTree_createModuleTreeRef(v_00_u03b1_7167_, v_entriesForConst_7168_, v_droppedKeys_7169_, v_droppedEntriesRef_7170_, v_a_7171_, v_a_7172_, v_a_7173_, v_a_7174_);
lean_dec(v_a_7174_);
lean_dec_ref(v_a_7173_);
lean_dec(v_a_7172_);
lean_dec_ref(v_a_7171_);
return v_res_7176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___lam__0(lean_object* v_moduleRef_7177_, lean_object* v_ty_7178_, lean_object* v___y_7179_, lean_object* v___y_7180_, lean_object* v___y_7181_, lean_object* v___y_7182_){
_start:
{
lean_object* v___x_7184_; lean_object* v___x_7185_; 
v___x_7184_ = lean_st_ref_get(v_moduleRef_7177_);
v___x_7185_ = l_Lean_Meta_LazyDiscrTree_getMatch___redArg(v___x_7184_, v_ty_7178_, v___y_7179_, v___y_7180_, v___y_7181_, v___y_7182_);
if (lean_obj_tag(v___x_7185_) == 0)
{
lean_object* v_a_7186_; lean_object* v___x_7188_; uint8_t v_isShared_7189_; uint8_t v_isSharedCheck_7196_; 
v_a_7186_ = lean_ctor_get(v___x_7185_, 0);
v_isSharedCheck_7196_ = !lean_is_exclusive(v___x_7185_);
if (v_isSharedCheck_7196_ == 0)
{
v___x_7188_ = v___x_7185_;
v_isShared_7189_ = v_isSharedCheck_7196_;
goto v_resetjp_7187_;
}
else
{
lean_inc(v_a_7186_);
lean_dec(v___x_7185_);
v___x_7188_ = lean_box(0);
v_isShared_7189_ = v_isSharedCheck_7196_;
goto v_resetjp_7187_;
}
v_resetjp_7187_:
{
lean_object* v_fst_7190_; lean_object* v_snd_7191_; lean_object* v___x_7192_; lean_object* v___x_7194_; 
v_fst_7190_ = lean_ctor_get(v_a_7186_, 0);
lean_inc(v_fst_7190_);
v_snd_7191_ = lean_ctor_get(v_a_7186_, 1);
lean_inc(v_snd_7191_);
lean_dec(v_a_7186_);
v___x_7192_ = lean_st_ref_swap(v_moduleRef_7177_, v_snd_7191_);
lean_dec(v___x_7192_);
if (v_isShared_7189_ == 0)
{
lean_ctor_set(v___x_7188_, 0, v_fst_7190_);
v___x_7194_ = v___x_7188_;
goto v_reusejp_7193_;
}
else
{
lean_object* v_reuseFailAlloc_7195_; 
v_reuseFailAlloc_7195_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7195_, 0, v_fst_7190_);
v___x_7194_ = v_reuseFailAlloc_7195_;
goto v_reusejp_7193_;
}
v_reusejp_7193_:
{
return v___x_7194_;
}
}
}
else
{
lean_object* v_a_7197_; lean_object* v___x_7199_; uint8_t v_isShared_7200_; uint8_t v_isSharedCheck_7204_; 
v_a_7197_ = lean_ctor_get(v___x_7185_, 0);
v_isSharedCheck_7204_ = !lean_is_exclusive(v___x_7185_);
if (v_isSharedCheck_7204_ == 0)
{
v___x_7199_ = v___x_7185_;
v_isShared_7200_ = v_isSharedCheck_7204_;
goto v_resetjp_7198_;
}
else
{
lean_inc(v_a_7197_);
lean_dec(v___x_7185_);
v___x_7199_ = lean_box(0);
v_isShared_7200_ = v_isSharedCheck_7204_;
goto v_resetjp_7198_;
}
v_resetjp_7198_:
{
lean_object* v___x_7202_; 
if (v_isShared_7200_ == 0)
{
v___x_7202_ = v___x_7199_;
goto v_reusejp_7201_;
}
else
{
lean_object* v_reuseFailAlloc_7203_; 
v_reuseFailAlloc_7203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7203_, 0, v_a_7197_);
v___x_7202_ = v_reuseFailAlloc_7203_;
goto v_reusejp_7201_;
}
v_reusejp_7201_:
{
return v___x_7202_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___lam__0___boxed(lean_object* v_moduleRef_7205_, lean_object* v_ty_7206_, lean_object* v___y_7207_, lean_object* v___y_7208_, lean_object* v___y_7209_, lean_object* v___y_7210_, lean_object* v___y_7211_){
_start:
{
lean_object* v_res_7212_; 
v_res_7212_ = l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___lam__0(v_moduleRef_7205_, v_ty_7206_, v___y_7207_, v___y_7208_, v___y_7209_, v___y_7210_);
lean_dec(v___y_7210_);
lean_dec_ref(v___y_7209_);
lean_dec(v___y_7208_);
lean_dec_ref(v___y_7207_);
lean_dec(v_moduleRef_7205_);
return v_res_7212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg(lean_object* v_moduleRef_7214_, lean_object* v_ty_7215_, lean_object* v_a_7216_, lean_object* v_a_7217_, lean_object* v_a_7218_, lean_object* v_a_7219_){
_start:
{
lean_object* v___f_7221_; lean_object* v___x_7222_; lean_object* v___x_7223_; lean_object* v___x_7224_; lean_object* v___x_7225_; 
v___f_7221_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_7221_, 0, v_moduleRef_7214_);
lean_closure_set(v___f_7221_, 1, v_ty_7215_);
v___x_7222_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_7218_);
v___x_7223_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___closed__0));
v___x_7224_ = lean_box(0);
v___x_7225_ = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(v___x_7223_, v___x_7222_, v___f_7221_, v___x_7224_, v_a_7216_, v_a_7217_, v_a_7218_, v_a_7219_);
lean_dec_ref(v___x_7222_);
return v___x_7225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___boxed(lean_object* v_moduleRef_7226_, lean_object* v_ty_7227_, lean_object* v_a_7228_, lean_object* v_a_7229_, lean_object* v_a_7230_, lean_object* v_a_7231_, lean_object* v_a_7232_){
_start:
{
lean_object* v_res_7233_; 
v_res_7233_ = l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg(v_moduleRef_7226_, v_ty_7227_, v_a_7228_, v_a_7229_, v_a_7230_, v_a_7231_);
lean_dec(v_a_7231_);
lean_dec_ref(v_a_7230_);
lean_dec(v_a_7229_);
lean_dec_ref(v_a_7228_);
return v_res_7233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches(lean_object* v_00_u03b1_7234_, lean_object* v_moduleRef_7235_, lean_object* v_ty_7236_, lean_object* v_a_7237_, lean_object* v_a_7238_, lean_object* v_a_7239_, lean_object* v_a_7240_){
_start:
{
lean_object* v___x_7242_; 
v___x_7242_ = l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg(v_moduleRef_7235_, v_ty_7236_, v_a_7237_, v_a_7238_, v_a_7239_, v_a_7240_);
return v___x_7242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___boxed(lean_object* v_00_u03b1_7243_, lean_object* v_moduleRef_7244_, lean_object* v_ty_7245_, lean_object* v_a_7246_, lean_object* v_a_7247_, lean_object* v_a_7248_, lean_object* v_a_7249_, lean_object* v_a_7250_){
_start:
{
lean_object* v_res_7251_; 
v_res_7251_ = l_Lean_Meta_LazyDiscrTree_findModuleMatches(v_00_u03b1_7243_, v_moduleRef_7244_, v_ty_7245_, v_a_7246_, v_a_7247_, v_a_7248_, v_a_7249_);
lean_dec(v_a_7249_);
lean_dec_ref(v_a_7248_);
lean_dec(v_a_7247_);
lean_dec_ref(v_a_7246_);
return v_res_7251_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg(lean_object* v_adjustResult_7252_, lean_object* v_j_7253_, size_t v_sz_7254_, size_t v_i_7255_, lean_object* v_bs_7256_){
_start:
{
uint8_t v___x_7257_; 
v___x_7257_ = lean_usize_dec_lt(v_i_7255_, v_sz_7254_);
if (v___x_7257_ == 0)
{
lean_dec(v_j_7253_);
lean_dec(v_adjustResult_7252_);
return v_bs_7256_;
}
else
{
lean_object* v_v_7258_; lean_object* v___x_7259_; lean_object* v_bs_x27_7260_; lean_object* v___x_7261_; size_t v___x_7262_; size_t v___x_7263_; lean_object* v___x_7264_; 
v_v_7258_ = lean_array_uget(v_bs_7256_, v_i_7255_);
v___x_7259_ = lean_unsigned_to_nat(0u);
v_bs_x27_7260_ = lean_array_uset(v_bs_7256_, v_i_7255_, v___x_7259_);
lean_inc(v_adjustResult_7252_);
lean_inc(v_j_7253_);
v___x_7261_ = lean_apply_2(v_adjustResult_7252_, v_j_7253_, v_v_7258_);
v___x_7262_ = ((size_t)1ULL);
v___x_7263_ = lean_usize_add(v_i_7255_, v___x_7262_);
v___x_7264_ = lean_array_uset(v_bs_x27_7260_, v_i_7255_, v___x_7261_);
v_i_7255_ = v___x_7263_;
v_bs_7256_ = v___x_7264_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg___boxed(lean_object* v_adjustResult_7266_, lean_object* v_j_7267_, lean_object* v_sz_7268_, lean_object* v_i_7269_, lean_object* v_bs_7270_){
_start:
{
size_t v_sz_boxed_7271_; size_t v_i_boxed_7272_; lean_object* v_res_7273_; 
v_sz_boxed_7271_ = lean_unbox_usize(v_sz_7268_);
lean_dec(v_sz_7268_);
v_i_boxed_7272_ = lean_unbox_usize(v_i_7269_);
lean_dec(v_i_7269_);
v_res_7273_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg(v_adjustResult_7266_, v_j_7267_, v_sz_boxed_7271_, v_i_boxed_7272_, v_bs_7270_);
return v_res_7273_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg(lean_object* v_adjustResult_7274_, lean_object* v_j_7275_, lean_object* v_as_7276_, size_t v_i_7277_, size_t v_stop_7278_, lean_object* v_b_7279_){
_start:
{
uint8_t v___x_7280_; 
v___x_7280_ = lean_usize_dec_eq(v_i_7277_, v_stop_7278_);
if (v___x_7280_ == 0)
{
lean_object* v___x_7281_; size_t v_sz_7282_; size_t v___x_7283_; lean_object* v___x_7284_; lean_object* v___x_7285_; size_t v___x_7286_; size_t v___x_7287_; 
v___x_7281_ = lean_array_uget_borrowed(v_as_7276_, v_i_7277_);
v_sz_7282_ = lean_array_size(v___x_7281_);
v___x_7283_ = ((size_t)0ULL);
lean_inc(v___x_7281_);
lean_inc(v_j_7275_);
lean_inc(v_adjustResult_7274_);
v___x_7284_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg(v_adjustResult_7274_, v_j_7275_, v_sz_7282_, v___x_7283_, v___x_7281_);
v___x_7285_ = l_Array_append___redArg(v_b_7279_, v___x_7284_);
lean_dec_ref(v___x_7284_);
v___x_7286_ = ((size_t)1ULL);
v___x_7287_ = lean_usize_add(v_i_7277_, v___x_7286_);
v_i_7277_ = v___x_7287_;
v_b_7279_ = v___x_7285_;
goto _start;
}
else
{
lean_dec(v_j_7275_);
lean_dec(v_adjustResult_7274_);
return v_b_7279_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg___boxed(lean_object* v_adjustResult_7289_, lean_object* v_j_7290_, lean_object* v_as_7291_, lean_object* v_i_7292_, lean_object* v_stop_7293_, lean_object* v_b_7294_){
_start:
{
size_t v_i_boxed_7295_; size_t v_stop_boxed_7296_; lean_object* v_res_7297_; 
v_i_boxed_7295_ = lean_unbox_usize(v_i_7292_);
lean_dec(v_i_7292_);
v_stop_boxed_7296_ = lean_unbox_usize(v_stop_7293_);
lean_dec(v_stop_7293_);
v_res_7297_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg(v_adjustResult_7289_, v_j_7290_, v_as_7291_, v_i_boxed_7295_, v_stop_boxed_7296_, v_b_7294_);
lean_dec_ref(v_as_7291_);
return v_res_7297_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg(lean_object* v_n_7298_, lean_object* v_aa_7299_, lean_object* v_adjustResult_7300_, lean_object* v_n_7301_, lean_object* v_j_7302_, lean_object* v_a_7303_){
_start:
{
lean_object* v_zero_7304_; uint8_t v_isZero_7305_; 
v_zero_7304_ = lean_unsigned_to_nat(0u);
v_isZero_7305_ = lean_nat_dec_eq(v_j_7302_, v_zero_7304_);
if (v_isZero_7305_ == 1)
{
lean_dec(v_j_7302_);
lean_dec(v_adjustResult_7300_);
return v_a_7303_;
}
else
{
lean_object* v_one_7306_; lean_object* v_n_7307_; lean_object* v___x_7308_; lean_object* v___x_7309_; lean_object* v_j_7310_; lean_object* v_b_7311_; lean_object* v___x_7312_; uint8_t v___x_7313_; 
v_one_7306_ = lean_unsigned_to_nat(1u);
v_n_7307_ = lean_nat_sub(v_j_7302_, v_one_7306_);
v___x_7308_ = lean_nat_sub(v_n_7301_, v_j_7302_);
lean_dec(v_j_7302_);
v___x_7309_ = lean_nat_sub(v_n_7298_, v_one_7306_);
v_j_7310_ = lean_nat_sub(v___x_7309_, v___x_7308_);
lean_dec(v___x_7308_);
lean_dec(v___x_7309_);
v_b_7311_ = lean_array_fget_borrowed(v_aa_7299_, v_j_7310_);
v___x_7312_ = lean_array_get_size(v_b_7311_);
v___x_7313_ = lean_nat_dec_lt(v_zero_7304_, v___x_7312_);
if (v___x_7313_ == 0)
{
lean_dec(v_j_7310_);
v_j_7302_ = v_n_7307_;
goto _start;
}
else
{
size_t v___x_7315_; size_t v___x_7316_; lean_object* v___x_7317_; 
v___x_7315_ = ((size_t)0ULL);
v___x_7316_ = lean_usize_of_nat(v___x_7312_);
lean_inc(v_adjustResult_7300_);
v___x_7317_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg(v_adjustResult_7300_, v_j_7310_, v_b_7311_, v___x_7315_, v___x_7316_, v_a_7303_);
v_j_7302_ = v_n_7307_;
v_a_7303_ = v___x_7317_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg___boxed(lean_object* v_n_7319_, lean_object* v_aa_7320_, lean_object* v_adjustResult_7321_, lean_object* v_n_7322_, lean_object* v_j_7323_, lean_object* v_a_7324_){
_start:
{
lean_object* v_res_7325_; 
v_res_7325_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg(v_n_7319_, v_aa_7320_, v_adjustResult_7321_, v_n_7322_, v_j_7323_, v_a_7324_);
lean_dec(v_n_7322_);
lean_dec_ref(v_aa_7320_);
lean_dec(v_n_7319_);
return v_res_7325_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg(lean_object* v_n_7326_, lean_object* v_adjustResult_7327_, lean_object* v_aa_7328_, lean_object* v_n_7329_, lean_object* v_j_7330_, lean_object* v_a_7331_){
_start:
{
lean_object* v_zero_7332_; uint8_t v_isZero_7333_; 
v_zero_7332_ = lean_unsigned_to_nat(0u);
v_isZero_7333_ = lean_nat_dec_eq(v_j_7330_, v_zero_7332_);
if (v_isZero_7333_ == 1)
{
lean_dec(v_adjustResult_7327_);
return v_a_7331_;
}
else
{
lean_object* v_one_7334_; lean_object* v_n_7335_; lean_object* v___x_7336_; lean_object* v___x_7337_; lean_object* v_j_7338_; lean_object* v_b_7339_; lean_object* v___x_7340_; uint8_t v___x_7341_; 
v_one_7334_ = lean_unsigned_to_nat(1u);
v_n_7335_ = lean_nat_sub(v_j_7330_, v_one_7334_);
v___x_7336_ = lean_nat_sub(v_n_7329_, v_j_7330_);
v___x_7337_ = lean_nat_sub(v_n_7326_, v_one_7334_);
v_j_7338_ = lean_nat_sub(v___x_7337_, v___x_7336_);
lean_dec(v___x_7336_);
lean_dec(v___x_7337_);
v_b_7339_ = lean_array_fget_borrowed(v_aa_7328_, v_j_7338_);
v___x_7340_ = lean_array_get_size(v_b_7339_);
v___x_7341_ = lean_nat_dec_lt(v_zero_7332_, v___x_7340_);
if (v___x_7341_ == 0)
{
lean_object* v___x_7342_; 
lean_dec(v_j_7338_);
v___x_7342_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg(v_n_7326_, v_aa_7328_, v_adjustResult_7327_, v_n_7329_, v_n_7335_, v_a_7331_);
return v___x_7342_;
}
else
{
size_t v___x_7343_; size_t v___x_7344_; lean_object* v___x_7345_; lean_object* v___x_7346_; 
v___x_7343_ = ((size_t)0ULL);
v___x_7344_ = lean_usize_of_nat(v___x_7340_);
lean_inc(v_adjustResult_7327_);
v___x_7345_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg(v_adjustResult_7327_, v_j_7338_, v_b_7339_, v___x_7343_, v___x_7344_, v_a_7331_);
v___x_7346_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg(v_n_7326_, v_aa_7328_, v_adjustResult_7327_, v_n_7329_, v_n_7335_, v___x_7345_);
return v___x_7346_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg___boxed(lean_object* v_n_7347_, lean_object* v_adjustResult_7348_, lean_object* v_aa_7349_, lean_object* v_n_7350_, lean_object* v_j_7351_, lean_object* v_a_7352_){
_start:
{
lean_object* v_res_7353_; 
v_res_7353_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg(v_n_7347_, v_adjustResult_7348_, v_aa_7349_, v_n_7350_, v_j_7351_, v_a_7352_);
lean_dec(v_j_7351_);
lean_dec(v_n_7350_);
lean_dec_ref(v_aa_7349_);
lean_dec(v_n_7347_);
return v_res_7353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg(lean_object* v_adjustResult_7354_, lean_object* v_mr_7355_, lean_object* v_a_7356_){
_start:
{
lean_object* v_n_7357_; lean_object* v___x_7358_; 
v_n_7357_ = lean_array_get_size(v_mr_7355_);
v___x_7358_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg(v_n_7357_, v_adjustResult_7354_, v_mr_7355_, v_n_7357_, v_n_7357_, v_a_7356_);
return v___x_7358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg___boxed(lean_object* v_adjustResult_7359_, lean_object* v_mr_7360_, lean_object* v_a_7361_){
_start:
{
lean_object* v_res_7362_; 
v_res_7362_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg(v_adjustResult_7359_, v_mr_7360_, v_a_7361_);
lean_dec_ref(v_mr_7360_);
return v_res_7362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg(lean_object* v_moduleTreeRef_7363_, lean_object* v_ref_7364_, lean_object* v_addEntry_7365_, lean_object* v_droppedKeys_7366_, lean_object* v_constantsPerTask_7367_, lean_object* v_droppedEntriesRef_7368_, lean_object* v_adjustResult_7369_, lean_object* v_ty_7370_, lean_object* v_a_7371_, lean_object* v_a_7372_, lean_object* v_a_7373_, lean_object* v_a_7374_){
_start:
{
lean_object* v___x_7376_; 
lean_inc_ref(v_ty_7370_);
v___x_7376_ = l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg(v_moduleTreeRef_7363_, v_ty_7370_, v_a_7371_, v_a_7372_, v_a_7373_, v_a_7374_);
if (lean_obj_tag(v___x_7376_) == 0)
{
lean_object* v_a_7377_; lean_object* v___x_7378_; 
v_a_7377_ = lean_ctor_get(v___x_7376_, 0);
lean_inc(v_a_7377_);
lean_dec_ref_known(v___x_7376_, 1);
v___x_7378_ = l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg(v_ref_7364_, v_addEntry_7365_, v_droppedKeys_7366_, v_constantsPerTask_7367_, v_droppedEntriesRef_7368_, v_ty_7370_, v_a_7371_, v_a_7372_, v_a_7373_, v_a_7374_);
if (lean_obj_tag(v___x_7378_) == 0)
{
lean_object* v_a_7379_; lean_object* v___x_7381_; uint8_t v_isShared_7382_; uint8_t v_isSharedCheck_7392_; 
v_a_7379_ = lean_ctor_get(v___x_7378_, 0);
v_isSharedCheck_7392_ = !lean_is_exclusive(v___x_7378_);
if (v_isSharedCheck_7392_ == 0)
{
v___x_7381_ = v___x_7378_;
v_isShared_7382_ = v_isSharedCheck_7392_;
goto v_resetjp_7380_;
}
else
{
lean_inc(v_a_7379_);
lean_dec(v___x_7378_);
v___x_7381_ = lean_box(0);
v_isShared_7382_ = v_isSharedCheck_7392_;
goto v_resetjp_7380_;
}
v_resetjp_7380_:
{
lean_object* v___x_7383_; lean_object* v___x_7384_; lean_object* v___x_7385_; lean_object* v___x_7386_; lean_object* v___x_7387_; lean_object* v___x_7388_; lean_object* v___x_7390_; 
v___x_7383_ = l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg(v_a_7377_);
v___x_7384_ = l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg(v_a_7379_);
v___x_7385_ = lean_nat_add(v___x_7383_, v___x_7384_);
lean_dec(v___x_7384_);
lean_dec(v___x_7383_);
v___x_7386_ = lean_mk_empty_array_with_capacity(v___x_7385_);
lean_dec(v___x_7385_);
lean_inc(v_adjustResult_7369_);
v___x_7387_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg(v_adjustResult_7369_, v_a_7377_, v___x_7386_);
lean_dec(v_a_7377_);
v___x_7388_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg(v_adjustResult_7369_, v_a_7379_, v___x_7387_);
lean_dec(v_a_7379_);
if (v_isShared_7382_ == 0)
{
lean_ctor_set(v___x_7381_, 0, v___x_7388_);
v___x_7390_ = v___x_7381_;
goto v_reusejp_7389_;
}
else
{
lean_object* v_reuseFailAlloc_7391_; 
v_reuseFailAlloc_7391_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7391_, 0, v___x_7388_);
v___x_7390_ = v_reuseFailAlloc_7391_;
goto v_reusejp_7389_;
}
v_reusejp_7389_:
{
return v___x_7390_;
}
}
}
else
{
lean_object* v_a_7393_; lean_object* v___x_7395_; uint8_t v_isShared_7396_; uint8_t v_isSharedCheck_7400_; 
lean_dec(v_a_7377_);
lean_dec(v_adjustResult_7369_);
v_a_7393_ = lean_ctor_get(v___x_7378_, 0);
v_isSharedCheck_7400_ = !lean_is_exclusive(v___x_7378_);
if (v_isSharedCheck_7400_ == 0)
{
v___x_7395_ = v___x_7378_;
v_isShared_7396_ = v_isSharedCheck_7400_;
goto v_resetjp_7394_;
}
else
{
lean_inc(v_a_7393_);
lean_dec(v___x_7378_);
v___x_7395_ = lean_box(0);
v_isShared_7396_ = v_isSharedCheck_7400_;
goto v_resetjp_7394_;
}
v_resetjp_7394_:
{
lean_object* v___x_7398_; 
if (v_isShared_7396_ == 0)
{
v___x_7398_ = v___x_7395_;
goto v_reusejp_7397_;
}
else
{
lean_object* v_reuseFailAlloc_7399_; 
v_reuseFailAlloc_7399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7399_, 0, v_a_7393_);
v___x_7398_ = v_reuseFailAlloc_7399_;
goto v_reusejp_7397_;
}
v_reusejp_7397_:
{
return v___x_7398_;
}
}
}
}
else
{
lean_object* v_a_7401_; lean_object* v___x_7403_; uint8_t v_isShared_7404_; uint8_t v_isSharedCheck_7408_; 
lean_dec_ref(v_ty_7370_);
lean_dec(v_adjustResult_7369_);
lean_dec(v_droppedEntriesRef_7368_);
lean_dec(v_constantsPerTask_7367_);
lean_dec(v_droppedKeys_7366_);
lean_dec_ref(v_addEntry_7365_);
v_a_7401_ = lean_ctor_get(v___x_7376_, 0);
v_isSharedCheck_7408_ = !lean_is_exclusive(v___x_7376_);
if (v_isSharedCheck_7408_ == 0)
{
v___x_7403_ = v___x_7376_;
v_isShared_7404_ = v_isSharedCheck_7408_;
goto v_resetjp_7402_;
}
else
{
lean_inc(v_a_7401_);
lean_dec(v___x_7376_);
v___x_7403_ = lean_box(0);
v_isShared_7404_ = v_isSharedCheck_7408_;
goto v_resetjp_7402_;
}
v_resetjp_7402_:
{
lean_object* v___x_7406_; 
if (v_isShared_7404_ == 0)
{
v___x_7406_ = v___x_7403_;
goto v_reusejp_7405_;
}
else
{
lean_object* v_reuseFailAlloc_7407_; 
v_reuseFailAlloc_7407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7407_, 0, v_a_7401_);
v___x_7406_ = v_reuseFailAlloc_7407_;
goto v_reusejp_7405_;
}
v_reusejp_7405_:
{
return v___x_7406_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg___boxed(lean_object* v_moduleTreeRef_7409_, lean_object* v_ref_7410_, lean_object* v_addEntry_7411_, lean_object* v_droppedKeys_7412_, lean_object* v_constantsPerTask_7413_, lean_object* v_droppedEntriesRef_7414_, lean_object* v_adjustResult_7415_, lean_object* v_ty_7416_, lean_object* v_a_7417_, lean_object* v_a_7418_, lean_object* v_a_7419_, lean_object* v_a_7420_, lean_object* v_a_7421_){
_start:
{
lean_object* v_res_7422_; 
v_res_7422_ = l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg(v_moduleTreeRef_7409_, v_ref_7410_, v_addEntry_7411_, v_droppedKeys_7412_, v_constantsPerTask_7413_, v_droppedEntriesRef_7414_, v_adjustResult_7415_, v_ty_7416_, v_a_7417_, v_a_7418_, v_a_7419_, v_a_7420_);
lean_dec(v_a_7420_);
lean_dec_ref(v_a_7419_);
lean_dec(v_a_7418_);
lean_dec_ref(v_a_7417_);
lean_dec(v_ref_7410_);
return v_res_7422_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatchesExt(lean_object* v_00_u03b1_7423_, lean_object* v_00_u03b2_7424_, lean_object* v_moduleTreeRef_7425_, lean_object* v_ref_7426_, lean_object* v_addEntry_7427_, lean_object* v_droppedKeys_7428_, lean_object* v_constantsPerTask_7429_, lean_object* v_droppedEntriesRef_7430_, lean_object* v_adjustResult_7431_, lean_object* v_ty_7432_, lean_object* v_a_7433_, lean_object* v_a_7434_, lean_object* v_a_7435_, lean_object* v_a_7436_){
_start:
{
lean_object* v___x_7438_; 
v___x_7438_ = l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg(v_moduleTreeRef_7425_, v_ref_7426_, v_addEntry_7427_, v_droppedKeys_7428_, v_constantsPerTask_7429_, v_droppedEntriesRef_7430_, v_adjustResult_7431_, v_ty_7432_, v_a_7433_, v_a_7434_, v_a_7435_, v_a_7436_);
return v___x_7438_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatchesExt___boxed(lean_object* v_00_u03b1_7439_, lean_object* v_00_u03b2_7440_, lean_object* v_moduleTreeRef_7441_, lean_object* v_ref_7442_, lean_object* v_addEntry_7443_, lean_object* v_droppedKeys_7444_, lean_object* v_constantsPerTask_7445_, lean_object* v_droppedEntriesRef_7446_, lean_object* v_adjustResult_7447_, lean_object* v_ty_7448_, lean_object* v_a_7449_, lean_object* v_a_7450_, lean_object* v_a_7451_, lean_object* v_a_7452_, lean_object* v_a_7453_){
_start:
{
lean_object* v_res_7454_; 
v_res_7454_ = l_Lean_Meta_LazyDiscrTree_findMatchesExt(v_00_u03b1_7439_, v_00_u03b2_7440_, v_moduleTreeRef_7441_, v_ref_7442_, v_addEntry_7443_, v_droppedKeys_7444_, v_constantsPerTask_7445_, v_droppedEntriesRef_7446_, v_adjustResult_7447_, v_ty_7448_, v_a_7449_, v_a_7450_, v_a_7451_, v_a_7452_);
lean_dec(v_a_7452_);
lean_dec_ref(v_a_7451_);
lean_dec(v_a_7450_);
lean_dec_ref(v_a_7449_);
lean_dec(v_ref_7442_);
return v_res_7454_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0(lean_object* v_00_u03b1_7455_, lean_object* v_00_u03b2_7456_, lean_object* v_adjustResult_7457_, lean_object* v_mr_7458_, lean_object* v_a_7459_){
_start:
{
lean_object* v___x_7460_; 
v___x_7460_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg(v_adjustResult_7457_, v_mr_7458_, v_a_7459_);
return v___x_7460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___boxed(lean_object* v_00_u03b1_7461_, lean_object* v_00_u03b2_7462_, lean_object* v_adjustResult_7463_, lean_object* v_mr_7464_, lean_object* v_a_7465_){
_start:
{
lean_object* v_res_7466_; 
v_res_7466_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0(v_00_u03b1_7461_, v_00_u03b2_7462_, v_adjustResult_7463_, v_mr_7464_, v_a_7465_);
lean_dec_ref(v_mr_7464_);
return v_res_7466_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0(lean_object* v_00_u03b1_7467_, lean_object* v_00_u03b2_7468_, lean_object* v_adjustResult_7469_, lean_object* v_j_7470_, size_t v_sz_7471_, size_t v_i_7472_, lean_object* v_bs_7473_){
_start:
{
lean_object* v___x_7474_; 
v___x_7474_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg(v_adjustResult_7469_, v_j_7470_, v_sz_7471_, v_i_7472_, v_bs_7473_);
return v___x_7474_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___boxed(lean_object* v_00_u03b1_7475_, lean_object* v_00_u03b2_7476_, lean_object* v_adjustResult_7477_, lean_object* v_j_7478_, lean_object* v_sz_7479_, lean_object* v_i_7480_, lean_object* v_bs_7481_){
_start:
{
size_t v_sz_boxed_7482_; size_t v_i_boxed_7483_; lean_object* v_res_7484_; 
v_sz_boxed_7482_ = lean_unbox_usize(v_sz_7479_);
lean_dec(v_sz_7479_);
v_i_boxed_7483_ = lean_unbox_usize(v_i_7480_);
lean_dec(v_i_7480_);
v_res_7484_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0(v_00_u03b1_7475_, v_00_u03b2_7476_, v_adjustResult_7477_, v_j_7478_, v_sz_boxed_7482_, v_i_boxed_7483_, v_bs_7481_);
return v_res_7484_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1(lean_object* v_00_u03b1_7485_, lean_object* v_00_u03b2_7486_, lean_object* v_adjustResult_7487_, lean_object* v_j_7488_, lean_object* v_as_7489_, size_t v_i_7490_, size_t v_stop_7491_, lean_object* v_b_7492_){
_start:
{
lean_object* v___x_7493_; 
v___x_7493_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg(v_adjustResult_7487_, v_j_7488_, v_as_7489_, v_i_7490_, v_stop_7491_, v_b_7492_);
return v___x_7493_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___boxed(lean_object* v_00_u03b1_7494_, lean_object* v_00_u03b2_7495_, lean_object* v_adjustResult_7496_, lean_object* v_j_7497_, lean_object* v_as_7498_, lean_object* v_i_7499_, lean_object* v_stop_7500_, lean_object* v_b_7501_){
_start:
{
size_t v_i_boxed_7502_; size_t v_stop_boxed_7503_; lean_object* v_res_7504_; 
v_i_boxed_7502_ = lean_unbox_usize(v_i_7499_);
lean_dec(v_i_7499_);
v_stop_boxed_7503_ = lean_unbox_usize(v_stop_7500_);
lean_dec(v_stop_7500_);
v_res_7504_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1(v_00_u03b1_7494_, v_00_u03b2_7495_, v_adjustResult_7496_, v_j_7497_, v_as_7498_, v_i_boxed_7502_, v_stop_boxed_7503_, v_b_7501_);
lean_dec_ref(v_as_7498_);
return v_res_7504_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2(lean_object* v_00_u03b2_7505_, lean_object* v_n_7506_, lean_object* v_00_u03b1_7507_, lean_object* v_adjustResult_7508_, lean_object* v_aa_7509_, lean_object* v_n_7510_, lean_object* v_j_7511_, lean_object* v_a_7512_, lean_object* v_a_7513_){
_start:
{
lean_object* v___x_7514_; 
v___x_7514_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg(v_n_7506_, v_adjustResult_7508_, v_aa_7509_, v_n_7510_, v_j_7511_, v_a_7513_);
return v___x_7514_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___boxed(lean_object* v_00_u03b2_7515_, lean_object* v_n_7516_, lean_object* v_00_u03b1_7517_, lean_object* v_adjustResult_7518_, lean_object* v_aa_7519_, lean_object* v_n_7520_, lean_object* v_j_7521_, lean_object* v_a_7522_, lean_object* v_a_7523_){
_start:
{
lean_object* v_res_7524_; 
v_res_7524_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2(v_00_u03b2_7515_, v_n_7516_, v_00_u03b1_7517_, v_adjustResult_7518_, v_aa_7519_, v_n_7520_, v_j_7521_, v_a_7522_, v_a_7523_);
lean_dec(v_j_7521_);
lean_dec(v_n_7520_);
lean_dec_ref(v_aa_7519_);
lean_dec(v_n_7516_);
return v_res_7524_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3(lean_object* v_00_u03b2_7525_, lean_object* v_n_7526_, lean_object* v_00_u03b1_7527_, lean_object* v_aa_7528_, lean_object* v_adjustResult_7529_, lean_object* v_n_7530_, lean_object* v_j_7531_, lean_object* v_a_7532_, lean_object* v_a_7533_){
_start:
{
lean_object* v___x_7534_; 
v___x_7534_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg(v_n_7526_, v_aa_7528_, v_adjustResult_7529_, v_n_7530_, v_j_7531_, v_a_7533_);
return v___x_7534_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___boxed(lean_object* v_00_u03b2_7535_, lean_object* v_n_7536_, lean_object* v_00_u03b1_7537_, lean_object* v_aa_7538_, lean_object* v_adjustResult_7539_, lean_object* v_n_7540_, lean_object* v_j_7541_, lean_object* v_a_7542_, lean_object* v_a_7543_){
_start:
{
lean_object* v_res_7544_; 
v_res_7544_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3(v_00_u03b2_7535_, v_n_7536_, v_00_u03b1_7537_, v_aa_7538_, v_adjustResult_7539_, v_n_7540_, v_j_7541_, v_a_7542_, v_a_7543_);
lean_dec(v_n_7540_);
lean_dec_ref(v_aa_7538_);
lean_dec(v_n_7536_);
return v_res_7544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg___lam__0(lean_object* v_x_7545_, lean_object* v_v_7546_){
_start:
{
lean_inc(v_v_7546_);
return v_v_7546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg___lam__0___boxed(lean_object* v_x_7547_, lean_object* v_v_7548_){
_start:
{
lean_object* v_res_7549_; 
v_res_7549_ = l_Lean_Meta_LazyDiscrTree_findMatches___redArg___lam__0(v_x_7547_, v_v_7548_);
lean_dec(v_v_7548_);
lean_dec(v_x_7547_);
return v_res_7549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg(lean_object* v_ref_7551_, lean_object* v_addEntry_7552_, lean_object* v_droppedKeys_7553_, lean_object* v_constantsPerTask_7554_, lean_object* v_droppedEntriesRef_7555_, lean_object* v_ty_7556_, lean_object* v_a_7557_, lean_object* v_a_7558_, lean_object* v_a_7559_, lean_object* v_a_7560_){
_start:
{
lean_object* v___f_7562_; lean_object* v___x_7563_; 
v___f_7562_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_findMatches___redArg___closed__0));
lean_inc(v_droppedEntriesRef_7555_);
lean_inc(v_droppedKeys_7553_);
lean_inc_ref(v_addEntry_7552_);
v___x_7563_ = l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg(v_addEntry_7552_, v_droppedKeys_7553_, v_droppedEntriesRef_7555_, v_a_7557_, v_a_7558_, v_a_7559_, v_a_7560_);
if (lean_obj_tag(v___x_7563_) == 0)
{
lean_object* v_a_7564_; lean_object* v___x_7565_; 
v_a_7564_ = lean_ctor_get(v___x_7563_, 0);
lean_inc(v_a_7564_);
lean_dec_ref_known(v___x_7563_, 1);
v___x_7565_ = l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg(v_a_7564_, v_ref_7551_, v_addEntry_7552_, v_droppedKeys_7553_, v_constantsPerTask_7554_, v_droppedEntriesRef_7555_, v___f_7562_, v_ty_7556_, v_a_7557_, v_a_7558_, v_a_7559_, v_a_7560_);
return v___x_7565_;
}
else
{
lean_object* v_a_7566_; lean_object* v___x_7568_; uint8_t v_isShared_7569_; uint8_t v_isSharedCheck_7573_; 
lean_dec_ref(v_ty_7556_);
lean_dec(v_droppedEntriesRef_7555_);
lean_dec(v_constantsPerTask_7554_);
lean_dec(v_droppedKeys_7553_);
lean_dec_ref(v_addEntry_7552_);
v_a_7566_ = lean_ctor_get(v___x_7563_, 0);
v_isSharedCheck_7573_ = !lean_is_exclusive(v___x_7563_);
if (v_isSharedCheck_7573_ == 0)
{
v___x_7568_ = v___x_7563_;
v_isShared_7569_ = v_isSharedCheck_7573_;
goto v_resetjp_7567_;
}
else
{
lean_inc(v_a_7566_);
lean_dec(v___x_7563_);
v___x_7568_ = lean_box(0);
v_isShared_7569_ = v_isSharedCheck_7573_;
goto v_resetjp_7567_;
}
v_resetjp_7567_:
{
lean_object* v___x_7571_; 
if (v_isShared_7569_ == 0)
{
v___x_7571_ = v___x_7568_;
goto v_reusejp_7570_;
}
else
{
lean_object* v_reuseFailAlloc_7572_; 
v_reuseFailAlloc_7572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7572_, 0, v_a_7566_);
v___x_7571_ = v_reuseFailAlloc_7572_;
goto v_reusejp_7570_;
}
v_reusejp_7570_:
{
return v___x_7571_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg___boxed(lean_object* v_ref_7574_, lean_object* v_addEntry_7575_, lean_object* v_droppedKeys_7576_, lean_object* v_constantsPerTask_7577_, lean_object* v_droppedEntriesRef_7578_, lean_object* v_ty_7579_, lean_object* v_a_7580_, lean_object* v_a_7581_, lean_object* v_a_7582_, lean_object* v_a_7583_, lean_object* v_a_7584_){
_start:
{
lean_object* v_res_7585_; 
v_res_7585_ = l_Lean_Meta_LazyDiscrTree_findMatches___redArg(v_ref_7574_, v_addEntry_7575_, v_droppedKeys_7576_, v_constantsPerTask_7577_, v_droppedEntriesRef_7578_, v_ty_7579_, v_a_7580_, v_a_7581_, v_a_7582_, v_a_7583_);
lean_dec(v_a_7583_);
lean_dec_ref(v_a_7582_);
lean_dec(v_a_7581_);
lean_dec_ref(v_a_7580_);
lean_dec(v_ref_7574_);
return v_res_7585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches(lean_object* v_00_u03b1_7586_, lean_object* v_ref_7587_, lean_object* v_addEntry_7588_, lean_object* v_droppedKeys_7589_, lean_object* v_constantsPerTask_7590_, lean_object* v_droppedEntriesRef_7591_, lean_object* v_ty_7592_, lean_object* v_a_7593_, lean_object* v_a_7594_, lean_object* v_a_7595_, lean_object* v_a_7596_){
_start:
{
lean_object* v___x_7598_; 
v___x_7598_ = l_Lean_Meta_LazyDiscrTree_findMatches___redArg(v_ref_7587_, v_addEntry_7588_, v_droppedKeys_7589_, v_constantsPerTask_7590_, v_droppedEntriesRef_7591_, v_ty_7592_, v_a_7593_, v_a_7594_, v_a_7595_, v_a_7596_);
return v___x_7598_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___boxed(lean_object* v_00_u03b1_7599_, lean_object* v_ref_7600_, lean_object* v_addEntry_7601_, lean_object* v_droppedKeys_7602_, lean_object* v_constantsPerTask_7603_, lean_object* v_droppedEntriesRef_7604_, lean_object* v_ty_7605_, lean_object* v_a_7606_, lean_object* v_a_7607_, lean_object* v_a_7608_, lean_object* v_a_7609_, lean_object* v_a_7610_){
_start:
{
lean_object* v_res_7611_; 
v_res_7611_ = l_Lean_Meta_LazyDiscrTree_findMatches(v_00_u03b1_7599_, v_ref_7600_, v_addEntry_7601_, v_droppedKeys_7602_, v_constantsPerTask_7603_, v_droppedEntriesRef_7604_, v_ty_7605_, v_a_7606_, v_a_7607_, v_a_7608_, v_a_7609_);
lean_dec(v_a_7609_);
lean_dec_ref(v_a_7608_);
lean_dec(v_a_7607_);
lean_dec_ref(v_a_7606_);
lean_dec(v_ref_7600_);
return v_res_7611_;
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
