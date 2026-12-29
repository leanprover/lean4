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
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_ptr_tag(v___x_369_) == 0)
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
if (lean_ptr_tag(v_x_400_) == 5)
{
lean_object* v_fn_407_; lean_object* v_arg_408_; lean_object* v___x_409_; 
v_fn_407_ = lean_ctor_get(v_x_400_, 0);
lean_inc_ref(v_fn_407_);
v_arg_408_ = lean_ctor_get(v_x_400_, 1);
lean_inc_ref_n(v_arg_408_, 2);
lean_dec_ref_known(v_x_400_, 2);
v___x_409_ = l_Lean_Meta_LazyDiscrTree_MatchClone_ignoreArg(v_arg_408_, v_x_399_, v_infos_398_, v_a_402_, v_a_403_, v_a_404_, v_a_405_);
if (lean_ptr_tag(v___x_409_) == 0)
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
switch(lean_ptr_tag(v_f_490_))
{
case 9:
{
lean_object* v_a_491_; 
lean_dec_ref(v_e_489_);
v_a_491_ = lean_ctor_get(v_f_490_, 0);
lean_inc_ref(v_a_491_);
lean_dec_ref_known(v_f_490_, 1);
if (lean_ptr_tag(v_a_491_) == 0)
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
if (!lean_is_scalar(v___x_528_))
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
else
{
return v___x_528_;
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
if (lean_ptr_tag(v___x_561_) == 0)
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
if (lean_ptr_tag(v___x_628_) == 0)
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
if (lean_ptr_tag(v___x_651_) == 0)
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
lean_object* v___y_764_; uint16_t v___y_774_; uint8_t v___y_775_; lean_object* v___y_776_; lean_object* v___y_777_; lean_object* v___y_778_; uint8_t v___y_779_; uint8_t v___y_780_; lean_object* v_toCold_785_; lean_object* v_currRecDepth_786_; lean_object* v_ref_787_; uint16_t v_optionFlags_788_; uint8_t v_suppressElabErrors_789_; uint8_t v_checkDeprecated_790_; uint8_t v_isRecordingDeps_791_; lean_object* v_maxRecDepth_792_; lean_object* v_cancelTk_x3f_793_; 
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
if (lean_ptr_tag(v___y_764_) == 0)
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
v___x_782_ = lean_nat_add(v___y_778_, v___x_781_);
lean_inc_ref(v___y_777_);
v___x_783_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_783_, 0, v___y_777_);
lean_ctor_set(v___x_783_, 1, v___x_782_);
lean_ctor_set(v___x_783_, 2, v___y_776_);
lean_ctor_set_uint16(v___x_783_, sizeof(void*)*3, v___y_774_);
lean_ctor_set_uint8(v___x_783_, sizeof(void*)*3 + 2, v___y_775_);
lean_ctor_set_uint8(v___x_783_, sizeof(void*)*3 + 3, v___y_780_);
lean_ctor_set_uint8(v___x_783_, sizeof(void*)*3 + 4, v___y_779_);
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
v___y_774_ = v_optionFlags_788_;
v___y_775_ = v_suppressElabErrors_789_;
v___y_776_ = v_ref_787_;
v___y_777_ = v_toCold_785_;
v___y_778_ = v_currRecDepth_786_;
v___y_779_ = v_isRecordingDeps_791_;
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
v___y_774_ = v_optionFlags_788_;
v___y_775_ = v_suppressElabErrors_789_;
v___y_776_ = v_ref_787_;
v___y_777_ = v_toCold_785_;
v___y_778_ = v_currRecDepth_786_;
v___y_779_ = v_isRecordingDeps_791_;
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
if (!lean_is_scalar(v_x_817_))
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
else
{
return v_x_816_;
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
lean_object* v_xs_849_; lean_object* v_es_850_; lean_object* v___x_851_; lean_object* v_source_852_; lean_object* v_target_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
v_xs_849_ = lean_ensure_exclusive_array(v_source_845_);
v_es_850_ = lean_array_fget_borrowed(v_xs_849_, v_i_844_);
v___x_851_ = lean_box(0);
v_source_852_ = lean_array_fset_exclusive_no_dec(v_xs_849_, v_i_844_, v___x_851_);
v_target_853_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_target_846_, v_es_850_);
v___x_854_ = lean_unsigned_to_nat(1u);
v___x_855_ = lean_nat_add(v_i_844_, v___x_854_);
lean_dec(v_i_844_);
v_i_844_ = v___x_855_;
v_source_845_ = v_source_852_;
v_target_846_ = v_target_853_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10___redArg(lean_object* v_data_857_){
_start:
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v_nbuckets_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; 
v___x_858_ = lean_array_get_size(v_data_857_);
v___x_859_ = lean_unsigned_to_nat(2u);
v_nbuckets_860_ = lean_nat_mul(v___x_858_, v___x_859_);
v___x_861_ = lean_unsigned_to_nat(0u);
v___x_862_ = lean_box(0);
v___x_863_ = lean_mk_array(v_nbuckets_860_, v___x_862_);
v___x_864_ = lean_array_propagate_mark(v_data_857_, v___x_863_);
v___x_865_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v___x_861_, v_data_857_, v___x_864_);
return v___x_865_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11___redArg(lean_object* v_a_866_, lean_object* v_b_867_, lean_object* v_x_868_){
_start:
{
if (!lean_is_scalar(v_x_868_))
{
lean_object* v_key_869_; lean_object* v_value_870_; lean_object* v_tail_871_; lean_object* v___x_873_; uint8_t v_isShared_874_; uint8_t v_isSharedCheck_883_; 
v_key_869_ = lean_ctor_get(v_x_868_, 0);
v_value_870_ = lean_ctor_get(v_x_868_, 1);
v_tail_871_ = lean_ctor_get(v_x_868_, 2);
v_isSharedCheck_883_ = !lean_is_exclusive(v_x_868_);
if (v_isSharedCheck_883_ == 0)
{
v___x_873_ = v_x_868_;
v_isShared_874_ = v_isSharedCheck_883_;
goto v_resetjp_872_;
}
else
{
lean_inc(v_tail_871_);
lean_inc(v_value_870_);
lean_inc(v_key_869_);
lean_dec(v_x_868_);
v___x_873_ = lean_box(0);
v_isShared_874_ = v_isSharedCheck_883_;
goto v_resetjp_872_;
}
v_resetjp_872_:
{
uint8_t v___x_875_; 
v___x_875_ = l_Lean_ExprStructEq_beq(v_key_869_, v_a_866_);
if (v___x_875_ == 0)
{
lean_object* v___x_876_; lean_object* v___x_878_; 
v___x_876_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11___redArg(v_a_866_, v_b_867_, v_tail_871_);
if (v_isShared_874_ == 0)
{
lean_ctor_set(v___x_873_, 2, v___x_876_);
v___x_878_ = v___x_873_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v_key_869_);
lean_ctor_set(v_reuseFailAlloc_879_, 1, v_value_870_);
lean_ctor_set(v_reuseFailAlloc_879_, 2, v___x_876_);
v___x_878_ = v_reuseFailAlloc_879_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
return v___x_878_;
}
}
else
{
lean_object* v___x_881_; 
lean_dec(v_value_870_);
lean_dec(v_key_869_);
if (v_isShared_874_ == 0)
{
lean_ctor_set(v___x_873_, 1, v_b_867_);
lean_ctor_set(v___x_873_, 0, v_a_866_);
v___x_881_ = v___x_873_;
goto v_reusejp_880_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v_a_866_);
lean_ctor_set(v_reuseFailAlloc_882_, 1, v_b_867_);
lean_ctor_set(v_reuseFailAlloc_882_, 2, v_tail_871_);
v___x_881_ = v_reuseFailAlloc_882_;
goto v_reusejp_880_;
}
v_reusejp_880_:
{
return v___x_881_;
}
}
}
}
else
{
lean_dec(v_b_867_);
lean_dec_ref(v_a_866_);
return v_x_868_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg(lean_object* v_a_884_, lean_object* v_x_885_){
_start:
{
if (!lean_is_scalar(v_x_885_))
{
lean_object* v_key_887_; lean_object* v_tail_888_; uint8_t v___x_889_; 
v_key_887_ = lean_ctor_get(v_x_885_, 0);
v_tail_888_ = lean_ctor_get(v_x_885_, 2);
v___x_889_ = l_Lean_ExprStructEq_beq(v_key_887_, v_a_884_);
if (v___x_889_ == 0)
{
v_x_885_ = v_tail_888_;
goto _start;
}
else
{
return v___x_889_;
}
}
else
{
uint8_t v___x_886_; 
v___x_886_ = 0;
return v___x_886_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg___boxed(lean_object* v_a_891_, lean_object* v_x_892_){
_start:
{
uint8_t v_res_893_; lean_object* v_r_894_; 
v_res_893_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg(v_a_891_, v_x_892_);
lean_dec(v_x_892_);
lean_dec_ref(v_a_891_);
v_r_894_ = lean_box(v_res_893_);
return v_r_894_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5___redArg(lean_object* v_m_895_, lean_object* v_a_896_, lean_object* v_b_897_){
_start:
{
lean_object* v_size_898_; lean_object* v_buckets_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_942_; 
v_size_898_ = lean_ctor_get(v_m_895_, 0);
v_buckets_899_ = lean_ctor_get(v_m_895_, 1);
v_isSharedCheck_942_ = !lean_is_exclusive(v_m_895_);
if (v_isSharedCheck_942_ == 0)
{
v___x_901_ = v_m_895_;
v_isShared_902_ = v_isSharedCheck_942_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_buckets_899_);
lean_inc(v_size_898_);
lean_dec(v_m_895_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_942_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v___x_903_; uint64_t v___x_904_; uint64_t v___x_905_; uint64_t v___x_906_; uint64_t v_fold_907_; uint64_t v___x_908_; uint64_t v___x_909_; uint64_t v___x_910_; size_t v___x_911_; size_t v___x_912_; size_t v___x_913_; size_t v___x_914_; size_t v___x_915_; lean_object* v_bkt_916_; uint8_t v___x_917_; 
v___x_903_ = lean_array_get_size(v_buckets_899_);
v___x_904_ = l_Lean_ExprStructEq_hash(v_a_896_);
v___x_905_ = 32ULL;
v___x_906_ = lean_uint64_shift_right(v___x_904_, v___x_905_);
v_fold_907_ = lean_uint64_xor(v___x_904_, v___x_906_);
v___x_908_ = 16ULL;
v___x_909_ = lean_uint64_shift_right(v_fold_907_, v___x_908_);
v___x_910_ = lean_uint64_xor(v_fold_907_, v___x_909_);
v___x_911_ = lean_uint64_to_usize(v___x_910_);
v___x_912_ = lean_usize_of_nat(v___x_903_);
v___x_913_ = ((size_t)1ULL);
v___x_914_ = lean_usize_sub(v___x_912_, v___x_913_);
v___x_915_ = lean_usize_land(v___x_911_, v___x_914_);
v_bkt_916_ = lean_array_uget_borrowed(v_buckets_899_, v___x_915_);
v___x_917_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg(v_a_896_, v_bkt_916_);
if (v___x_917_ == 0)
{
lean_object* v___x_918_; lean_object* v_size_x27_919_; lean_object* v___x_920_; lean_object* v_buckets_x27_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; uint8_t v___x_927_; 
v___x_918_ = lean_unsigned_to_nat(1u);
v_size_x27_919_ = lean_nat_add(v_size_898_, v___x_918_);
lean_dec(v_size_898_);
lean_inc(v_bkt_916_);
v___x_920_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_920_, 0, v_a_896_);
lean_ctor_set(v___x_920_, 1, v_b_897_);
lean_ctor_set(v___x_920_, 2, v_bkt_916_);
v_buckets_x27_921_ = lean_array_uset(v_buckets_899_, v___x_915_, v___x_920_);
v___x_922_ = lean_unsigned_to_nat(4u);
v___x_923_ = lean_nat_mul(v_size_x27_919_, v___x_922_);
v___x_924_ = lean_unsigned_to_nat(3u);
v___x_925_ = lean_nat_div(v___x_923_, v___x_924_);
lean_dec(v___x_923_);
v___x_926_ = lean_array_get_size(v_buckets_x27_921_);
v___x_927_ = lean_nat_dec_le(v___x_925_, v___x_926_);
lean_dec(v___x_925_);
if (v___x_927_ == 0)
{
lean_object* v_val_928_; lean_object* v___x_930_; 
v_val_928_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10___redArg(v_buckets_x27_921_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 1, v_val_928_);
lean_ctor_set(v___x_901_, 0, v_size_x27_919_);
v___x_930_ = v___x_901_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v_size_x27_919_);
lean_ctor_set(v_reuseFailAlloc_931_, 1, v_val_928_);
v___x_930_ = v_reuseFailAlloc_931_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
return v___x_930_;
}
}
else
{
lean_object* v___x_933_; 
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 1, v_buckets_x27_921_);
lean_ctor_set(v___x_901_, 0, v_size_x27_919_);
v___x_933_ = v___x_901_;
goto v_reusejp_932_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v_size_x27_919_);
lean_ctor_set(v_reuseFailAlloc_934_, 1, v_buckets_x27_921_);
v___x_933_ = v_reuseFailAlloc_934_;
goto v_reusejp_932_;
}
v_reusejp_932_:
{
return v___x_933_;
}
}
}
else
{
lean_object* v___x_935_; lean_object* v_buckets_x27_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_940_; 
lean_inc(v_bkt_916_);
v___x_935_ = lean_box(0);
v_buckets_x27_936_ = lean_array_uset(v_buckets_899_, v___x_915_, v___x_935_);
v___x_937_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11___redArg(v_a_896_, v_b_897_, v_bkt_916_);
v___x_938_ = lean_array_uset(v_buckets_x27_936_, v___x_915_, v___x_937_);
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 1, v___x_938_);
v___x_940_ = v___x_901_;
goto v_reusejp_939_;
}
else
{
lean_object* v_reuseFailAlloc_941_; 
v_reuseFailAlloc_941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_941_, 0, v_size_898_);
lean_ctor_set(v_reuseFailAlloc_941_, 1, v___x_938_);
v___x_940_ = v_reuseFailAlloc_941_;
goto v_reusejp_939_;
}
v_reusejp_939_:
{
return v___x_940_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__2(lean_object* v_a_943_, lean_object* v_e_944_, lean_object* v_a_945_){
_start:
{
lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; 
v___x_947_ = lean_st_ref_take(v_a_943_);
v___x_948_ = lean_box(0);
v___x_949_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5___redArg(v___x_947_, v_e_944_, v_a_945_);
v___x_950_ = lean_st_ref_put(v_a_943_, v___x_949_);
return v___x_948_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__2___boxed(lean_object* v_a_951_, lean_object* v_e_952_, lean_object* v_a_953_, lean_object* v___y_954_){
_start:
{
lean_object* v_res_955_; 
v_res_955_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__2(v_a_951_, v_e_952_, v_a_953_);
lean_dec(v_a_951_);
return v_res_955_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_956_, lean_object* v_x_957_){
_start:
{
if (!lean_is_scalar(v_x_957_))
{
lean_object* v_key_959_; lean_object* v_value_960_; lean_object* v_tail_961_; uint8_t v___x_962_; 
v_key_959_ = lean_ctor_get(v_x_957_, 0);
v_value_960_ = lean_ctor_get(v_x_957_, 1);
v_tail_961_ = lean_ctor_get(v_x_957_, 2);
v___x_962_ = l_Lean_ExprStructEq_beq(v_key_959_, v_a_956_);
if (v___x_962_ == 0)
{
v_x_957_ = v_tail_961_;
goto _start;
}
else
{
lean_object* v___x_964_; 
lean_inc(v_value_960_);
v___x_964_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_964_, 0, v_value_960_);
return v___x_964_;
}
}
else
{
lean_object* v___x_958_; 
v___x_958_ = lean_box(0);
return v___x_958_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_965_, lean_object* v_x_966_){
_start:
{
lean_object* v_res_967_; 
v_res_967_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg(v_a_965_, v_x_966_);
lean_dec(v_x_966_);
lean_dec_ref(v_a_965_);
return v_res_967_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg(lean_object* v_m_968_, lean_object* v_a_969_){
_start:
{
lean_object* v_buckets_970_; lean_object* v___x_971_; uint64_t v___x_972_; uint64_t v___x_973_; uint64_t v___x_974_; uint64_t v_fold_975_; uint64_t v___x_976_; uint64_t v___x_977_; uint64_t v___x_978_; size_t v___x_979_; size_t v___x_980_; size_t v___x_981_; size_t v___x_982_; size_t v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; 
v_buckets_970_ = lean_ctor_get(v_m_968_, 1);
v___x_971_ = lean_array_get_size(v_buckets_970_);
v___x_972_ = l_Lean_ExprStructEq_hash(v_a_969_);
v___x_973_ = 32ULL;
v___x_974_ = lean_uint64_shift_right(v___x_972_, v___x_973_);
v_fold_975_ = lean_uint64_xor(v___x_972_, v___x_974_);
v___x_976_ = 16ULL;
v___x_977_ = lean_uint64_shift_right(v_fold_975_, v___x_976_);
v___x_978_ = lean_uint64_xor(v_fold_975_, v___x_977_);
v___x_979_ = lean_uint64_to_usize(v___x_978_);
v___x_980_ = lean_usize_of_nat(v___x_971_);
v___x_981_ = ((size_t)1ULL);
v___x_982_ = lean_usize_sub(v___x_980_, v___x_981_);
v___x_983_ = lean_usize_land(v___x_979_, v___x_982_);
v___x_984_ = lean_array_uget_borrowed(v_buckets_970_, v___x_983_);
v___x_985_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg(v_a_969_, v___x_984_);
return v___x_985_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_986_, lean_object* v_a_987_){
_start:
{
lean_object* v_res_988_; 
v_res_988_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg(v_m_986_, v_a_987_);
lean_dec_ref(v_a_987_);
lean_dec_ref(v_m_986_);
return v_res_988_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0(lean_object* v_00_u03b1_989_, lean_object* v_x_990_, lean_object* v___y_991_, lean_object* v___y_992_){
_start:
{
lean_object* v___x_994_; lean_object* v___x_995_; 
v___x_994_ = lean_apply_1(v_x_990_, lean_box(0));
v___x_995_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_995_, 0, v___x_994_);
return v___x_995_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0___boxed(lean_object* v_00_u03b1_996_, lean_object* v_x_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_){
_start:
{
lean_object* v_res_1001_; 
v_res_1001_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0(v_00_u03b1_996_, v_x_997_, v___y_998_, v___y_999_);
lean_dec(v___y_999_);
lean_dec_ref(v___y_998_);
return v_res_1001_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__3(lean_object* v_pre_1003_, lean_object* v_post_1004_, size_t v_sz_1005_, size_t v_i_1006_, lean_object* v_bs_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_){
_start:
{
uint8_t v___x_1012_; 
v___x_1012_ = lean_usize_dec_lt(v_i_1006_, v_sz_1005_);
if (v___x_1012_ == 0)
{
lean_object* v___x_1013_; 
lean_dec_ref(v_post_1004_);
lean_dec_ref(v_pre_1003_);
v___x_1013_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1013_, 0, v_bs_1007_);
return v___x_1013_;
}
else
{
lean_object* v_v_1014_; lean_object* v___x_1015_; lean_object* v_bs_x27_1016_; lean_object* v___x_1017_; 
v_v_1014_ = lean_array_uget(v_bs_1007_, v_i_1006_);
v___x_1015_ = lean_unsigned_to_nat(0u);
v_bs_x27_1016_ = lean_array_uset(v_bs_1007_, v_i_1006_, v___x_1015_);
lean_inc_ref(v_post_1004_);
lean_inc_ref(v_pre_1003_);
v___x_1017_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1003_, v_post_1004_, v_v_1014_, v___y_1008_, v___y_1009_, v___y_1010_);
if (lean_ptr_tag(v___x_1017_) == 0)
{
lean_object* v_a_1018_; size_t v___x_1019_; size_t v___x_1020_; lean_object* v___x_1021_; 
v_a_1018_ = lean_ctor_get(v___x_1017_, 0);
lean_inc(v_a_1018_);
lean_dec_ref_known(v___x_1017_, 1);
v___x_1019_ = ((size_t)1ULL);
v___x_1020_ = lean_usize_add(v_i_1006_, v___x_1019_);
v___x_1021_ = lean_array_uset(v_bs_x27_1016_, v_i_1006_, v_a_1018_);
v_i_1006_ = v___x_1020_;
v_bs_1007_ = v___x_1021_;
goto _start;
}
else
{
lean_object* v_a_1023_; lean_object* v___x_1025_; uint8_t v_isShared_1026_; uint8_t v_isSharedCheck_1030_; 
lean_dec_ref(v_bs_x27_1016_);
lean_dec_ref(v_post_1004_);
lean_dec_ref(v_pre_1003_);
v_a_1023_ = lean_ctor_get(v___x_1017_, 0);
v_isSharedCheck_1030_ = !lean_is_exclusive(v___x_1017_);
if (v_isSharedCheck_1030_ == 0)
{
v___x_1025_ = v___x_1017_;
v_isShared_1026_ = v_isSharedCheck_1030_;
goto v_resetjp_1024_;
}
else
{
lean_inc(v_a_1023_);
lean_dec(v___x_1017_);
v___x_1025_ = lean_box(0);
v_isShared_1026_ = v_isSharedCheck_1030_;
goto v_resetjp_1024_;
}
v_resetjp_1024_:
{
lean_object* v___x_1028_; 
if (v_isShared_1026_ == 0)
{
v___x_1028_ = v___x_1025_;
goto v_reusejp_1027_;
}
else
{
lean_object* v_reuseFailAlloc_1029_; 
v_reuseFailAlloc_1029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1029_, 0, v_a_1023_);
v___x_1028_ = v_reuseFailAlloc_1029_;
goto v_reusejp_1027_;
}
v_reusejp_1027_:
{
return v___x_1028_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1(lean_object* v___x_1033_, lean_object* v_pre_1034_, lean_object* v_e_1035_, lean_object* v_post_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_){
_start:
{
lean_object* v___x_1041_; 
v___x_1041_ = l_Lean_Core_checkSystem(v___x_1033_, v___y_1038_, v___y_1039_);
if (lean_ptr_tag(v___x_1041_) == 0)
{
lean_object* v___x_1042_; 
lean_dec_ref_known(v___x_1041_, 1);
lean_inc_ref(v_pre_1034_);
lean_inc(v___y_1039_);
lean_inc_ref(v___y_1038_);
lean_inc_ref(v_e_1035_);
v___x_1042_ = lean_apply_4(v_pre_1034_, v_e_1035_, v___y_1038_, v___y_1039_, lean_box(0));
if (lean_ptr_tag(v___x_1042_) == 0)
{
lean_object* v_a_1043_; lean_object* v___x_1045_; uint8_t v_isShared_1046_; uint8_t v_isSharedCheck_1177_; 
v_a_1043_ = lean_ctor_get(v___x_1042_, 0);
v_isSharedCheck_1177_ = !lean_is_exclusive(v___x_1042_);
if (v_isSharedCheck_1177_ == 0)
{
v___x_1045_ = v___x_1042_;
v_isShared_1046_ = v_isSharedCheck_1177_;
goto v_resetjp_1044_;
}
else
{
lean_inc(v_a_1043_);
lean_dec(v___x_1042_);
v___x_1045_ = lean_box(0);
v_isShared_1046_ = v_isSharedCheck_1177_;
goto v_resetjp_1044_;
}
v_resetjp_1044_:
{
lean_object* v___y_1048_; lean_object* v_f_1049_; lean_object* v_args_1050_; lean_object* v___y_1068_; 
switch(lean_obj_tag(v_a_1043_))
{
case 0:
{
lean_object* v_e_1167_; lean_object* v___x_1169_; 
lean_dec_ref(v_post_1036_);
lean_dec_ref(v_e_1035_);
lean_dec_ref(v_pre_1034_);
v_e_1167_ = lean_ctor_get(v_a_1043_, 0);
lean_inc_ref(v_e_1167_);
lean_dec_ref_known(v_a_1043_, 1);
if (v_isShared_1046_ == 0)
{
lean_ctor_set(v___x_1045_, 0, v_e_1167_);
v___x_1169_ = v___x_1045_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v_e_1167_);
v___x_1169_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
return v___x_1169_;
}
}
case 1:
{
lean_object* v_e_1171_; lean_object* v___x_1172_; 
lean_del_object(v___x_1045_);
lean_dec_ref(v_e_1035_);
v_e_1171_ = lean_ctor_get(v_a_1043_, 0);
lean_inc_ref(v_e_1171_);
lean_dec_ref_known(v_a_1043_, 1);
lean_inc_ref(v_post_1036_);
lean_inc_ref(v_pre_1034_);
v___x_1172_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1034_, v_post_1036_, v_e_1171_, v___y_1037_, v___y_1038_, v___y_1039_);
if (lean_ptr_tag(v___x_1172_) == 0)
{
lean_object* v_a_1173_; lean_object* v___x_1174_; 
v_a_1173_ = lean_ctor_get(v___x_1172_, 0);
lean_inc(v_a_1173_);
lean_dec_ref_known(v___x_1172_, 1);
v___x_1174_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v_a_1173_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1174_;
}
else
{
lean_dec_ref(v_post_1036_);
lean_dec_ref(v_pre_1034_);
return v___x_1172_;
}
}
case 2:
{
lean_object* v_e_x3f_1175_; 
lean_del_object(v___x_1045_);
v_e_x3f_1175_ = lean_ctor_get(v_a_1043_, 0);
lean_inc(v_e_x3f_1175_);
lean_dec_ref_known(v_a_1043_, 1);
if (!lean_is_scalar(v_e_x3f_1175_))
{
lean_object* v_val_1176_; 
lean_dec_ref(v_e_1035_);
v_val_1176_ = lean_ctor_get(v_e_x3f_1175_, 0);
lean_inc(v_val_1176_);
lean_dec_ref_known(v_e_x3f_1175_, 1);
v___y_1068_ = v_val_1176_;
goto v___jp_1067_;
}
else
{
v___y_1068_ = v_e_1035_;
goto v___jp_1067_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1047_:
{
lean_object* v___x_1051_; 
lean_inc_ref(v_post_1036_);
lean_inc_ref(v_pre_1034_);
v___x_1051_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1034_, v_post_1036_, v_f_1049_, v___y_1037_, v___y_1038_, v___y_1039_);
if (lean_ptr_tag(v___x_1051_) == 0)
{
lean_object* v_a_1052_; size_t v_sz_1053_; size_t v___x_1054_; lean_object* v___x_1055_; 
v_a_1052_ = lean_ctor_get(v___x_1051_, 0);
lean_inc(v_a_1052_);
lean_dec_ref_known(v___x_1051_, 1);
v_sz_1053_ = lean_array_size(v_args_1050_);
v___x_1054_ = ((size_t)0ULL);
lean_inc_ref(v_post_1036_);
lean_inc_ref(v_pre_1034_);
v___x_1055_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__3(v_pre_1034_, v_post_1036_, v_sz_1053_, v___x_1054_, v_args_1050_, v___y_1037_, v___y_1038_, v___y_1039_);
if (lean_ptr_tag(v___x_1055_) == 0)
{
lean_object* v_a_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; 
v_a_1056_ = lean_ctor_get(v___x_1055_, 0);
lean_inc(v_a_1056_);
lean_dec_ref_known(v___x_1055_, 1);
v___x_1057_ = l_Lean_Expr_updateAppN(v___y_1048_, v_a_1052_, v_a_1056_);
lean_dec(v_a_1056_);
lean_dec_ref(v___y_1048_);
v___x_1058_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___x_1057_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1058_;
}
else
{
lean_object* v_a_1059_; lean_object* v___x_1061_; uint8_t v_isShared_1062_; uint8_t v_isSharedCheck_1066_; 
lean_dec(v_a_1052_);
lean_dec_ref(v___y_1048_);
lean_dec_ref(v_post_1036_);
lean_dec_ref(v_pre_1034_);
v_a_1059_ = lean_ctor_get(v___x_1055_, 0);
v_isSharedCheck_1066_ = !lean_is_exclusive(v___x_1055_);
if (v_isSharedCheck_1066_ == 0)
{
v___x_1061_ = v___x_1055_;
v_isShared_1062_ = v_isSharedCheck_1066_;
goto v_resetjp_1060_;
}
else
{
lean_inc(v_a_1059_);
lean_dec(v___x_1055_);
v___x_1061_ = lean_box(0);
v_isShared_1062_ = v_isSharedCheck_1066_;
goto v_resetjp_1060_;
}
v_resetjp_1060_:
{
lean_object* v___x_1064_; 
if (v_isShared_1062_ == 0)
{
v___x_1064_ = v___x_1061_;
goto v_reusejp_1063_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v_a_1059_);
v___x_1064_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1063_;
}
v_reusejp_1063_:
{
return v___x_1064_;
}
}
}
}
else
{
lean_dec_ref(v_args_1050_);
lean_dec_ref(v___y_1048_);
lean_dec_ref(v_post_1036_);
lean_dec_ref(v_pre_1034_);
return v___x_1051_;
}
}
v___jp_1067_:
{
switch(lean_ptr_tag(v___y_1068_))
{
case 7:
{
lean_object* v_binderName_1069_; lean_object* v_binderType_1070_; lean_object* v_body_1071_; uint8_t v_binderInfo_1072_; lean_object* v___x_1073_; 
v_binderName_1069_ = lean_ctor_get(v___y_1068_, 0);
v_binderType_1070_ = lean_ctor_get(v___y_1068_, 1);
v_body_1071_ = lean_ctor_get(v___y_1068_, 2);
v_binderInfo_1072_ = lean_ctor_get_uint8(v___y_1068_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1070_);
lean_inc_ref(v_post_1036_);
lean_inc_ref(v_pre_1034_);
v___x_1073_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1034_, v_post_1036_, v_binderType_1070_, v___y_1037_, v___y_1038_, v___y_1039_);
if (lean_ptr_tag(v___x_1073_) == 0)
{
lean_object* v_a_1074_; lean_object* v___x_1075_; 
v_a_1074_ = lean_ctor_get(v___x_1073_, 0);
lean_inc(v_a_1074_);
lean_dec_ref_known(v___x_1073_, 1);
lean_inc_ref(v_body_1071_);
lean_inc_ref(v_post_1036_);
lean_inc_ref(v_pre_1034_);
v___x_1075_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1034_, v_post_1036_, v_body_1071_, v___y_1037_, v___y_1038_, v___y_1039_);
if (lean_ptr_tag(v___x_1075_) == 0)
{
lean_object* v_a_1076_; size_t v___x_1077_; size_t v___x_1078_; uint8_t v___x_1079_; 
v_a_1076_ = lean_ctor_get(v___x_1075_, 0);
lean_inc(v_a_1076_);
lean_dec_ref_known(v___x_1075_, 1);
v___x_1077_ = lean_ptr_addr(v_binderType_1070_);
v___x_1078_ = lean_ptr_addr(v_a_1074_);
v___x_1079_ = lean_usize_dec_eq(v___x_1077_, v___x_1078_);
if (v___x_1079_ == 0)
{
lean_object* v___x_1080_; lean_object* v___x_1081_; 
lean_inc(v_binderName_1069_);
lean_dec_ref_known(v___y_1068_, 3);
v___x_1080_ = l_Lean_Expr_forallE___override(v_binderName_1069_, v_a_1074_, v_a_1076_, v_binderInfo_1072_);
v___x_1081_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___x_1080_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1081_;
}
else
{
size_t v___x_1082_; size_t v___x_1083_; uint8_t v___x_1084_; 
v___x_1082_ = lean_ptr_addr(v_body_1071_);
v___x_1083_ = lean_ptr_addr(v_a_1076_);
v___x_1084_ = lean_usize_dec_eq(v___x_1082_, v___x_1083_);
if (v___x_1084_ == 0)
{
lean_object* v___x_1085_; lean_object* v___x_1086_; 
lean_inc(v_binderName_1069_);
lean_dec_ref_known(v___y_1068_, 3);
v___x_1085_ = l_Lean_Expr_forallE___override(v_binderName_1069_, v_a_1074_, v_a_1076_, v_binderInfo_1072_);
v___x_1086_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___x_1085_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1086_;
}
else
{
uint8_t v___x_1087_; 
v___x_1087_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1072_, v_binderInfo_1072_);
if (v___x_1087_ == 0)
{
lean_object* v___x_1088_; lean_object* v___x_1089_; 
lean_inc(v_binderName_1069_);
lean_dec_ref_known(v___y_1068_, 3);
v___x_1088_ = l_Lean_Expr_forallE___override(v_binderName_1069_, v_a_1074_, v_a_1076_, v_binderInfo_1072_);
v___x_1089_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___x_1088_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1089_;
}
else
{
lean_object* v___x_1090_; 
lean_dec(v_a_1076_);
lean_dec(v_a_1074_);
v___x_1090_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___y_1068_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1090_;
}
}
}
}
else
{
lean_dec(v_a_1074_);
lean_dec_ref_known(v___y_1068_, 3);
lean_dec_ref(v_post_1036_);
lean_dec_ref(v_pre_1034_);
return v___x_1075_;
}
}
else
{
lean_dec_ref_known(v___y_1068_, 3);
lean_dec_ref(v_post_1036_);
lean_dec_ref(v_pre_1034_);
return v___x_1073_;
}
}
case 6:
{
lean_object* v_binderName_1091_; lean_object* v_binderType_1092_; lean_object* v_body_1093_; uint8_t v_binderInfo_1094_; lean_object* v___x_1095_; 
v_binderName_1091_ = lean_ctor_get(v___y_1068_, 0);
v_binderType_1092_ = lean_ctor_get(v___y_1068_, 1);
v_body_1093_ = lean_ctor_get(v___y_1068_, 2);
v_binderInfo_1094_ = lean_ctor_get_uint8(v___y_1068_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1092_);
lean_inc_ref(v_post_1036_);
lean_inc_ref(v_pre_1034_);
v___x_1095_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1034_, v_post_1036_, v_binderType_1092_, v___y_1037_, v___y_1038_, v___y_1039_);
if (lean_ptr_tag(v___x_1095_) == 0)
{
lean_object* v_a_1096_; lean_object* v___x_1097_; 
v_a_1096_ = lean_ctor_get(v___x_1095_, 0);
lean_inc(v_a_1096_);
lean_dec_ref_known(v___x_1095_, 1);
lean_inc_ref(v_body_1093_);
lean_inc_ref(v_post_1036_);
lean_inc_ref(v_pre_1034_);
v___x_1097_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1034_, v_post_1036_, v_body_1093_, v___y_1037_, v___y_1038_, v___y_1039_);
if (lean_ptr_tag(v___x_1097_) == 0)
{
lean_object* v_a_1098_; size_t v___x_1099_; size_t v___x_1100_; uint8_t v___x_1101_; 
v_a_1098_ = lean_ctor_get(v___x_1097_, 0);
lean_inc(v_a_1098_);
lean_dec_ref_known(v___x_1097_, 1);
v___x_1099_ = lean_ptr_addr(v_binderType_1092_);
v___x_1100_ = lean_ptr_addr(v_a_1096_);
v___x_1101_ = lean_usize_dec_eq(v___x_1099_, v___x_1100_);
if (v___x_1101_ == 0)
{
lean_object* v___x_1102_; lean_object* v___x_1103_; 
lean_inc(v_binderName_1091_);
lean_dec_ref_known(v___y_1068_, 3);
v___x_1102_ = l_Lean_Expr_lam___override(v_binderName_1091_, v_a_1096_, v_a_1098_, v_binderInfo_1094_);
v___x_1103_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___x_1102_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1103_;
}
else
{
size_t v___x_1104_; size_t v___x_1105_; uint8_t v___x_1106_; 
v___x_1104_ = lean_ptr_addr(v_body_1093_);
v___x_1105_ = lean_ptr_addr(v_a_1098_);
v___x_1106_ = lean_usize_dec_eq(v___x_1104_, v___x_1105_);
if (v___x_1106_ == 0)
{
lean_object* v___x_1107_; lean_object* v___x_1108_; 
lean_inc(v_binderName_1091_);
lean_dec_ref_known(v___y_1068_, 3);
v___x_1107_ = l_Lean_Expr_lam___override(v_binderName_1091_, v_a_1096_, v_a_1098_, v_binderInfo_1094_);
v___x_1108_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___x_1107_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1108_;
}
else
{
uint8_t v___x_1109_; 
v___x_1109_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1094_, v_binderInfo_1094_);
if (v___x_1109_ == 0)
{
lean_object* v___x_1110_; lean_object* v___x_1111_; 
lean_inc(v_binderName_1091_);
lean_dec_ref_known(v___y_1068_, 3);
v___x_1110_ = l_Lean_Expr_lam___override(v_binderName_1091_, v_a_1096_, v_a_1098_, v_binderInfo_1094_);
v___x_1111_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___x_1110_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1111_;
}
else
{
lean_object* v___x_1112_; 
lean_dec(v_a_1098_);
lean_dec(v_a_1096_);
v___x_1112_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___y_1068_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1112_;
}
}
}
}
else
{
lean_dec(v_a_1096_);
lean_dec_ref_known(v___y_1068_, 3);
lean_dec_ref(v_post_1036_);
lean_dec_ref(v_pre_1034_);
return v___x_1097_;
}
}
else
{
lean_dec_ref_known(v___y_1068_, 3);
lean_dec_ref(v_post_1036_);
lean_dec_ref(v_pre_1034_);
return v___x_1095_;
}
}
case 8:
{
lean_object* v_declName_1113_; lean_object* v_type_1114_; lean_object* v_value_1115_; lean_object* v_body_1116_; uint8_t v_nondep_1117_; lean_object* v___x_1118_; 
v_declName_1113_ = lean_ctor_get(v___y_1068_, 0);
v_type_1114_ = lean_ctor_get(v___y_1068_, 1);
v_value_1115_ = lean_ctor_get(v___y_1068_, 2);
v_body_1116_ = lean_ctor_get(v___y_1068_, 3);
v_nondep_1117_ = lean_ctor_get_uint8(v___y_1068_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_1114_);
lean_inc_ref(v_post_1036_);
lean_inc_ref(v_pre_1034_);
v___x_1118_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1034_, v_post_1036_, v_type_1114_, v___y_1037_, v___y_1038_, v___y_1039_);
if (lean_ptr_tag(v___x_1118_) == 0)
{
lean_object* v_a_1119_; lean_object* v___x_1120_; 
v_a_1119_ = lean_ctor_get(v___x_1118_, 0);
lean_inc(v_a_1119_);
lean_dec_ref_known(v___x_1118_, 1);
lean_inc_ref(v_value_1115_);
lean_inc_ref(v_post_1036_);
lean_inc_ref(v_pre_1034_);
v___x_1120_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1034_, v_post_1036_, v_value_1115_, v___y_1037_, v___y_1038_, v___y_1039_);
if (lean_ptr_tag(v___x_1120_) == 0)
{
lean_object* v_a_1121_; lean_object* v___x_1122_; 
v_a_1121_ = lean_ctor_get(v___x_1120_, 0);
lean_inc(v_a_1121_);
lean_dec_ref_known(v___x_1120_, 1);
lean_inc_ref(v_body_1116_);
lean_inc_ref(v_post_1036_);
lean_inc_ref(v_pre_1034_);
v___x_1122_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1034_, v_post_1036_, v_body_1116_, v___y_1037_, v___y_1038_, v___y_1039_);
if (lean_ptr_tag(v___x_1122_) == 0)
{
lean_object* v_a_1123_; size_t v___x_1124_; size_t v___x_1125_; uint8_t v___x_1126_; 
v_a_1123_ = lean_ctor_get(v___x_1122_, 0);
lean_inc(v_a_1123_);
lean_dec_ref_known(v___x_1122_, 1);
v___x_1124_ = lean_ptr_addr(v_type_1114_);
v___x_1125_ = lean_ptr_addr(v_a_1119_);
v___x_1126_ = lean_usize_dec_eq(v___x_1124_, v___x_1125_);
if (v___x_1126_ == 0)
{
lean_object* v___x_1127_; lean_object* v___x_1128_; 
lean_inc(v_declName_1113_);
lean_dec_ref_known(v___y_1068_, 4);
v___x_1127_ = l_Lean_Expr_letE___override(v_declName_1113_, v_a_1119_, v_a_1121_, v_a_1123_, v_nondep_1117_);
v___x_1128_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___x_1127_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1128_;
}
else
{
size_t v___x_1129_; size_t v___x_1130_; uint8_t v___x_1131_; 
v___x_1129_ = lean_ptr_addr(v_value_1115_);
v___x_1130_ = lean_ptr_addr(v_a_1121_);
v___x_1131_ = lean_usize_dec_eq(v___x_1129_, v___x_1130_);
if (v___x_1131_ == 0)
{
lean_object* v___x_1132_; lean_object* v___x_1133_; 
lean_inc(v_declName_1113_);
lean_dec_ref_known(v___y_1068_, 4);
v___x_1132_ = l_Lean_Expr_letE___override(v_declName_1113_, v_a_1119_, v_a_1121_, v_a_1123_, v_nondep_1117_);
v___x_1133_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___x_1132_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1133_;
}
else
{
size_t v___x_1134_; size_t v___x_1135_; uint8_t v___x_1136_; 
v___x_1134_ = lean_ptr_addr(v_body_1116_);
v___x_1135_ = lean_ptr_addr(v_a_1123_);
v___x_1136_ = lean_usize_dec_eq(v___x_1134_, v___x_1135_);
if (v___x_1136_ == 0)
{
lean_object* v___x_1137_; lean_object* v___x_1138_; 
lean_inc(v_declName_1113_);
lean_dec_ref_known(v___y_1068_, 4);
v___x_1137_ = l_Lean_Expr_letE___override(v_declName_1113_, v_a_1119_, v_a_1121_, v_a_1123_, v_nondep_1117_);
v___x_1138_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___x_1137_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1138_;
}
else
{
lean_object* v___x_1139_; 
lean_dec(v_a_1123_);
lean_dec(v_a_1121_);
lean_dec(v_a_1119_);
v___x_1139_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___y_1068_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1139_;
}
}
}
}
else
{
lean_dec(v_a_1121_);
lean_dec(v_a_1119_);
lean_dec_ref_known(v___y_1068_, 4);
lean_dec_ref(v_post_1036_);
lean_dec_ref(v_pre_1034_);
return v___x_1122_;
}
}
else
{
lean_dec(v_a_1119_);
lean_dec_ref_known(v___y_1068_, 4);
lean_dec_ref(v_post_1036_);
lean_dec_ref(v_pre_1034_);
return v___x_1120_;
}
}
else
{
lean_dec_ref_known(v___y_1068_, 4);
lean_dec_ref(v_post_1036_);
lean_dec_ref(v_pre_1034_);
return v___x_1118_;
}
}
case 5:
{
lean_object* v___x_1140_; uint8_t v___x_1141_; 
v___x_1140_ = l_Lean_Expr_getAppFn(v___y_1068_);
v___x_1141_ = l_Lean_Expr_isApp(v___y_1068_);
if (v___x_1141_ == 0)
{
lean_object* v___x_1142_; 
v___x_1142_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___y_1048_ = v___y_1068_;
v_f_1049_ = v___x_1140_;
v_args_1050_ = v___x_1142_;
goto v___jp_1047_;
}
else
{
lean_object* v___x_1143_; lean_object* v___x_1144_; 
v___x_1143_ = l_Lean_Expr_getAppNumArgs(v___y_1068_);
v___x_1144_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1143_, v___y_1068_);
lean_dec(v___x_1143_);
v___y_1048_ = v___y_1068_;
v_f_1049_ = v___x_1140_;
v_args_1050_ = v___x_1144_;
goto v___jp_1047_;
}
}
case 10:
{
lean_object* v_data_1145_; lean_object* v_expr_1146_; lean_object* v___x_1147_; 
v_data_1145_ = lean_ctor_get(v___y_1068_, 0);
v_expr_1146_ = lean_ctor_get(v___y_1068_, 1);
lean_inc_ref(v_expr_1146_);
lean_inc_ref(v_post_1036_);
lean_inc_ref(v_pre_1034_);
v___x_1147_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1034_, v_post_1036_, v_expr_1146_, v___y_1037_, v___y_1038_, v___y_1039_);
if (lean_ptr_tag(v___x_1147_) == 0)
{
lean_object* v_a_1148_; size_t v___x_1149_; size_t v___x_1150_; uint8_t v___x_1151_; 
v_a_1148_ = lean_ctor_get(v___x_1147_, 0);
lean_inc(v_a_1148_);
lean_dec_ref_known(v___x_1147_, 1);
v___x_1149_ = lean_ptr_addr(v_expr_1146_);
v___x_1150_ = lean_ptr_addr(v_a_1148_);
v___x_1151_ = lean_usize_dec_eq(v___x_1149_, v___x_1150_);
if (v___x_1151_ == 0)
{
lean_object* v___x_1152_; lean_object* v___x_1153_; 
lean_inc(v_data_1145_);
lean_dec_ref_known(v___y_1068_, 2);
v___x_1152_ = l_Lean_Expr_mdata___override(v_data_1145_, v_a_1148_);
v___x_1153_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___x_1152_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1153_;
}
else
{
lean_object* v___x_1154_; 
lean_dec(v_a_1148_);
v___x_1154_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___y_1068_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1154_;
}
}
else
{
lean_dec_ref_known(v___y_1068_, 2);
lean_dec_ref(v_post_1036_);
lean_dec_ref(v_pre_1034_);
return v___x_1147_;
}
}
case 11:
{
lean_object* v_typeName_1155_; lean_object* v_idx_1156_; lean_object* v_struct_1157_; lean_object* v___x_1158_; 
v_typeName_1155_ = lean_ctor_get(v___y_1068_, 0);
v_idx_1156_ = lean_ctor_get(v___y_1068_, 1);
v_struct_1157_ = lean_ctor_get(v___y_1068_, 2);
lean_inc_ref(v_struct_1157_);
lean_inc_ref(v_post_1036_);
lean_inc_ref(v_pre_1034_);
v___x_1158_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1034_, v_post_1036_, v_struct_1157_, v___y_1037_, v___y_1038_, v___y_1039_);
if (lean_ptr_tag(v___x_1158_) == 0)
{
lean_object* v_a_1159_; size_t v___x_1160_; size_t v___x_1161_; uint8_t v___x_1162_; 
v_a_1159_ = lean_ctor_get(v___x_1158_, 0);
lean_inc(v_a_1159_);
lean_dec_ref_known(v___x_1158_, 1);
v___x_1160_ = lean_ptr_addr(v_struct_1157_);
v___x_1161_ = lean_ptr_addr(v_a_1159_);
v___x_1162_ = lean_usize_dec_eq(v___x_1160_, v___x_1161_);
if (v___x_1162_ == 0)
{
lean_object* v___x_1163_; lean_object* v___x_1164_; 
lean_inc(v_idx_1156_);
lean_inc(v_typeName_1155_);
lean_dec_ref_known(v___y_1068_, 3);
v___x_1163_ = l_Lean_Expr_proj___override(v_typeName_1155_, v_idx_1156_, v_a_1159_);
v___x_1164_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___x_1163_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1164_;
}
else
{
lean_object* v___x_1165_; 
lean_dec(v_a_1159_);
v___x_1165_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___y_1068_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1165_;
}
}
else
{
lean_dec_ref_known(v___y_1068_, 3);
lean_dec_ref(v_post_1036_);
lean_dec_ref(v_pre_1034_);
return v___x_1158_;
}
}
default: 
{
lean_object* v___x_1166_; 
v___x_1166_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1034_, v_post_1036_, v___y_1068_, v___y_1037_, v___y_1038_, v___y_1039_);
return v___x_1166_;
}
}
}
}
}
else
{
lean_object* v_a_1178_; lean_object* v___x_1180_; uint8_t v_isShared_1181_; uint8_t v_isSharedCheck_1185_; 
lean_dec_ref(v_post_1036_);
lean_dec_ref(v_e_1035_);
lean_dec_ref(v_pre_1034_);
v_a_1178_ = lean_ctor_get(v___x_1042_, 0);
v_isSharedCheck_1185_ = !lean_is_exclusive(v___x_1042_);
if (v_isSharedCheck_1185_ == 0)
{
v___x_1180_ = v___x_1042_;
v_isShared_1181_ = v_isSharedCheck_1185_;
goto v_resetjp_1179_;
}
else
{
lean_inc(v_a_1178_);
lean_dec(v___x_1042_);
v___x_1180_ = lean_box(0);
v_isShared_1181_ = v_isSharedCheck_1185_;
goto v_resetjp_1179_;
}
v_resetjp_1179_:
{
lean_object* v___x_1183_; 
if (v_isShared_1181_ == 0)
{
v___x_1183_ = v___x_1180_;
goto v_reusejp_1182_;
}
else
{
lean_object* v_reuseFailAlloc_1184_; 
v_reuseFailAlloc_1184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1184_, 0, v_a_1178_);
v___x_1183_ = v_reuseFailAlloc_1184_;
goto v_reusejp_1182_;
}
v_reusejp_1182_:
{
return v___x_1183_;
}
}
}
}
else
{
lean_object* v_a_1186_; lean_object* v___x_1188_; uint8_t v_isShared_1189_; uint8_t v_isSharedCheck_1193_; 
lean_dec_ref(v_post_1036_);
lean_dec_ref(v_e_1035_);
lean_dec_ref(v_pre_1034_);
v_a_1186_ = lean_ctor_get(v___x_1041_, 0);
v_isSharedCheck_1193_ = !lean_is_exclusive(v___x_1041_);
if (v_isSharedCheck_1193_ == 0)
{
v___x_1188_ = v___x_1041_;
v_isShared_1189_ = v_isSharedCheck_1193_;
goto v_resetjp_1187_;
}
else
{
lean_inc(v_a_1186_);
lean_dec(v___x_1041_);
v___x_1188_ = lean_box(0);
v_isShared_1189_ = v_isSharedCheck_1193_;
goto v_resetjp_1187_;
}
v_resetjp_1187_:
{
lean_object* v___x_1191_; 
if (v_isShared_1189_ == 0)
{
v___x_1191_ = v___x_1188_;
goto v_reusejp_1190_;
}
else
{
lean_object* v_reuseFailAlloc_1192_; 
v_reuseFailAlloc_1192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1192_, 0, v_a_1186_);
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
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___boxed(lean_object* v___x_1194_, lean_object* v_pre_1195_, lean_object* v_e_1196_, lean_object* v_post_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_){
_start:
{
lean_object* v_res_1202_; 
v_res_1202_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1(v___x_1194_, v_pre_1195_, v_e_1196_, v_post_1197_, v___y_1198_, v___y_1199_, v___y_1200_);
lean_dec(v___y_1200_);
lean_dec_ref(v___y_1199_);
lean_dec(v___y_1198_);
return v_res_1202_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(lean_object* v_pre_1203_, lean_object* v_post_1204_, lean_object* v_e_1205_, lean_object* v_a_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_){
_start:
{
lean_object* v___x_1210_; lean_object* v___x_1211_; 
lean_inc(v_a_1206_);
v___x_1210_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1210_, 0, lean_box(0));
lean_closure_set(v___x_1210_, 1, lean_box(0));
lean_closure_set(v___x_1210_, 2, v_a_1206_);
v___x_1211_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0(lean_box(0), v___x_1210_, v___y_1207_, v___y_1208_);
if (lean_ptr_tag(v___x_1211_) == 0)
{
lean_object* v_a_1212_; lean_object* v___x_1214_; uint8_t v_isShared_1215_; uint8_t v_isSharedCheck_1243_; 
v_a_1212_ = lean_ctor_get(v___x_1211_, 0);
v_isSharedCheck_1243_ = !lean_is_exclusive(v___x_1211_);
if (v_isSharedCheck_1243_ == 0)
{
v___x_1214_ = v___x_1211_;
v_isShared_1215_ = v_isSharedCheck_1243_;
goto v_resetjp_1213_;
}
else
{
lean_inc(v_a_1212_);
lean_dec(v___x_1211_);
v___x_1214_ = lean_box(0);
v_isShared_1215_ = v_isSharedCheck_1243_;
goto v_resetjp_1213_;
}
v_resetjp_1213_:
{
lean_object* v___x_1216_; 
v___x_1216_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg(v_a_1212_, v_e_1205_);
lean_dec(v_a_1212_);
if (!lean_is_scalar(v___x_1216_))
{
lean_object* v_val_1239_; lean_object* v___x_1241_; 
lean_dec_ref(v_e_1205_);
lean_dec_ref(v_post_1204_);
lean_dec_ref(v_pre_1203_);
v_val_1239_ = lean_ctor_get(v___x_1216_, 0);
lean_inc(v_val_1239_);
lean_dec_ref_known(v___x_1216_, 1);
if (v_isShared_1215_ == 0)
{
lean_ctor_set(v___x_1214_, 0, v_val_1239_);
v___x_1241_ = v___x_1214_;
goto v_reusejp_1240_;
}
else
{
lean_object* v_reuseFailAlloc_1242_; 
v_reuseFailAlloc_1242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1242_, 0, v_val_1239_);
v___x_1241_ = v_reuseFailAlloc_1242_;
goto v_reusejp_1240_;
}
v_reusejp_1240_:
{
return v___x_1241_;
}
}
else
{
lean_object* v___x_1217_; lean_object* v___f_1218_; lean_object* v___x_1219_; 
lean_del_object(v___x_1214_);
v___x_1217_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___closed__0));
lean_inc_ref(v_e_1205_);
v___f_1218_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___boxed), 8, 4);
lean_closure_set(v___f_1218_, 0, v___x_1217_);
lean_closure_set(v___f_1218_, 1, v_pre_1203_);
lean_closure_set(v___f_1218_, 2, v_e_1205_);
lean_closure_set(v___f_1218_, 3, v_post_1204_);
v___x_1219_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___redArg(v___f_1218_, v_a_1206_, v___y_1207_, v___y_1208_);
if (lean_ptr_tag(v___x_1219_) == 0)
{
lean_object* v_a_1220_; lean_object* v___f_1221_; lean_object* v___x_1222_; 
v_a_1220_ = lean_ctor_get(v___x_1219_, 0);
lean_inc_n(v_a_1220_, 2);
lean_dec_ref_known(v___x_1219_, 1);
lean_inc(v_a_1206_);
v___f_1221_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_1221_, 0, v_a_1206_);
lean_closure_set(v___f_1221_, 1, v_e_1205_);
lean_closure_set(v___f_1221_, 2, v_a_1220_);
v___x_1222_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__0(lean_box(0), v___f_1221_, v___y_1207_, v___y_1208_);
if (lean_ptr_tag(v___x_1222_) == 0)
{
lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1229_; 
v_isSharedCheck_1229_ = !lean_is_exclusive(v___x_1222_);
if (v_isSharedCheck_1229_ == 0)
{
lean_object* v_unused_1230_; 
v_unused_1230_ = lean_ctor_get(v___x_1222_, 0);
lean_dec(v_unused_1230_);
v___x_1224_ = v___x_1222_;
v_isShared_1225_ = v_isSharedCheck_1229_;
goto v_resetjp_1223_;
}
else
{
lean_dec(v___x_1222_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1229_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v___x_1227_; 
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 0, v_a_1220_);
v___x_1227_ = v___x_1224_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v_a_1220_);
v___x_1227_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
return v___x_1227_;
}
}
}
else
{
lean_object* v_a_1231_; lean_object* v___x_1233_; uint8_t v_isShared_1234_; uint8_t v_isSharedCheck_1238_; 
lean_dec(v_a_1220_);
v_a_1231_ = lean_ctor_get(v___x_1222_, 0);
v_isSharedCheck_1238_ = !lean_is_exclusive(v___x_1222_);
if (v_isSharedCheck_1238_ == 0)
{
v___x_1233_ = v___x_1222_;
v_isShared_1234_ = v_isSharedCheck_1238_;
goto v_resetjp_1232_;
}
else
{
lean_inc(v_a_1231_);
lean_dec(v___x_1222_);
v___x_1233_ = lean_box(0);
v_isShared_1234_ = v_isSharedCheck_1238_;
goto v_resetjp_1232_;
}
v_resetjp_1232_:
{
lean_object* v___x_1236_; 
if (v_isShared_1234_ == 0)
{
v___x_1236_ = v___x_1233_;
goto v_reusejp_1235_;
}
else
{
lean_object* v_reuseFailAlloc_1237_; 
v_reuseFailAlloc_1237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1237_, 0, v_a_1231_);
v___x_1236_ = v_reuseFailAlloc_1237_;
goto v_reusejp_1235_;
}
v_reusejp_1235_:
{
return v___x_1236_;
}
}
}
}
else
{
lean_dec_ref(v_e_1205_);
return v___x_1219_;
}
}
}
}
else
{
lean_object* v_a_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1251_; 
lean_dec_ref(v_e_1205_);
lean_dec_ref(v_post_1204_);
lean_dec_ref(v_pre_1203_);
v_a_1244_ = lean_ctor_get(v___x_1211_, 0);
v_isSharedCheck_1251_ = !lean_is_exclusive(v___x_1211_);
if (v_isSharedCheck_1251_ == 0)
{
v___x_1246_ = v___x_1211_;
v_isShared_1247_ = v_isSharedCheck_1251_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_a_1244_);
lean_dec(v___x_1211_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1251_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___x_1249_; 
if (v_isShared_1247_ == 0)
{
v___x_1249_ = v___x_1246_;
goto v_reusejp_1248_;
}
else
{
lean_object* v_reuseFailAlloc_1250_; 
v_reuseFailAlloc_1250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1250_, 0, v_a_1244_);
v___x_1249_ = v_reuseFailAlloc_1250_;
goto v_reusejp_1248_;
}
v_reusejp_1248_:
{
return v___x_1249_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(lean_object* v_pre_1252_, lean_object* v_post_1253_, lean_object* v_e_1254_, lean_object* v_a_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_){
_start:
{
lean_object* v___x_1259_; 
lean_inc_ref(v_post_1253_);
lean_inc(v___y_1257_);
lean_inc_ref(v___y_1256_);
lean_inc_ref(v_e_1254_);
v___x_1259_ = lean_apply_4(v_post_1253_, v_e_1254_, v___y_1256_, v___y_1257_, lean_box(0));
if (lean_ptr_tag(v___x_1259_) == 0)
{
lean_object* v_a_1260_; lean_object* v___x_1262_; uint8_t v_isShared_1263_; uint8_t v_isSharedCheck_1278_; 
v_a_1260_ = lean_ctor_get(v___x_1259_, 0);
v_isSharedCheck_1278_ = !lean_is_exclusive(v___x_1259_);
if (v_isSharedCheck_1278_ == 0)
{
v___x_1262_ = v___x_1259_;
v_isShared_1263_ = v_isSharedCheck_1278_;
goto v_resetjp_1261_;
}
else
{
lean_inc(v_a_1260_);
lean_dec(v___x_1259_);
v___x_1262_ = lean_box(0);
v_isShared_1263_ = v_isSharedCheck_1278_;
goto v_resetjp_1261_;
}
v_resetjp_1261_:
{
switch(lean_obj_tag(v_a_1260_))
{
case 0:
{
lean_object* v_e_1264_; lean_object* v___x_1266_; 
lean_dec_ref(v_e_1254_);
lean_dec_ref(v_post_1253_);
lean_dec_ref(v_pre_1252_);
v_e_1264_ = lean_ctor_get(v_a_1260_, 0);
lean_inc_ref(v_e_1264_);
lean_dec_ref_known(v_a_1260_, 1);
if (v_isShared_1263_ == 0)
{
lean_ctor_set(v___x_1262_, 0, v_e_1264_);
v___x_1266_ = v___x_1262_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1267_; 
v_reuseFailAlloc_1267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1267_, 0, v_e_1264_);
v___x_1266_ = v_reuseFailAlloc_1267_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
return v___x_1266_;
}
}
case 1:
{
lean_object* v_e_1268_; lean_object* v___x_1269_; 
lean_del_object(v___x_1262_);
lean_dec_ref(v_e_1254_);
v_e_1268_ = lean_ctor_get(v_a_1260_, 0);
lean_inc_ref(v_e_1268_);
lean_dec_ref_known(v_a_1260_, 1);
v___x_1269_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1252_, v_post_1253_, v_e_1268_, v_a_1255_, v___y_1256_, v___y_1257_);
return v___x_1269_;
}
case 2:
{
lean_object* v_e_x3f_1270_; 
lean_dec_ref(v_post_1253_);
lean_dec_ref(v_pre_1252_);
v_e_x3f_1270_ = lean_ctor_get(v_a_1260_, 0);
lean_inc(v_e_x3f_1270_);
lean_dec_ref_known(v_a_1260_, 1);
if (!lean_is_scalar(v_e_x3f_1270_))
{
lean_object* v_val_1274_; lean_object* v___x_1276_; 
lean_dec_ref(v_e_1254_);
v_val_1274_ = lean_ctor_get(v_e_x3f_1270_, 0);
lean_inc(v_val_1274_);
lean_dec_ref_known(v_e_x3f_1270_, 1);
if (v_isShared_1263_ == 0)
{
lean_ctor_set(v___x_1262_, 0, v_val_1274_);
v___x_1276_ = v___x_1262_;
goto v_reusejp_1275_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v_val_1274_);
v___x_1276_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1275_;
}
v_reusejp_1275_:
{
return v___x_1276_;
}
}
else
{
lean_object* v___x_1272_; 
if (v_isShared_1263_ == 0)
{
lean_ctor_set(v___x_1262_, 0, v_e_1254_);
v___x_1272_ = v___x_1262_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v_e_1254_);
v___x_1272_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
return v___x_1272_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v_a_1279_; lean_object* v___x_1281_; uint8_t v_isShared_1282_; uint8_t v_isSharedCheck_1286_; 
lean_dec_ref(v_e_1254_);
lean_dec_ref(v_post_1253_);
lean_dec_ref(v_pre_1252_);
v_a_1279_ = lean_ctor_get(v___x_1259_, 0);
v_isSharedCheck_1286_ = !lean_is_exclusive(v___x_1259_);
if (v_isSharedCheck_1286_ == 0)
{
v___x_1281_ = v___x_1259_;
v_isShared_1282_ = v_isSharedCheck_1286_;
goto v_resetjp_1280_;
}
else
{
lean_inc(v_a_1279_);
lean_dec(v___x_1259_);
v___x_1281_ = lean_box(0);
v_isShared_1282_ = v_isSharedCheck_1286_;
goto v_resetjp_1280_;
}
v_resetjp_1280_:
{
lean_object* v___x_1284_; 
if (v_isShared_1282_ == 0)
{
v___x_1284_ = v___x_1281_;
goto v_reusejp_1283_;
}
else
{
lean_object* v_reuseFailAlloc_1285_; 
v_reuseFailAlloc_1285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1285_, 0, v_a_1279_);
v___x_1284_ = v_reuseFailAlloc_1285_;
goto v_reusejp_1283_;
}
v_reusejp_1283_:
{
return v___x_1284_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2___boxed(lean_object* v_pre_1287_, lean_object* v_post_1288_, lean_object* v_e_1289_, lean_object* v_a_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_){
_start:
{
lean_object* v_res_1294_; 
v_res_1294_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__2(v_pre_1287_, v_post_1288_, v_e_1289_, v_a_1290_, v___y_1291_, v___y_1292_);
lean_dec(v___y_1292_);
lean_dec_ref(v___y_1291_);
lean_dec(v_a_1290_);
return v_res_1294_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__3___boxed(lean_object* v_pre_1295_, lean_object* v_post_1296_, lean_object* v_sz_1297_, lean_object* v_i_1298_, lean_object* v_bs_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_){
_start:
{
size_t v_sz_boxed_1304_; size_t v_i_boxed_1305_; lean_object* v_res_1306_; 
v_sz_boxed_1304_ = lean_unbox_usize(v_sz_1297_);
lean_dec(v_sz_1297_);
v_i_boxed_1305_ = lean_unbox_usize(v_i_1298_);
lean_dec(v_i_1298_);
v_res_1306_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__3(v_pre_1295_, v_post_1296_, v_sz_boxed_1304_, v_i_boxed_1305_, v_bs_1299_, v___y_1300_, v___y_1301_, v___y_1302_);
lean_dec(v___y_1302_);
lean_dec_ref(v___y_1301_);
lean_dec(v___y_1300_);
return v_res_1306_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___boxed(lean_object* v_pre_1307_, lean_object* v_post_1308_, lean_object* v_e_1309_, lean_object* v_a_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_){
_start:
{
lean_object* v_res_1314_; 
v_res_1314_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1307_, v_post_1308_, v_e_1309_, v_a_1310_, v___y_1311_, v___y_1312_);
lean_dec(v___y_1312_);
lean_dec_ref(v___y_1311_);
lean_dec(v_a_1310_);
return v_res_1314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0(lean_object* v_00_u03b1_1315_, lean_object* v_x_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_){
_start:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1320_ = lean_apply_1(v_x_1316_, lean_box(0));
v___x_1321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1320_);
return v___x_1321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0___boxed(lean_object* v_00_u03b1_1322_, lean_object* v_x_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_){
_start:
{
lean_object* v_res_1327_; 
v_res_1327_ = l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0(v_00_u03b1_1322_, v_x_1323_, v___y_1324_, v___y_1325_);
lean_dec(v___y_1325_);
lean_dec_ref(v___y_1324_);
return v_res_1327_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; 
v___x_1328_ = lean_box(0);
v___x_1329_ = lean_unsigned_to_nat(16u);
v___x_1330_ = lean_mk_array(v___x_1329_, v___x_1328_);
return v___x_1330_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; 
v___x_1331_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__0, &l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__0_once, _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__0);
v___x_1332_ = lean_unsigned_to_nat(0u);
v___x_1333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1333_, 0, v___x_1332_);
lean_ctor_set(v___x_1333_, 1, v___x_1331_);
return v___x_1333_;
}
}
static lean_object* _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__2(void){
_start:
{
lean_object* v___x_1334_; lean_object* v___x_1335_; 
v___x_1334_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__1, &l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__1_once, _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__1);
v___x_1335_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1335_, 0, lean_box(0));
lean_closure_set(v___x_1335_, 1, lean_box(0));
lean_closure_set(v___x_1335_, 2, v___x_1334_);
return v___x_1335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0(lean_object* v_input_1336_, lean_object* v_pre_1337_, lean_object* v_post_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_){
_start:
{
lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v_a_1344_; lean_object* v___x_1345_; 
v___x_1342_ = lean_obj_once(&l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__2, &l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__2_once, _init_l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___closed__2);
v___x_1343_ = l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0(lean_box(0), v___x_1342_, v___y_1339_, v___y_1340_);
v_a_1344_ = lean_ctor_get(v___x_1343_, 0);
lean_inc(v_a_1344_);
lean_dec_ref(v___x_1343_);
v___x_1345_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0(v_pre_1337_, v_post_1338_, v_input_1336_, v_a_1344_, v___y_1339_, v___y_1340_);
if (lean_ptr_tag(v___x_1345_) == 0)
{
lean_object* v_a_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1355_; 
v_a_1346_ = lean_ctor_get(v___x_1345_, 0);
lean_inc(v_a_1346_);
lean_dec_ref_known(v___x_1345_, 1);
v___x_1347_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1347_, 0, lean_box(0));
lean_closure_set(v___x_1347_, 1, lean_box(0));
lean_closure_set(v___x_1347_, 2, v_a_1344_);
v___x_1348_ = l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___lam__0(lean_box(0), v___x_1347_, v___y_1339_, v___y_1340_);
v_isSharedCheck_1355_ = !lean_is_exclusive(v___x_1348_);
if (v_isSharedCheck_1355_ == 0)
{
lean_object* v_unused_1356_; 
v_unused_1356_ = lean_ctor_get(v___x_1348_, 0);
lean_dec(v_unused_1356_);
v___x_1350_ = v___x_1348_;
v_isShared_1351_ = v_isSharedCheck_1355_;
goto v_resetjp_1349_;
}
else
{
lean_dec(v___x_1348_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1355_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
lean_object* v___x_1353_; 
if (v_isShared_1351_ == 0)
{
lean_ctor_set(v___x_1350_, 0, v_a_1346_);
v___x_1353_ = v___x_1350_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v_a_1346_);
v___x_1353_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
return v___x_1353_;
}
}
}
else
{
lean_dec(v_a_1344_);
return v___x_1345_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0___boxed(lean_object* v_input_1357_, lean_object* v_pre_1358_, lean_object* v_post_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_){
_start:
{
lean_object* v_res_1363_; 
v_res_1363_ = l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0(v_input_1357_, v_pre_1358_, v_post_1359_, v___y_1360_, v___y_1361_);
lean_dec(v___y_1361_);
lean_dec_ref(v___y_1360_);
return v_res_1363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta(lean_object* v_e_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_){
_start:
{
lean_object* v___f_1370_; lean_object* v___f_1371_; lean_object* v___x_1372_; 
v___f_1370_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__0));
v___f_1371_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___closed__1));
v___x_1372_ = l_Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0(v_e_1366_, v___f_1370_, v___f_1371_, v_a_1367_, v_a_1368_);
return v___x_1372_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta___boxed(lean_object* v_e_1373_, lean_object* v_a_1374_, lean_object* v_a_1375_, lean_object* v_a_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta(v_e_1373_, v_a_1374_, v_a_1375_);
lean_dec(v_a_1375_);
lean_dec_ref(v_a_1374_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1378_, lean_object* v_m_1379_, lean_object* v_a_1380_){
_start:
{
lean_object* v___x_1381_; 
v___x_1381_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___redArg(v_m_1379_, v_a_1380_);
return v___x_1381_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1382_, lean_object* v_m_1383_, lean_object* v_a_1384_){
_start:
{
lean_object* v_res_1385_; 
v_res_1385_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1(v_00_u03b2_1382_, v_m_1383_, v_a_1384_);
lean_dec_ref(v_a_1384_);
lean_dec_ref(v_m_1383_);
return v_res_1385_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6(lean_object* v_00_u03b1_1386_, lean_object* v_ref_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_){
_start:
{
lean_object* v___x_1391_; 
v___x_1391_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_1387_);
return v___x_1391_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1392_, lean_object* v_ref_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_){
_start:
{
lean_object* v_res_1397_; 
v_res_1397_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__6(v_00_u03b1_1392_, v_ref_1393_, v___y_1394_, v___y_1395_);
lean_dec(v___y_1395_);
lean_dec_ref(v___y_1394_);
return v_res_1397_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7(lean_object* v_00_u03b1_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_){
_start:
{
lean_object* v___x_1402_; 
v___x_1402_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___redArg();
return v___x_1402_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7___boxed(lean_object* v_00_u03b1_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_){
_start:
{
lean_object* v_res_1407_; 
v_res_1407_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4_spec__7(v_00_u03b1_1403_, v___y_1404_, v___y_1405_);
lean_dec(v___y_1405_);
lean_dec_ref(v___y_1404_);
return v_res_1407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_1408_, lean_object* v_x_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_){
_start:
{
lean_object* v___x_1414_; 
v___x_1414_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___redArg(v_x_1409_, v___y_1410_, v___y_1411_, v___y_1412_);
return v___x_1414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_1415_, lean_object* v_x_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_){
_start:
{
lean_object* v_res_1421_; 
v_res_1421_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__4(v_00_u03b1_1415_, v_x_1416_, v___y_1417_, v___y_1418_, v___y_1419_);
lean_dec(v___y_1419_);
lean_dec_ref(v___y_1418_);
lean_dec(v___y_1417_);
return v_res_1421_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5(lean_object* v_00_u03b2_1422_, lean_object* v_m_1423_, lean_object* v_a_1424_, lean_object* v_b_1425_){
_start:
{
lean_object* v___x_1426_; 
v___x_1426_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5___redArg(v_m_1423_, v_a_1424_, v_b_1425_);
return v___x_1426_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1427_, lean_object* v_a_1428_, lean_object* v_x_1429_){
_start:
{
lean_object* v___x_1430_; 
v___x_1430_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1428_, v_x_1429_);
return v___x_1430_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1431_, lean_object* v_a_1432_, lean_object* v_x_1433_){
_start:
{
lean_object* v_res_1434_; 
v_res_1434_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_1431_, v_a_1432_, v_x_1433_);
lean_dec(v_x_1433_);
lean_dec_ref(v_a_1432_);
return v_res_1434_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9(lean_object* v_00_u03b2_1435_, lean_object* v_a_1436_, lean_object* v_x_1437_){
_start:
{
uint8_t v___x_1438_; 
v___x_1438_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___redArg(v_a_1436_, v_x_1437_);
return v___x_1438_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9___boxed(lean_object* v_00_u03b2_1439_, lean_object* v_a_1440_, lean_object* v_x_1441_){
_start:
{
uint8_t v_res_1442_; lean_object* v_r_1443_; 
v_res_1442_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__9(v_00_u03b2_1439_, v_a_1440_, v_x_1441_);
lean_dec(v_x_1441_);
lean_dec_ref(v_a_1440_);
v_r_1443_ = lean_box(v_res_1442_);
return v_r_1443_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10(lean_object* v_00_u03b2_1444_, lean_object* v_data_1445_){
_start:
{
lean_object* v___x_1446_; 
v___x_1446_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10___redArg(v_data_1445_);
return v___x_1446_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11(lean_object* v_00_u03b2_1447_, lean_object* v_a_1448_, lean_object* v_b_1449_, lean_object* v_x_1450_){
_start:
{
lean_object* v___x_1451_; 
v___x_1451_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__11___redArg(v_a_1448_, v_b_1449_, v_x_1450_);
return v___x_1451_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object* v_00_u03b2_1452_, lean_object* v_i_1453_, lean_object* v_source_1454_, lean_object* v_target_1455_){
_start:
{
lean_object* v___x_1456_; 
v___x_1456_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v_i_1453_, v_source_1454_, v_target_1455_);
return v___x_1456_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object* v_00_u03b2_1457_, lean_object* v_x_1458_, lean_object* v_x_1459_){
_start:
{
lean_object* v___x_1460_; 
v___x_1460_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_x_1458_, v_x_1459_);
return v___x_1460_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg(lean_object* v_declName_1461_, lean_object* v___y_1462_){
_start:
{
lean_object* v___x_1464_; lean_object* v_env_1465_; uint8_t v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; 
v___x_1464_ = lean_st_ref_get(v___y_1462_);
v_env_1465_ = lean_ctor_get(v___x_1464_, 0);
lean_inc_ref(v_env_1465_);
lean_dec(v___x_1464_);
v___x_1466_ = l_Lean_isRecCore(v_env_1465_, v_declName_1461_);
lean_dec_ref(v_env_1465_);
v___x_1467_ = lean_box(v___x_1466_);
v___x_1468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1467_);
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg___boxed(lean_object* v_declName_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_){
_start:
{
lean_object* v_res_1472_; 
v_res_1472_ = l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg(v_declName_1469_, v___y_1470_);
lean_dec(v___y_1470_);
lean_dec(v_declName_1469_);
return v_res_1472_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2(lean_object* v_declName_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_){
_start:
{
lean_object* v___x_1479_; 
v___x_1479_ = l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg(v_declName_1473_, v___y_1477_);
return v___x_1479_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___boxed(lean_object* v_declName_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_){
_start:
{
lean_object* v_res_1486_; 
v_res_1486_ = l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2(v_declName_1480_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_);
lean_dec(v___y_1484_);
lean_dec_ref(v___y_1483_);
lean_dec(v___y_1482_);
lean_dec_ref(v___y_1481_);
lean_dec(v_declName_1480_);
return v_res_1486_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg(lean_object* v_declName_1487_, lean_object* v___y_1488_){
_start:
{
lean_object* v___x_1490_; lean_object* v_env_1491_; uint8_t v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; 
v___x_1490_ = lean_st_ref_get(v___y_1488_);
v_env_1491_ = lean_ctor_get(v___x_1490_, 0);
lean_inc_ref(v_env_1491_);
lean_dec(v___x_1490_);
v___x_1492_ = l_Lean_getReducibilityStatusCore(v_env_1491_, v_declName_1487_);
lean_dec_ref(v_env_1491_);
v___x_1493_ = lean_box(v___x_1492_);
v___x_1494_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1494_, 0, v___x_1493_);
return v___x_1494_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg___boxed(lean_object* v_declName_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_){
_start:
{
lean_object* v_res_1498_; 
v_res_1498_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg(v_declName_1495_, v___y_1496_);
lean_dec(v___y_1496_);
return v_res_1498_;
}
}
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0(lean_object* v_declName_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_){
_start:
{
lean_object* v___x_1505_; lean_object* v_a_1506_; lean_object* v___x_1508_; uint8_t v_isShared_1509_; uint8_t v_isSharedCheck_1521_; 
v___x_1505_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg(v_declName_1499_, v___y_1503_);
v_a_1506_ = lean_ctor_get(v___x_1505_, 0);
v_isSharedCheck_1521_ = !lean_is_exclusive(v___x_1505_);
if (v_isSharedCheck_1521_ == 0)
{
v___x_1508_ = v___x_1505_;
v_isShared_1509_ = v_isSharedCheck_1521_;
goto v_resetjp_1507_;
}
else
{
lean_inc(v_a_1506_);
lean_dec(v___x_1505_);
v___x_1508_ = lean_box(0);
v_isShared_1509_ = v_isSharedCheck_1521_;
goto v_resetjp_1507_;
}
v_resetjp_1507_:
{
uint8_t v___x_1510_; 
v___x_1510_ = lean_unbox(v_a_1506_);
lean_dec(v_a_1506_);
if (v___x_1510_ == 0)
{
uint8_t v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1514_; 
v___x_1511_ = 1;
v___x_1512_ = lean_box(v___x_1511_);
if (v_isShared_1509_ == 0)
{
lean_ctor_set(v___x_1508_, 0, v___x_1512_);
v___x_1514_ = v___x_1508_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v___x_1512_);
v___x_1514_ = v_reuseFailAlloc_1515_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
return v___x_1514_;
}
}
else
{
uint8_t v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1519_; 
v___x_1516_ = 0;
v___x_1517_ = lean_box(v___x_1516_);
if (v_isShared_1509_ == 0)
{
lean_ctor_set(v___x_1508_, 0, v___x_1517_);
v___x_1519_ = v___x_1508_;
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
}
}
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0___boxed(lean_object* v_declName_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_){
_start:
{
lean_object* v_res_1528_; 
v_res_1528_ = l_Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0(v_declName_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_);
lean_dec(v___y_1526_);
lean_dec_ref(v___y_1525_);
lean_dec(v___y_1524_);
lean_dec_ref(v___y_1523_);
return v_res_1528_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg(lean_object* v_a_1529_, lean_object* v_b_1530_){
_start:
{
lean_object* v_array_1532_; lean_object* v_start_1533_; lean_object* v_stop_1534_; lean_object* v___x_1536_; uint8_t v_isShared_1537_; uint8_t v_isSharedCheck_1551_; 
v_array_1532_ = lean_ctor_get(v_a_1529_, 0);
v_start_1533_ = lean_ctor_get(v_a_1529_, 1);
v_stop_1534_ = lean_ctor_get(v_a_1529_, 2);
v_isSharedCheck_1551_ = !lean_is_exclusive(v_a_1529_);
if (v_isSharedCheck_1551_ == 0)
{
v___x_1536_ = v_a_1529_;
v_isShared_1537_ = v_isSharedCheck_1551_;
goto v_resetjp_1535_;
}
else
{
lean_inc(v_stop_1534_);
lean_inc(v_start_1533_);
lean_inc(v_array_1532_);
lean_dec(v_a_1529_);
v___x_1536_ = lean_box(0);
v_isShared_1537_ = v_isSharedCheck_1551_;
goto v_resetjp_1535_;
}
v_resetjp_1535_:
{
uint8_t v___x_1538_; 
v___x_1538_ = lean_nat_dec_lt(v_start_1533_, v_stop_1534_);
if (v___x_1538_ == 0)
{
lean_object* v___x_1539_; 
lean_del_object(v___x_1536_);
lean_dec(v_stop_1534_);
lean_dec(v_start_1533_);
lean_dec_ref(v_array_1532_);
v___x_1539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1539_, 0, v_b_1530_);
return v___x_1539_;
}
else
{
lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1544_; 
v___x_1540_ = lean_box(0);
v___x_1541_ = lean_unsigned_to_nat(1u);
v___x_1542_ = lean_nat_add(v_start_1533_, v___x_1541_);
lean_inc_ref(v_array_1532_);
if (v_isShared_1537_ == 0)
{
lean_ctor_set(v___x_1536_, 1, v___x_1542_);
v___x_1544_ = v___x_1536_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v_array_1532_);
lean_ctor_set(v_reuseFailAlloc_1550_, 1, v___x_1542_);
lean_ctor_set(v_reuseFailAlloc_1550_, 2, v_stop_1534_);
v___x_1544_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
lean_object* v___x_1545_; uint8_t v___x_1546_; 
v___x_1545_ = lean_array_fget(v_array_1532_, v_start_1533_);
lean_dec(v_start_1533_);
lean_dec_ref(v_array_1532_);
v___x_1546_ = l_Lean_Expr_hasExprMVar(v___x_1545_);
lean_dec(v___x_1545_);
if (v___x_1546_ == 0)
{
v_a_1529_ = v___x_1544_;
v_b_1530_ = v___x_1540_;
goto _start;
}
else
{
lean_object* v___x_1548_; 
v___x_1548_ = l_Lean_Meta_throwIsDefEqStuck___redArg();
if (lean_ptr_tag(v___x_1548_) == 0)
{
lean_dec_ref_known(v___x_1548_, 1);
v_a_1529_ = v___x_1544_;
v_b_1530_ = v___x_1540_;
goto _start;
}
else
{
lean_dec_ref(v___x_1544_);
return v___x_1548_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg___boxed(lean_object* v_a_1552_, lean_object* v_b_1553_, lean_object* v___y_1554_){
_start:
{
lean_object* v_res_1555_; 
v_res_1555_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg(v_a_1552_, v_b_1553_);
return v_res_1555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(lean_object* v_e_1562_, uint8_t v_isMatch_1563_, uint8_t v_root_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_){
_start:
{
lean_object* v___y_1571_; lean_object* v___y_1572_; lean_object* v___y_1576_; lean_object* v___y_1577_; lean_object* v___y_1581_; lean_object* v_b_1582_; lean_object* v___y_1594_; lean_object* v___y_1595_; lean_object* v___y_1596_; lean_object* v___x_1600_; 
v___x_1600_ = l_Lean_Meta_DiscrTree_reduceDT(v_e_1562_, v_root_1564_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_);
if (lean_ptr_tag(v___x_1600_) == 0)
{
lean_object* v_a_1601_; lean_object* v___x_1603_; uint8_t v_isShared_1604_; uint8_t v_isSharedCheck_1774_; 
v_a_1601_ = lean_ctor_get(v___x_1600_, 0);
v_isSharedCheck_1774_ = !lean_is_exclusive(v___x_1600_);
if (v_isSharedCheck_1774_ == 0)
{
v___x_1603_ = v___x_1600_;
v_isShared_1604_ = v_isSharedCheck_1774_;
goto v_resetjp_1602_;
}
else
{
lean_inc(v_a_1601_);
lean_dec(v___x_1600_);
v___x_1603_ = lean_box(0);
v_isShared_1604_ = v_isSharedCheck_1774_;
goto v_resetjp_1602_;
}
v_resetjp_1602_:
{
lean_object* v___y_1606_; lean_object* v___y_1614_; lean_object* v___y_1615_; lean_object* v___y_1616_; lean_object* v___y_1617_; lean_object* v___y_1618_; lean_object* v___y_1619_; lean_object* v___y_1620_; lean_object* v___y_1636_; lean_object* v___y_1637_; lean_object* v___y_1638_; lean_object* v___y_1639_; 
if (v_root_1564_ == 0)
{
lean_object* v___x_1762_; 
lean_inc(v_a_1601_);
v___x_1762_ = l_Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f(v_a_1601_);
if (lean_obj_tag(v___x_1762_) == 1)
{
lean_object* v_val_1763_; lean_object* v___x_1765_; uint8_t v_isShared_1766_; uint8_t v_isSharedCheck_1773_; 
lean_del_object(v___x_1603_);
lean_dec(v_a_1601_);
v_val_1763_ = lean_ctor_get(v___x_1762_, 0);
v_isSharedCheck_1773_ = !lean_is_exclusive(v___x_1762_);
if (v_isSharedCheck_1773_ == 0)
{
v___x_1765_ = v___x_1762_;
v_isShared_1766_ = v_isSharedCheck_1773_;
goto v_resetjp_1764_;
}
else
{
lean_inc(v_val_1763_);
lean_dec(v___x_1762_);
v___x_1765_ = lean_box(0);
v_isShared_1766_ = v_isSharedCheck_1773_;
goto v_resetjp_1764_;
}
v_resetjp_1764_:
{
lean_object* v___x_1768_; 
if (v_isShared_1766_ == 0)
{
lean_ctor_set_tag(v___x_1765_, 2);
v___x_1768_ = v___x_1765_;
goto v_reusejp_1767_;
}
else
{
lean_object* v_reuseFailAlloc_1772_; 
v_reuseFailAlloc_1772_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1772_, 0, v_val_1763_);
v___x_1768_ = v_reuseFailAlloc_1772_;
goto v_reusejp_1767_;
}
v_reusejp_1767_:
{
lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; 
v___x_1769_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___x_1770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1770_, 0, v___x_1768_);
lean_ctor_set(v___x_1770_, 1, v___x_1769_);
v___x_1771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1771_, 0, v___x_1770_);
return v___x_1771_;
}
}
}
else
{
lean_dec(v___x_1762_);
v___y_1636_ = v_a_1565_;
v___y_1637_ = v_a_1566_;
v___y_1638_ = v_a_1567_;
v___y_1639_ = v_a_1568_;
goto v___jp_1635_;
}
}
else
{
v___y_1636_ = v_a_1565_;
v___y_1637_ = v_a_1566_;
v___y_1638_ = v_a_1567_;
v___y_1639_ = v_a_1568_;
goto v___jp_1635_;
}
v___jp_1605_:
{
lean_object* v___x_1607_; lean_object* v___x_1608_; uint8_t v___x_1609_; 
v___x_1607_ = l_Lean_Expr_getAppNumArgs(v_a_1601_);
lean_inc(v___x_1607_);
v___x_1608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1608_, 0, v___y_1606_);
lean_ctor_set(v___x_1608_, 1, v___x_1607_);
v___x_1609_ = l_Lean_Expr_isApp(v_a_1601_);
if (v___x_1609_ == 0)
{
lean_object* v___x_1610_; 
lean_dec(v___x_1607_);
lean_dec(v_a_1601_);
v___x_1610_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___y_1576_ = v___x_1608_;
v___y_1577_ = v___x_1610_;
goto v___jp_1575_;
}
else
{
lean_object* v___x_1611_; lean_object* v___x_1612_; 
v___x_1611_ = lean_mk_empty_array_with_capacity(v___x_1607_);
lean_dec(v___x_1607_);
v___x_1612_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_a_1601_, v___x_1611_);
lean_dec(v_a_1601_);
v___y_1576_ = v___x_1608_;
v___y_1577_ = v___x_1612_;
goto v___jp_1575_;
}
}
v___jp_1613_:
{
lean_object* v_numDiscrs_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; 
v_numDiscrs_1621_ = lean_ctor_get(v___y_1616_, 1);
lean_inc(v_numDiscrs_1621_);
v___x_1622_ = l_Lean_Meta_Match_MatcherInfo_getFirstDiscrPos(v___y_1616_);
lean_dec_ref(v___y_1616_);
v___x_1623_ = lean_nat_add(v___x_1622_, v_numDiscrs_1621_);
lean_dec(v_numDiscrs_1621_);
v___x_1624_ = l_Array_toSubarray___redArg(v___y_1620_, v___x_1622_, v___x_1623_);
v___x_1625_ = lean_box(0);
v___x_1626_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg(v___x_1624_, v___x_1625_);
if (lean_ptr_tag(v___x_1626_) == 0)
{
lean_dec_ref_known(v___x_1626_, 1);
v___y_1606_ = v___y_1617_;
goto v___jp_1605_;
}
else
{
lean_object* v_a_1627_; lean_object* v___x_1629_; uint8_t v_isShared_1630_; uint8_t v_isSharedCheck_1634_; 
lean_dec(v___y_1617_);
lean_dec(v_a_1601_);
v_a_1627_ = lean_ctor_get(v___x_1626_, 0);
v_isSharedCheck_1634_ = !lean_is_exclusive(v___x_1626_);
if (v_isSharedCheck_1634_ == 0)
{
v___x_1629_ = v___x_1626_;
v_isShared_1630_ = v_isSharedCheck_1634_;
goto v_resetjp_1628_;
}
else
{
lean_inc(v_a_1627_);
lean_dec(v___x_1626_);
v___x_1629_ = lean_box(0);
v_isShared_1630_ = v_isSharedCheck_1634_;
goto v_resetjp_1628_;
}
v_resetjp_1628_:
{
lean_object* v___x_1632_; 
if (v_isShared_1630_ == 0)
{
v___x_1632_ = v___x_1629_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v_a_1627_);
v___x_1632_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
return v___x_1632_;
}
}
}
}
v___jp_1635_:
{
lean_object* v___x_1640_; 
v___x_1640_ = l_Lean_Expr_getAppFn(v_a_1601_);
switch(lean_ptr_tag(v___x_1640_))
{
case 1:
{
lean_object* v_fvarId_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; uint8_t v___x_1644_; 
lean_del_object(v___x_1603_);
v_fvarId_1641_ = lean_ctor_get(v___x_1640_, 0);
lean_inc(v_fvarId_1641_);
lean_dec_ref_known(v___x_1640_, 1);
v___x_1642_ = l_Lean_Expr_getAppNumArgs(v_a_1601_);
lean_inc(v___x_1642_);
v___x_1643_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1643_, 0, v_fvarId_1641_);
lean_ctor_set(v___x_1643_, 1, v___x_1642_);
v___x_1644_ = l_Lean_Expr_isApp(v_a_1601_);
if (v___x_1644_ == 0)
{
lean_object* v___x_1645_; 
lean_dec(v___x_1642_);
lean_dec(v_a_1601_);
v___x_1645_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___y_1571_ = v___x_1643_;
v___y_1572_ = v___x_1645_;
goto v___jp_1570_;
}
else
{
lean_object* v___x_1646_; lean_object* v___x_1647_; 
v___x_1646_ = lean_mk_empty_array_with_capacity(v___x_1642_);
lean_dec(v___x_1642_);
v___x_1647_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_a_1601_, v___x_1646_);
lean_dec(v_a_1601_);
v___y_1571_ = v___x_1643_;
v___y_1572_ = v___x_1647_;
goto v___jp_1570_;
}
}
case 2:
{
lean_dec(v_a_1601_);
if (v_isMatch_1563_ == 0)
{
lean_object* v_mvarId_1648_; lean_object* v___x_1649_; uint8_t v_isDefEqStuckEx_1650_; 
v_mvarId_1648_ = lean_ctor_get(v___x_1640_, 0);
lean_inc(v_mvarId_1648_);
lean_dec_ref_known(v___x_1640_, 1);
v___x_1649_ = l_Lean_Meta_Context_config(v___y_1636_);
v_isDefEqStuckEx_1650_ = lean_ctor_get_uint8(v___x_1649_, 4);
lean_dec_ref(v___x_1649_);
if (v_isDefEqStuckEx_1650_ == 0)
{
lean_object* v___x_1651_; 
lean_del_object(v___x_1603_);
v___x_1651_ = l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(v_mvarId_1648_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_);
if (lean_ptr_tag(v___x_1651_) == 0)
{
lean_object* v_a_1652_; lean_object* v___x_1654_; uint8_t v_isShared_1655_; uint8_t v_isSharedCheck_1665_; 
v_a_1652_ = lean_ctor_get(v___x_1651_, 0);
v_isSharedCheck_1665_ = !lean_is_exclusive(v___x_1651_);
if (v_isSharedCheck_1665_ == 0)
{
v___x_1654_ = v___x_1651_;
v_isShared_1655_ = v_isSharedCheck_1665_;
goto v_resetjp_1653_;
}
else
{
lean_inc(v_a_1652_);
lean_dec(v___x_1651_);
v___x_1654_ = lean_box(0);
v_isShared_1655_ = v_isSharedCheck_1665_;
goto v_resetjp_1653_;
}
v_resetjp_1653_:
{
uint8_t v___x_1656_; 
v___x_1656_ = lean_unbox(v_a_1652_);
lean_dec(v_a_1652_);
if (v___x_1656_ == 0)
{
lean_object* v___x_1657_; lean_object* v___x_1659_; 
v___x_1657_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__1));
if (v_isShared_1655_ == 0)
{
lean_ctor_set(v___x_1654_, 0, v___x_1657_);
v___x_1659_ = v___x_1654_;
goto v_reusejp_1658_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v___x_1657_);
v___x_1659_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1658_;
}
v_reusejp_1658_:
{
return v___x_1659_;
}
}
else
{
lean_object* v___x_1661_; lean_object* v___x_1663_; 
v___x_1661_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0));
if (v_isShared_1655_ == 0)
{
lean_ctor_set(v___x_1654_, 0, v___x_1661_);
v___x_1663_ = v___x_1654_;
goto v_reusejp_1662_;
}
else
{
lean_object* v_reuseFailAlloc_1664_; 
v_reuseFailAlloc_1664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1664_, 0, v___x_1661_);
v___x_1663_ = v_reuseFailAlloc_1664_;
goto v_reusejp_1662_;
}
v_reusejp_1662_:
{
return v___x_1663_;
}
}
}
}
else
{
lean_object* v_a_1666_; lean_object* v___x_1668_; uint8_t v_isShared_1669_; uint8_t v_isSharedCheck_1673_; 
v_a_1666_ = lean_ctor_get(v___x_1651_, 0);
v_isSharedCheck_1673_ = !lean_is_exclusive(v___x_1651_);
if (v_isSharedCheck_1673_ == 0)
{
v___x_1668_ = v___x_1651_;
v_isShared_1669_ = v_isSharedCheck_1673_;
goto v_resetjp_1667_;
}
else
{
lean_inc(v_a_1666_);
lean_dec(v___x_1651_);
v___x_1668_ = lean_box(0);
v_isShared_1669_ = v_isSharedCheck_1673_;
goto v_resetjp_1667_;
}
v_resetjp_1667_:
{
lean_object* v___x_1671_; 
if (v_isShared_1669_ == 0)
{
v___x_1671_ = v___x_1668_;
goto v_reusejp_1670_;
}
else
{
lean_object* v_reuseFailAlloc_1672_; 
v_reuseFailAlloc_1672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1672_, 0, v_a_1666_);
v___x_1671_ = v_reuseFailAlloc_1672_;
goto v_reusejp_1670_;
}
v_reusejp_1670_:
{
return v___x_1671_;
}
}
}
}
else
{
lean_object* v___x_1674_; lean_object* v___x_1676_; 
lean_dec(v_mvarId_1648_);
v___x_1674_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__1));
if (v_isShared_1604_ == 0)
{
lean_ctor_set(v___x_1603_, 0, v___x_1674_);
v___x_1676_ = v___x_1603_;
goto v_reusejp_1675_;
}
else
{
lean_object* v_reuseFailAlloc_1677_; 
v_reuseFailAlloc_1677_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1677_, 0, v___x_1674_);
v___x_1676_ = v_reuseFailAlloc_1677_;
goto v_reusejp_1675_;
}
v_reusejp_1675_:
{
return v___x_1676_;
}
}
}
else
{
lean_object* v___x_1678_; lean_object* v___x_1680_; 
lean_dec_ref_known(v___x_1640_, 1);
v___x_1678_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0));
if (v_isShared_1604_ == 0)
{
lean_ctor_set(v___x_1603_, 0, v___x_1678_);
v___x_1680_ = v___x_1603_;
goto v_reusejp_1679_;
}
else
{
lean_object* v_reuseFailAlloc_1681_; 
v_reuseFailAlloc_1681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1681_, 0, v___x_1678_);
v___x_1680_ = v_reuseFailAlloc_1681_;
goto v_reusejp_1679_;
}
v_reusejp_1679_:
{
return v___x_1680_;
}
}
}
case 4:
{
lean_object* v_declName_1682_; lean_object* v___x_1683_; uint8_t v_isDefEqStuckEx_1684_; 
lean_del_object(v___x_1603_);
v_declName_1682_ = lean_ctor_get(v___x_1640_, 0);
lean_inc(v_declName_1682_);
lean_dec_ref_known(v___x_1640_, 2);
v___x_1683_ = l_Lean_Meta_Context_config(v___y_1636_);
v_isDefEqStuckEx_1684_ = lean_ctor_get_uint8(v___x_1683_, 4);
lean_dec_ref(v___x_1683_);
if (v_isDefEqStuckEx_1684_ == 0)
{
v___y_1606_ = v_declName_1682_;
goto v___jp_1605_;
}
else
{
uint8_t v___x_1685_; 
v___x_1685_ = l_Lean_Expr_hasExprMVar(v_a_1601_);
if (v___x_1685_ == 0)
{
v___y_1606_ = v_declName_1682_;
goto v___jp_1605_;
}
else
{
lean_object* v___x_1686_; 
lean_inc(v_declName_1682_);
v___x_1686_ = l_Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0(v_declName_1682_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_);
if (lean_ptr_tag(v___x_1686_) == 0)
{
lean_object* v_a_1687_; uint8_t v___x_1688_; 
v_a_1687_ = lean_ctor_get(v___x_1686_, 0);
lean_inc(v_a_1687_);
lean_dec_ref_known(v___x_1686_, 1);
v___x_1688_ = lean_unbox(v_a_1687_);
lean_dec(v_a_1687_);
if (v___x_1688_ == 0)
{
lean_object* v___x_1689_; lean_object* v_env_1690_; lean_object* v___x_1691_; 
v___x_1689_ = lean_st_ref_get(v___y_1639_);
v_env_1690_ = lean_ctor_get(v___x_1689_, 0);
lean_inc_ref(v_env_1690_);
lean_dec(v___x_1689_);
v___x_1691_ = l_Lean_Meta_isMatcherAppCore_x3f(v_env_1690_, v_a_1601_);
lean_dec_ref(v_env_1690_);
if (lean_obj_tag(v___x_1691_) == 1)
{
lean_object* v_val_1692_; uint8_t v___x_1693_; 
v_val_1692_ = lean_ctor_get(v___x_1691_, 0);
lean_inc(v_val_1692_);
lean_dec_ref_known(v___x_1691_, 1);
v___x_1693_ = l_Lean_Expr_isApp(v_a_1601_);
if (v___x_1693_ == 0)
{
lean_object* v___x_1694_; 
v___x_1694_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___y_1614_ = v___y_1637_;
v___y_1615_ = v___y_1638_;
v___y_1616_ = v_val_1692_;
v___y_1617_ = v_declName_1682_;
v___y_1618_ = v___y_1639_;
v___y_1619_ = v___y_1636_;
v___y_1620_ = v___x_1694_;
goto v___jp_1613_;
}
else
{
lean_object* v___x_1695_; lean_object* v___x_1696_; 
v___x_1695_ = l_Lean_Expr_getAppNumArgs(v_a_1601_);
v___x_1696_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1695_, v_a_1601_);
lean_dec(v___x_1695_);
v___y_1614_ = v___y_1637_;
v___y_1615_ = v___y_1638_;
v___y_1616_ = v_val_1692_;
v___y_1617_ = v_declName_1682_;
v___y_1618_ = v___y_1639_;
v___y_1619_ = v___y_1636_;
v___y_1620_ = v___x_1696_;
goto v___jp_1613_;
}
}
else
{
lean_object* v___x_1697_; lean_object* v_a_1698_; uint8_t v___x_1699_; 
lean_dec(v___x_1691_);
v___x_1697_ = l_Lean_isRec___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__2___redArg(v_declName_1682_, v___y_1639_);
v_a_1698_ = lean_ctor_get(v___x_1697_, 0);
lean_inc(v_a_1698_);
lean_dec_ref(v___x_1697_);
v___x_1699_ = lean_unbox(v_a_1698_);
lean_dec(v_a_1698_);
if (v___x_1699_ == 0)
{
v___y_1606_ = v_declName_1682_;
goto v___jp_1605_;
}
else
{
lean_object* v___x_1700_; 
v___x_1700_ = l_Lean_Meta_throwIsDefEqStuck___redArg();
if (lean_ptr_tag(v___x_1700_) == 0)
{
lean_dec_ref_known(v___x_1700_, 1);
v___y_1606_ = v_declName_1682_;
goto v___jp_1605_;
}
else
{
lean_object* v_a_1701_; lean_object* v___x_1703_; uint8_t v_isShared_1704_; uint8_t v_isSharedCheck_1708_; 
lean_dec(v_declName_1682_);
lean_dec(v_a_1601_);
v_a_1701_ = lean_ctor_get(v___x_1700_, 0);
v_isSharedCheck_1708_ = !lean_is_exclusive(v___x_1700_);
if (v_isSharedCheck_1708_ == 0)
{
v___x_1703_ = v___x_1700_;
v_isShared_1704_ = v_isSharedCheck_1708_;
goto v_resetjp_1702_;
}
else
{
lean_inc(v_a_1701_);
lean_dec(v___x_1700_);
v___x_1703_ = lean_box(0);
v_isShared_1704_ = v_isSharedCheck_1708_;
goto v_resetjp_1702_;
}
v_resetjp_1702_:
{
lean_object* v___x_1706_; 
if (v_isShared_1704_ == 0)
{
v___x_1706_ = v___x_1703_;
goto v_reusejp_1705_;
}
else
{
lean_object* v_reuseFailAlloc_1707_; 
v_reuseFailAlloc_1707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1707_, 0, v_a_1701_);
v___x_1706_ = v_reuseFailAlloc_1707_;
goto v_reusejp_1705_;
}
v_reusejp_1705_:
{
return v___x_1706_;
}
}
}
}
}
}
else
{
lean_object* v___x_1709_; 
v___x_1709_ = l_Lean_Meta_throwIsDefEqStuck___redArg();
if (lean_ptr_tag(v___x_1709_) == 0)
{
lean_dec_ref_known(v___x_1709_, 1);
v___y_1606_ = v_declName_1682_;
goto v___jp_1605_;
}
else
{
lean_object* v_a_1710_; lean_object* v___x_1712_; uint8_t v_isShared_1713_; uint8_t v_isSharedCheck_1717_; 
lean_dec(v_declName_1682_);
lean_dec(v_a_1601_);
v_a_1710_ = lean_ctor_get(v___x_1709_, 0);
v_isSharedCheck_1717_ = !lean_is_exclusive(v___x_1709_);
if (v_isSharedCheck_1717_ == 0)
{
v___x_1712_ = v___x_1709_;
v_isShared_1713_ = v_isSharedCheck_1717_;
goto v_resetjp_1711_;
}
else
{
lean_inc(v_a_1710_);
lean_dec(v___x_1709_);
v___x_1712_ = lean_box(0);
v_isShared_1713_ = v_isSharedCheck_1717_;
goto v_resetjp_1711_;
}
v_resetjp_1711_:
{
lean_object* v___x_1715_; 
if (v_isShared_1713_ == 0)
{
v___x_1715_ = v___x_1712_;
goto v_reusejp_1714_;
}
else
{
lean_object* v_reuseFailAlloc_1716_; 
v_reuseFailAlloc_1716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1716_, 0, v_a_1710_);
v___x_1715_ = v_reuseFailAlloc_1716_;
goto v_reusejp_1714_;
}
v_reusejp_1714_:
{
return v___x_1715_;
}
}
}
}
}
else
{
lean_object* v_a_1718_; lean_object* v___x_1720_; uint8_t v_isShared_1721_; uint8_t v_isSharedCheck_1725_; 
lean_dec(v_declName_1682_);
lean_dec(v_a_1601_);
v_a_1718_ = lean_ctor_get(v___x_1686_, 0);
v_isSharedCheck_1725_ = !lean_is_exclusive(v___x_1686_);
if (v_isSharedCheck_1725_ == 0)
{
v___x_1720_ = v___x_1686_;
v_isShared_1721_ = v_isSharedCheck_1725_;
goto v_resetjp_1719_;
}
else
{
lean_inc(v_a_1718_);
lean_dec(v___x_1686_);
v___x_1720_ = lean_box(0);
v_isShared_1721_ = v_isSharedCheck_1725_;
goto v_resetjp_1719_;
}
v_resetjp_1719_:
{
lean_object* v___x_1723_; 
if (v_isShared_1721_ == 0)
{
v___x_1723_ = v___x_1720_;
goto v_reusejp_1722_;
}
else
{
lean_object* v_reuseFailAlloc_1724_; 
v_reuseFailAlloc_1724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1724_, 0, v_a_1718_);
v___x_1723_ = v_reuseFailAlloc_1724_;
goto v_reusejp_1722_;
}
v_reusejp_1722_:
{
return v___x_1723_;
}
}
}
}
}
}
case 7:
{
lean_object* v_binderType_1726_; lean_object* v_body_1727_; uint8_t v___x_1728_; 
lean_del_object(v___x_1603_);
lean_dec(v_a_1601_);
v_binderType_1726_ = lean_ctor_get(v___x_1640_, 1);
lean_inc_ref(v_binderType_1726_);
v_body_1727_ = lean_ctor_get(v___x_1640_, 2);
lean_inc_ref(v_body_1727_);
lean_dec_ref_known(v___x_1640_, 3);
v___x_1728_ = l_Lean_Expr_hasLooseBVars(v_body_1727_);
if (v___x_1728_ == 0)
{
v___y_1581_ = v_binderType_1726_;
v_b_1582_ = v_body_1727_;
goto v___jp_1580_;
}
else
{
lean_object* v___x_1729_; 
v___x_1729_ = l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta(v_body_1727_, v___y_1638_, v___y_1639_);
if (lean_ptr_tag(v___x_1729_) == 0)
{
lean_object* v_a_1730_; 
v_a_1730_ = lean_ctor_get(v___x_1729_, 0);
lean_inc(v_a_1730_);
lean_dec_ref_known(v___x_1729_, 1);
v___y_1581_ = v_binderType_1726_;
v_b_1582_ = v_a_1730_;
goto v___jp_1580_;
}
else
{
lean_object* v_a_1731_; lean_object* v___x_1733_; uint8_t v_isShared_1734_; uint8_t v_isSharedCheck_1738_; 
lean_dec_ref(v_binderType_1726_);
v_a_1731_ = lean_ctor_get(v___x_1729_, 0);
v_isSharedCheck_1738_ = !lean_is_exclusive(v___x_1729_);
if (v_isSharedCheck_1738_ == 0)
{
v___x_1733_ = v___x_1729_;
v_isShared_1734_ = v_isSharedCheck_1738_;
goto v_resetjp_1732_;
}
else
{
lean_inc(v_a_1731_);
lean_dec(v___x_1729_);
v___x_1733_ = lean_box(0);
v_isShared_1734_ = v_isSharedCheck_1738_;
goto v_resetjp_1732_;
}
v_resetjp_1732_:
{
lean_object* v___x_1736_; 
if (v_isShared_1734_ == 0)
{
v___x_1736_ = v___x_1733_;
goto v_reusejp_1735_;
}
else
{
lean_object* v_reuseFailAlloc_1737_; 
v_reuseFailAlloc_1737_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1737_, 0, v_a_1731_);
v___x_1736_ = v_reuseFailAlloc_1737_;
goto v_reusejp_1735_;
}
v_reusejp_1735_:
{
return v___x_1736_;
}
}
}
}
}
case 9:
{
lean_object* v_a_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1744_; 
lean_dec(v_a_1601_);
v_a_1739_ = lean_ctor_get(v___x_1640_, 0);
lean_inc_ref(v_a_1739_);
lean_dec_ref_known(v___x_1640_, 1);
v___x_1740_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1740_, 0, v_a_1739_);
v___x_1741_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___x_1742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1742_, 0, v___x_1740_);
lean_ctor_set(v___x_1742_, 1, v___x_1741_);
if (v_isShared_1604_ == 0)
{
lean_ctor_set(v___x_1603_, 0, v___x_1742_);
v___x_1744_ = v___x_1603_;
goto v_reusejp_1743_;
}
else
{
lean_object* v_reuseFailAlloc_1745_; 
v_reuseFailAlloc_1745_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1745_, 0, v___x_1742_);
v___x_1744_ = v_reuseFailAlloc_1745_;
goto v_reusejp_1743_;
}
v_reusejp_1743_:
{
return v___x_1744_;
}
}
case 11:
{
lean_object* v_typeName_1746_; lean_object* v_idx_1747_; lean_object* v_struct_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; uint8_t v___x_1754_; 
lean_del_object(v___x_1603_);
v_typeName_1746_ = lean_ctor_get(v___x_1640_, 0);
lean_inc(v_typeName_1746_);
v_idx_1747_ = lean_ctor_get(v___x_1640_, 1);
lean_inc(v_idx_1747_);
v_struct_1748_ = lean_ctor_get(v___x_1640_, 2);
lean_inc_ref(v_struct_1748_);
lean_dec_ref_known(v___x_1640_, 3);
v___x_1749_ = l_Lean_Expr_getAppNumArgs(v_a_1601_);
lean_inc(v___x_1749_);
v___x_1750_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_1750_, 0, v_typeName_1746_);
lean_ctor_set(v___x_1750_, 1, v_idx_1747_);
lean_ctor_set(v___x_1750_, 2, v___x_1749_);
v___x_1751_ = lean_unsigned_to_nat(1u);
v___x_1752_ = lean_mk_empty_array_with_capacity(v___x_1751_);
v___x_1753_ = lean_array_push(v___x_1752_, v_struct_1748_);
v___x_1754_ = l_Lean_Expr_isApp(v_a_1601_);
if (v___x_1754_ == 0)
{
lean_object* v___x_1755_; 
lean_dec(v___x_1749_);
lean_dec(v_a_1601_);
v___x_1755_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___y_1594_ = v___x_1753_;
v___y_1595_ = v___x_1750_;
v___y_1596_ = v___x_1755_;
goto v___jp_1593_;
}
else
{
lean_object* v___x_1756_; lean_object* v___x_1757_; 
v___x_1756_ = lean_mk_empty_array_with_capacity(v___x_1749_);
lean_dec(v___x_1749_);
v___x_1757_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_a_1601_, v___x_1756_);
lean_dec(v_a_1601_);
v___y_1594_ = v___x_1753_;
v___y_1595_ = v___x_1750_;
v___y_1596_ = v___x_1757_;
goto v___jp_1593_;
}
}
default: 
{
lean_object* v___x_1758_; lean_object* v___x_1760_; 
lean_dec_ref(v___x_1640_);
lean_dec(v_a_1601_);
v___x_1758_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0));
if (v_isShared_1604_ == 0)
{
lean_ctor_set(v___x_1603_, 0, v___x_1758_);
v___x_1760_ = v___x_1603_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1761_; 
v_reuseFailAlloc_1761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1761_, 0, v___x_1758_);
v___x_1760_ = v_reuseFailAlloc_1761_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
return v___x_1760_;
}
}
}
}
}
}
else
{
lean_object* v_a_1775_; lean_object* v___x_1777_; uint8_t v_isShared_1778_; uint8_t v_isSharedCheck_1782_; 
v_a_1775_ = lean_ctor_get(v___x_1600_, 0);
v_isSharedCheck_1782_ = !lean_is_exclusive(v___x_1600_);
if (v_isSharedCheck_1782_ == 0)
{
v___x_1777_ = v___x_1600_;
v_isShared_1778_ = v_isSharedCheck_1782_;
goto v_resetjp_1776_;
}
else
{
lean_inc(v_a_1775_);
lean_dec(v___x_1600_);
v___x_1777_ = lean_box(0);
v_isShared_1778_ = v_isSharedCheck_1782_;
goto v_resetjp_1776_;
}
v_resetjp_1776_:
{
lean_object* v___x_1780_; 
if (v_isShared_1778_ == 0)
{
v___x_1780_ = v___x_1777_;
goto v_reusejp_1779_;
}
else
{
lean_object* v_reuseFailAlloc_1781_; 
v_reuseFailAlloc_1781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1781_, 0, v_a_1775_);
v___x_1780_ = v_reuseFailAlloc_1781_;
goto v_reusejp_1779_;
}
v_reusejp_1779_:
{
return v___x_1780_;
}
}
}
v___jp_1570_:
{
lean_object* v___x_1573_; lean_object* v___x_1574_; 
v___x_1573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1573_, 0, v___y_1571_);
lean_ctor_set(v___x_1573_, 1, v___y_1572_);
v___x_1574_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1574_, 0, v___x_1573_);
return v___x_1574_;
}
v___jp_1575_:
{
lean_object* v___x_1578_; lean_object* v___x_1579_; 
v___x_1578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1578_, 0, v___y_1576_);
lean_ctor_set(v___x_1578_, 1, v___y_1577_);
v___x_1579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1579_, 0, v___x_1578_);
return v___x_1579_;
}
v___jp_1580_:
{
uint8_t v___x_1583_; 
v___x_1583_ = l_Lean_Expr_hasLooseBVars(v_b_1582_);
if (v___x_1583_ == 0)
{
lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; 
v___x_1584_ = lean_box(5);
v___x_1585_ = lean_unsigned_to_nat(2u);
v___x_1586_ = lean_mk_empty_array_with_capacity(v___x_1585_);
v___x_1587_ = lean_array_push(v___x_1586_, v___y_1581_);
v___x_1588_ = lean_array_push(v___x_1587_, v_b_1582_);
v___x_1589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1589_, 0, v___x_1584_);
lean_ctor_set(v___x_1589_, 1, v___x_1588_);
v___x_1590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1590_, 0, v___x_1589_);
return v___x_1590_;
}
else
{
lean_object* v___x_1591_; lean_object* v___x_1592_; 
lean_dec_ref(v_b_1582_);
lean_dec_ref(v___y_1581_);
v___x_1591_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___closed__0));
v___x_1592_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1592_, 0, v___x_1591_);
return v___x_1592_;
}
}
v___jp_1593_:
{
lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; 
v___x_1597_ = l_Array_append___redArg(v___y_1594_, v___y_1596_);
lean_dec_ref(v___y_1596_);
v___x_1598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1598_, 0, v___y_1595_);
lean_ctor_set(v___x_1598_, 1, v___x_1597_);
v___x_1599_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1599_, 0, v___x_1598_);
return v___x_1599_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs___boxed(lean_object* v_e_1783_, lean_object* v_isMatch_1784_, lean_object* v_root_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_){
_start:
{
uint8_t v_isMatch_boxed_1791_; uint8_t v_root_boxed_1792_; lean_object* v_res_1793_; 
v_isMatch_boxed_1791_ = lean_unbox(v_isMatch_1784_);
v_root_boxed_1792_ = lean_unbox(v_root_1785_);
v_res_1793_ = l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(v_e_1783_, v_isMatch_boxed_1791_, v_root_boxed_1792_, v_a_1786_, v_a_1787_, v_a_1788_, v_a_1789_);
lean_dec(v_a_1789_);
lean_dec_ref(v_a_1788_);
lean_dec(v_a_1787_);
lean_dec_ref(v_a_1786_);
return v_res_1793_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0(lean_object* v_declName_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_){
_start:
{
lean_object* v___x_1800_; 
v___x_1800_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___redArg(v_declName_1794_, v___y_1798_);
return v___x_1800_;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0___boxed(lean_object* v_declName_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_){
_start:
{
lean_object* v_res_1807_; 
v_res_1807_ = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__0_spec__0(v_declName_1801_, v___y_1802_, v___y_1803_, v___y_1804_, v___y_1805_);
lean_dec(v___y_1805_);
lean_dec_ref(v___y_1804_);
lean_dec(v___y_1803_);
lean_dec_ref(v___y_1802_);
return v_res_1807_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1(lean_object* v_inst_1808_, lean_object* v_R_1809_, lean_object* v_a_1810_, lean_object* v_b_1811_, lean_object* v_c_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_){
_start:
{
lean_object* v___x_1818_; 
v___x_1818_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___redArg(v_a_1810_, v_b_1811_);
return v___x_1818_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1___boxed(lean_object* v_inst_1819_, lean_object* v_R_1820_, lean_object* v_a_1821_, lean_object* v_b_1822_, lean_object* v_c_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_){
_start:
{
lean_object* v_res_1829_; 
v_res_1829_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs_spec__1(v_inst_1819_, v_R_1820_, v_a_1821_, v_b_1822_, v_c_1823_, v___y_1824_, v___y_1825_, v___y_1826_, v___y_1827_);
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1826_);
lean_dec(v___y_1825_);
lean_dec_ref(v___y_1824_);
return v_res_1829_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getMatchKeyArgs(lean_object* v_e_1830_, uint8_t v_root_1831_, lean_object* v_a_1832_, lean_object* v_a_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_){
_start:
{
uint8_t v___x_1837_; lean_object* v___x_1838_; 
v___x_1837_ = 1;
v___x_1838_ = l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(v_e_1830_, v___x_1837_, v_root_1831_, v_a_1832_, v_a_1833_, v_a_1834_, v_a_1835_);
return v___x_1838_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchClone_getMatchKeyArgs___boxed(lean_object* v_e_1839_, lean_object* v_root_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_, lean_object* v_a_1843_, lean_object* v_a_1844_, lean_object* v_a_1845_){
_start:
{
uint8_t v_root_boxed_1846_; lean_object* v_res_1847_; 
v_root_boxed_1846_ = lean_unbox(v_root_1840_);
v_res_1847_ = l_Lean_Meta_LazyDiscrTree_MatchClone_getMatchKeyArgs(v_e_1839_, v_root_boxed_1846_, v_a_1841_, v_a_1842_, v_a_1843_, v_a_1844_);
lean_dec(v_a_1844_);
lean_dec_ref(v_a_1843_);
lean_dec(v_a_1842_);
lean_dec_ref(v_a_1841_);
return v_res_1847_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1(void){
_start:
{
lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; 
v___x_1850_ = lean_box(0);
v___x_1851_ = lean_unsigned_to_nat(16u);
v___x_1852_ = lean_mk_array(v___x_1851_, v___x_1850_);
return v___x_1852_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2(void){
_start:
{
lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; 
v___x_1853_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1);
v___x_1854_ = lean_unsigned_to_nat(0u);
v___x_1855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1855_, 0, v___x_1854_);
lean_ctor_set(v___x_1855_, 1, v___x_1853_);
return v___x_1855_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__4(void){
_start:
{
lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; 
v___x_1858_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__3));
v___x_1859_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_1860_ = lean_unsigned_to_nat(0u);
v___x_1861_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__0));
v___x_1862_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1862_, 0, v___x_1861_);
lean_ctor_set(v___x_1862_, 1, v___x_1860_);
lean_ctor_set(v___x_1862_, 2, v___x_1859_);
lean_ctor_set(v___x_1862_, 3, v___x_1858_);
return v___x_1862_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg(){
_start:
{
lean_object* v___x_1864_; 
v___x_1864_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__4, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__4_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__4);
return v___x_1864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___boxed(lean_object* v___dummy_1865_){
_start:
{
lean_object* v_res_1866_; 
v_res_1866_ = l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg();
return v_res_1866_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0(void){
_start:
{
lean_object* v___x_1867_; 
v___x_1867_ = l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg();
return v___x_1867_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default(lean_object* v_00_u03b1_1868_){
_start:
{
lean_object* v___x_1869_; 
v___x_1869_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0);
return v___x_1869_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie___redArg(){
_start:
{
lean_object* v___x_1871_; 
v___x_1871_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0);
return v___x_1871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie___redArg___boxed(lean_object* v___dummy_1872_){
_start:
{
lean_object* v_res_1873_; 
v_res_1873_ = l_Lean_Meta_LazyDiscrTree_instInhabitedTrie___redArg();
return v_res_1873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedTrie(lean_object* v_a_1874_){
_start:
{
lean_object* v___x_1875_; 
v___x_1875_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0);
return v___x_1875_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__1(void){
_start:
{
lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; 
v___x_1878_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_1879_ = lean_unsigned_to_nat(0u);
v___x_1880_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_1881_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1881_, 0, v___x_1880_);
lean_ctor_set(v___x_1881_, 1, v___x_1879_);
lean_ctor_set(v___x_1881_, 2, v___x_1878_);
lean_ctor_set(v___x_1881_, 3, v___x_1880_);
return v___x_1881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg(){
_start:
{
lean_object* v___x_1883_; 
v___x_1883_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__1);
return v___x_1883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___boxed(lean_object* v___dummy_1884_){
_start:
{
lean_object* v_res_1885_; 
v_res_1885_ = l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg();
return v_res_1885_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___closed__0(void){
_start:
{
lean_object* v___x_1886_; 
v___x_1886_ = l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg();
return v___x_1886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie(lean_object* v_00_u03b1_1887_){
_start:
{
lean_object* v___x_1888_; 
v___x_1888_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___closed__0, &l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___closed__0);
return v___x_1888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Trie_pushPending___redArg(lean_object* v_x_1889_, lean_object* v_x_1890_){
_start:
{
lean_object* v_values_1891_; lean_object* v_star_1892_; lean_object* v_children_1893_; lean_object* v_pending_1894_; lean_object* v___x_1896_; uint8_t v_isShared_1897_; uint8_t v_isSharedCheck_1902_; 
v_values_1891_ = lean_ctor_get(v_x_1889_, 0);
v_star_1892_ = lean_ctor_get(v_x_1889_, 1);
v_children_1893_ = lean_ctor_get(v_x_1889_, 2);
v_pending_1894_ = lean_ctor_get(v_x_1889_, 3);
v_isSharedCheck_1902_ = !lean_is_exclusive(v_x_1889_);
if (v_isSharedCheck_1902_ == 0)
{
v___x_1896_ = v_x_1889_;
v_isShared_1897_ = v_isSharedCheck_1902_;
goto v_resetjp_1895_;
}
else
{
lean_inc(v_pending_1894_);
lean_inc(v_children_1893_);
lean_inc(v_star_1892_);
lean_inc(v_values_1891_);
lean_dec(v_x_1889_);
v___x_1896_ = lean_box(0);
v_isShared_1897_ = v_isSharedCheck_1902_;
goto v_resetjp_1895_;
}
v_resetjp_1895_:
{
lean_object* v___x_1898_; lean_object* v___x_1900_; 
v___x_1898_ = lean_array_push(v_pending_1894_, v_x_1890_);
if (v_isShared_1897_ == 0)
{
lean_ctor_set(v___x_1896_, 3, v___x_1898_);
v___x_1900_ = v___x_1896_;
goto v_reusejp_1899_;
}
else
{
lean_object* v_reuseFailAlloc_1901_; 
v_reuseFailAlloc_1901_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1901_, 0, v_values_1891_);
lean_ctor_set(v_reuseFailAlloc_1901_, 1, v_star_1892_);
lean_ctor_set(v_reuseFailAlloc_1901_, 2, v_children_1893_);
lean_ctor_set(v_reuseFailAlloc_1901_, 3, v___x_1898_);
v___x_1900_ = v_reuseFailAlloc_1901_;
goto v_reusejp_1899_;
}
v_reusejp_1899_:
{
return v___x_1900_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Trie_pushPending(lean_object* v_00_u03b1_1903_, lean_object* v_x_1904_, lean_object* v_x_1905_){
_start:
{
lean_object* v___x_1906_; 
v___x_1906_ = l_Lean_Meta_LazyDiscrTree_Trie_pushPending___redArg(v_x_1904_, v_x_1905_);
return v___x_1906_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0(void){
_start:
{
lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; 
v___x_1907_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0);
v___x_1908_ = lean_unsigned_to_nat(1u);
v___x_1909_ = lean_mk_empty_array_with_capacity(v___x_1908_);
v___x_1910_ = lean_array_push(v___x_1909_, v___x_1907_);
return v___x_1910_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__1(void){
_start:
{
lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; 
v___x_1911_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_1912_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0);
v___x_1913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1913_, 0, v___x_1912_);
lean_ctor_set(v___x_1913_, 1, v___x_1911_);
return v___x_1913_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabited___redArg(){
_start:
{
lean_object* v___x_1915_; 
v___x_1915_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__1);
return v___x_1915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___boxed(lean_object* v___dummy_1916_){
_start:
{
lean_object* v_res_1917_; 
v_res_1917_ = l_Lean_Meta_LazyDiscrTree_instInhabited___redArg();
return v_res_1917_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_1918_; 
v___x_1918_ = l_Lean_Meta_LazyDiscrTree_instInhabited___redArg();
return v___x_1918_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabited(lean_object* v_00_u03b1_1919_){
_start:
{
lean_object* v___x_1920_; 
v___x_1920_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabited___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabited___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabited___closed__0);
return v___x_1920_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0(lean_object* v_msgData_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_){
_start:
{
lean_object* v___x_1927_; lean_object* v_env_1928_; uint8_t v___x_1929_; lean_object* v_env_1930_; lean_object* v___x_1931_; lean_object* v_toCold_1932_; lean_object* v_mctx_1933_; lean_object* v_lctx_1934_; lean_object* v_options_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; 
v___x_1927_ = lean_st_ref_get(v___y_1925_);
v_env_1928_ = lean_ctor_get(v___x_1927_, 0);
lean_inc_ref(v_env_1928_);
lean_dec(v___x_1927_);
v___x_1929_ = 0;
v_env_1930_ = l_Lean_Environment_setRecordingDeps(v_env_1928_, v___x_1929_);
v___x_1931_ = lean_st_ref_get(v___y_1923_);
v_toCold_1932_ = lean_ctor_get(v___y_1924_, 0);
v_mctx_1933_ = lean_ctor_get(v___x_1931_, 0);
lean_inc_ref(v_mctx_1933_);
lean_dec(v___x_1931_);
v_lctx_1934_ = lean_ctor_get(v___y_1922_, 2);
v_options_1935_ = lean_ctor_get(v_toCold_1932_, 2);
lean_inc_ref(v_options_1935_);
lean_inc_ref(v_lctx_1934_);
v___x_1936_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1936_, 0, v_env_1930_);
lean_ctor_set(v___x_1936_, 1, v_mctx_1933_);
lean_ctor_set(v___x_1936_, 2, v_lctx_1934_);
lean_ctor_set(v___x_1936_, 3, v_options_1935_);
v___x_1937_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1937_, 0, v___x_1936_);
lean_ctor_set(v___x_1937_, 1, v_msgData_1921_);
v___x_1938_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1938_, 0, v___x_1937_);
return v___x_1938_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0___boxed(lean_object* v_msgData_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_){
_start:
{
lean_object* v_res_1945_; 
v_res_1945_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0(v_msgData_1939_, v___y_1940_, v___y_1941_, v___y_1942_, v___y_1943_);
lean_dec(v___y_1943_);
lean_dec_ref(v___y_1942_);
lean_dec(v___y_1941_);
lean_dec_ref(v___y_1940_);
return v_res_1945_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg(lean_object* v_msg_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_){
_start:
{
lean_object* v_ref_1952_; lean_object* v___x_1953_; lean_object* v_a_1954_; lean_object* v___x_1956_; uint8_t v_isShared_1957_; uint8_t v_isSharedCheck_1962_; 
v_ref_1952_ = lean_ctor_get(v___y_1949_, 2);
v___x_1953_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0(v_msg_1946_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_);
v_a_1954_ = lean_ctor_get(v___x_1953_, 0);
v_isSharedCheck_1962_ = !lean_is_exclusive(v___x_1953_);
if (v_isSharedCheck_1962_ == 0)
{
v___x_1956_ = v___x_1953_;
v_isShared_1957_ = v_isSharedCheck_1962_;
goto v_resetjp_1955_;
}
else
{
lean_inc(v_a_1954_);
lean_dec(v___x_1953_);
v___x_1956_ = lean_box(0);
v_isShared_1957_ = v_isSharedCheck_1962_;
goto v_resetjp_1955_;
}
v_resetjp_1955_:
{
lean_object* v___x_1958_; lean_object* v___x_1960_; 
lean_inc(v_ref_1952_);
v___x_1958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1958_, 0, v_ref_1952_);
lean_ctor_set(v___x_1958_, 1, v_a_1954_);
if (v_isShared_1957_ == 0)
{
lean_ctor_set_tag(v___x_1956_, 1);
lean_ctor_set(v___x_1956_, 0, v___x_1958_);
v___x_1960_ = v___x_1956_;
goto v_reusejp_1959_;
}
else
{
lean_object* v_reuseFailAlloc_1961_; 
v_reuseFailAlloc_1961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1961_, 0, v___x_1958_);
v___x_1960_ = v_reuseFailAlloc_1961_;
goto v_reusejp_1959_;
}
v_reusejp_1959_:
{
return v___x_1960_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg___boxed(lean_object* v_msg_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_){
_start:
{
lean_object* v_res_1969_; 
v_res_1969_ = l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg(v_msg_1963_, v___y_1964_, v___y_1965_, v___y_1966_, v___y_1967_);
lean_dec(v___y_1967_);
lean_dec_ref(v___y_1966_);
lean_dec(v___y_1965_);
lean_dec_ref(v___y_1964_);
return v_res_1969_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_pushArgs___closed__1(void){
_start:
{
lean_object* v___x_1971_; lean_object* v___x_1972_; 
v___x_1971_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_pushArgs___closed__0));
v___x_1972_ = l_Lean_stringToMessageData(v___x_1971_);
return v___x_1972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushArgs(uint8_t v_root_1973_, lean_object* v_todo_1974_, lean_object* v_e_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_){
_start:
{
lean_object* v_v_1982_; uint8_t v___x_1986_; 
v___x_1986_ = l_Lean_Meta_DiscrTree_hasNoindexAnnotation(v_e_1975_);
if (v___x_1986_ == 0)
{
lean_object* v___x_1987_; 
v___x_1987_ = l_Lean_Meta_DiscrTree_reduceDT(v_e_1975_, v_root_1973_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_);
if (lean_ptr_tag(v___x_1987_) == 0)
{
lean_object* v_a_1988_; lean_object* v___x_1990_; uint8_t v_isShared_1991_; uint8_t v_isSharedCheck_2130_; 
v_a_1988_ = lean_ctor_get(v___x_1987_, 0);
v_isSharedCheck_2130_ = !lean_is_exclusive(v___x_1987_);
if (v_isSharedCheck_2130_ == 0)
{
v___x_1990_ = v___x_1987_;
v_isShared_1991_ = v_isSharedCheck_2130_;
goto v_resetjp_1989_;
}
else
{
lean_inc(v_a_1988_);
lean_dec(v___x_1987_);
v___x_1990_ = lean_box(0);
v_isShared_1991_ = v_isSharedCheck_2130_;
goto v_resetjp_1989_;
}
v_resetjp_1989_:
{
lean_object* v___x_1992_; lean_object* v_k_1994_; lean_object* v_nargs_1995_; lean_object* v_todo_1996_; lean_object* v___y_1997_; lean_object* v___y_1998_; lean_object* v___y_1999_; lean_object* v___y_2000_; 
v___x_1992_ = l_Lean_Expr_getAppFn(v_a_1988_);
switch(lean_ptr_tag(v___x_1992_))
{
case 9:
{
lean_object* v_a_2039_; 
lean_del_object(v___x_1990_);
lean_dec(v_a_1988_);
v_a_2039_ = lean_ctor_get(v___x_1992_, 0);
lean_inc_ref(v_a_2039_);
lean_dec_ref_known(v___x_1992_, 1);
v_v_1982_ = v_a_2039_;
goto v___jp_1981_;
}
case 4:
{
lean_object* v_declName_2040_; lean_object* v___y_2042_; lean_object* v___y_2043_; lean_object* v___y_2044_; lean_object* v___y_2045_; 
lean_del_object(v___x_1990_);
v_declName_2040_ = lean_ctor_get(v___x_1992_, 0);
if (v_root_1973_ == 0)
{
lean_object* v___x_2048_; 
lean_inc(v_a_1988_);
v___x_2048_ = l_Lean_Meta_LazyDiscrTree_MatchClone_toNatLit_x3f(v_a_1988_);
if (lean_obj_tag(v___x_2048_) == 1)
{
lean_object* v_val_2049_; 
lean_dec_ref_known(v___x_1992_, 2);
lean_dec(v_a_1988_);
v_val_2049_ = lean_ctor_get(v___x_2048_, 0);
lean_inc(v_val_2049_);
lean_dec_ref_known(v___x_2048_, 1);
v_v_1982_ = v_val_2049_;
goto v___jp_1981_;
}
else
{
lean_object* v___x_2050_; 
lean_dec(v___x_2048_);
v___x_2050_ = l_Lean_Meta_LazyDiscrTree_MatchClone_isNatOffset(v_declName_2040_, v_a_1988_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_);
if (lean_ptr_tag(v___x_2050_) == 0)
{
lean_object* v_a_2051_; lean_object* v___x_2053_; uint8_t v_isShared_2054_; uint8_t v_isSharedCheck_2061_; 
v_a_2051_ = lean_ctor_get(v___x_2050_, 0);
v_isSharedCheck_2061_ = !lean_is_exclusive(v___x_2050_);
if (v_isSharedCheck_2061_ == 0)
{
v___x_2053_ = v___x_2050_;
v_isShared_2054_ = v_isSharedCheck_2061_;
goto v_resetjp_2052_;
}
else
{
lean_inc(v_a_2051_);
lean_dec(v___x_2050_);
v___x_2053_ = lean_box(0);
v_isShared_2054_ = v_isSharedCheck_2061_;
goto v_resetjp_2052_;
}
v_resetjp_2052_:
{
uint8_t v___x_2055_; 
v___x_2055_ = lean_unbox(v_a_2051_);
lean_dec(v_a_2051_);
if (v___x_2055_ == 0)
{
lean_del_object(v___x_2053_);
v___y_2042_ = v_a_1976_;
v___y_2043_ = v_a_1977_;
v___y_2044_ = v_a_1978_;
v___y_2045_ = v_a_1979_;
goto v___jp_2041_;
}
else
{
lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2059_; 
lean_dec_ref_known(v___x_1992_, 2);
lean_dec(v_a_1988_);
v___x_2056_ = lean_box(3);
v___x_2057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2057_, 0, v___x_2056_);
lean_ctor_set(v___x_2057_, 1, v_todo_1974_);
if (v_isShared_2054_ == 0)
{
lean_ctor_set(v___x_2053_, 0, v___x_2057_);
v___x_2059_ = v___x_2053_;
goto v_reusejp_2058_;
}
else
{
lean_object* v_reuseFailAlloc_2060_; 
v_reuseFailAlloc_2060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2060_, 0, v___x_2057_);
v___x_2059_ = v_reuseFailAlloc_2060_;
goto v_reusejp_2058_;
}
v_reusejp_2058_:
{
return v___x_2059_;
}
}
}
}
else
{
lean_object* v_a_2062_; lean_object* v___x_2064_; uint8_t v_isShared_2065_; uint8_t v_isSharedCheck_2069_; 
lean_dec_ref_known(v___x_1992_, 2);
lean_dec(v_a_1988_);
lean_dec_ref(v_todo_1974_);
v_a_2062_ = lean_ctor_get(v___x_2050_, 0);
v_isSharedCheck_2069_ = !lean_is_exclusive(v___x_2050_);
if (v_isSharedCheck_2069_ == 0)
{
v___x_2064_ = v___x_2050_;
v_isShared_2065_ = v_isSharedCheck_2069_;
goto v_resetjp_2063_;
}
else
{
lean_inc(v_a_2062_);
lean_dec(v___x_2050_);
v___x_2064_ = lean_box(0);
v_isShared_2065_ = v_isSharedCheck_2069_;
goto v_resetjp_2063_;
}
v_resetjp_2063_:
{
lean_object* v___x_2067_; 
if (v_isShared_2065_ == 0)
{
v___x_2067_ = v___x_2064_;
goto v_reusejp_2066_;
}
else
{
lean_object* v_reuseFailAlloc_2068_; 
v_reuseFailAlloc_2068_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2068_, 0, v_a_2062_);
v___x_2067_ = v_reuseFailAlloc_2068_;
goto v_reusejp_2066_;
}
v_reusejp_2066_:
{
return v___x_2067_;
}
}
}
}
}
else
{
v___y_2042_ = v_a_1976_;
v___y_2043_ = v_a_1977_;
v___y_2044_ = v_a_1978_;
v___y_2045_ = v_a_1979_;
goto v___jp_2041_;
}
v___jp_2041_:
{
lean_object* v___x_2046_; lean_object* v___x_2047_; 
v___x_2046_ = l_Lean_Expr_getAppNumArgs(v_a_1988_);
lean_inc(v___x_2046_);
lean_inc(v_declName_2040_);
v___x_2047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2047_, 0, v_declName_2040_);
lean_ctor_set(v___x_2047_, 1, v___x_2046_);
v_k_1994_ = v___x_2047_;
v_nargs_1995_ = v___x_2046_;
v_todo_1996_ = v_todo_1974_;
v___y_1997_ = v___y_2042_;
v___y_1998_ = v___y_2043_;
v___y_1999_ = v___y_2044_;
v___y_2000_ = v___y_2045_;
goto v___jp_1993_;
}
}
case 11:
{
lean_object* v_typeName_2070_; lean_object* v_idx_2071_; lean_object* v_struct_2072_; lean_object* v___x_2073_; lean_object* v___y_2075_; lean_object* v_env_2079_; uint8_t v___x_2080_; 
lean_del_object(v___x_1990_);
v_typeName_2070_ = lean_ctor_get(v___x_1992_, 0);
v_idx_2071_ = lean_ctor_get(v___x_1992_, 1);
v_struct_2072_ = lean_ctor_get(v___x_1992_, 2);
v___x_2073_ = lean_st_ref_get(v_a_1979_);
v_env_2079_ = lean_ctor_get(v___x_2073_, 0);
lean_inc_ref(v_env_2079_);
lean_dec(v___x_2073_);
v___x_2080_ = l_Lean_isClass(v_env_2079_, v_typeName_2070_);
lean_dec_ref(v_env_2079_);
if (v___x_2080_ == 0)
{
lean_inc_ref(v_struct_2072_);
v___y_2075_ = v_struct_2072_;
goto v___jp_2074_;
}
else
{
lean_object* v___x_2081_; 
lean_inc_ref(v_struct_2072_);
v___x_2081_ = l_Lean_Meta_DiscrTree_mkNoindexAnnotation(v_struct_2072_);
v___y_2075_ = v___x_2081_;
goto v___jp_2074_;
}
v___jp_2074_:
{
lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; 
v___x_2076_ = l_Lean_Expr_getAppNumArgs(v_a_1988_);
lean_inc(v___x_2076_);
lean_inc(v_idx_2071_);
lean_inc(v_typeName_2070_);
v___x_2077_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v___x_2077_, 0, v_typeName_2070_);
lean_ctor_set(v___x_2077_, 1, v_idx_2071_);
lean_ctor_set(v___x_2077_, 2, v___x_2076_);
v___x_2078_ = lean_array_push(v_todo_1974_, v___y_2075_);
v_k_1994_ = v___x_2077_;
v_nargs_1995_ = v___x_2076_;
v_todo_1996_ = v___x_2078_;
v___y_1997_ = v_a_1976_;
v___y_1998_ = v_a_1977_;
v___y_1999_ = v_a_1978_;
v___y_2000_ = v_a_1979_;
goto v___jp_1993_;
}
}
case 1:
{
lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2085_; 
lean_dec_ref_known(v___x_1992_, 1);
lean_dec(v_a_1988_);
v___x_2082_ = lean_box(3);
v___x_2083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2083_, 0, v___x_2082_);
lean_ctor_set(v___x_2083_, 1, v_todo_1974_);
if (v_isShared_1991_ == 0)
{
lean_ctor_set(v___x_1990_, 0, v___x_2083_);
v___x_2085_ = v___x_1990_;
goto v_reusejp_2084_;
}
else
{
lean_object* v_reuseFailAlloc_2086_; 
v_reuseFailAlloc_2086_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2086_, 0, v___x_2083_);
v___x_2085_ = v_reuseFailAlloc_2086_;
goto v_reusejp_2084_;
}
v_reusejp_2084_:
{
return v___x_2085_;
}
}
case 2:
{
lean_object* v_mvarId_2087_; lean_object* v___x_2088_; uint8_t v___x_2089_; 
lean_dec(v_a_1988_);
v_mvarId_2087_ = lean_ctor_get(v___x_1992_, 0);
lean_inc(v_mvarId_2087_);
lean_dec_ref_known(v___x_1992_, 1);
v___x_2088_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchClone_tmpMVarId));
v___x_2089_ = l_Lean_instBEqMVarId_beq(v_mvarId_2087_, v___x_2088_);
lean_dec(v_mvarId_2087_);
if (v___x_2089_ == 0)
{
lean_object* v___x_2090_; lean_object* v___x_2091_; 
lean_del_object(v___x_1990_);
lean_dec_ref(v_todo_1974_);
v___x_2090_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_pushArgs___closed__1, &l_Lean_Meta_LazyDiscrTree_pushArgs___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_pushArgs___closed__1);
v___x_2091_ = l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg(v___x_2090_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_);
return v___x_2091_;
}
else
{
lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2095_; 
v___x_2092_ = lean_box(3);
v___x_2093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2093_, 0, v___x_2092_);
lean_ctor_set(v___x_2093_, 1, v_todo_1974_);
if (v_isShared_1991_ == 0)
{
lean_ctor_set(v___x_1990_, 0, v___x_2093_);
v___x_2095_ = v___x_1990_;
goto v_reusejp_2094_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v___x_2093_);
v___x_2095_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2094_;
}
v_reusejp_2094_:
{
return v___x_2095_;
}
}
}
case 7:
{
lean_object* v_binderType_2097_; lean_object* v_body_2098_; lean_object* v_b_2100_; uint8_t v___x_2114_; 
lean_dec(v_a_1988_);
v_binderType_2097_ = lean_ctor_get(v___x_1992_, 1);
lean_inc_ref(v_binderType_2097_);
v_body_2098_ = lean_ctor_get(v___x_1992_, 2);
lean_inc_ref(v_body_2098_);
lean_dec_ref_known(v___x_1992_, 3);
v___x_2114_ = l_Lean_Expr_hasLooseBVars(v_body_2098_);
if (v___x_2114_ == 0)
{
v_b_2100_ = v_body_2098_;
goto v___jp_2099_;
}
else
{
lean_object* v___x_2115_; 
v___x_2115_ = l_Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta(v_body_2098_, v_a_1978_, v_a_1979_);
if (lean_ptr_tag(v___x_2115_) == 0)
{
lean_object* v_a_2116_; 
v_a_2116_ = lean_ctor_get(v___x_2115_, 0);
lean_inc(v_a_2116_);
lean_dec_ref_known(v___x_2115_, 1);
v_b_2100_ = v_a_2116_;
goto v___jp_2099_;
}
else
{
lean_object* v_a_2117_; lean_object* v___x_2119_; uint8_t v_isShared_2120_; uint8_t v_isSharedCheck_2124_; 
lean_dec_ref(v_binderType_2097_);
lean_del_object(v___x_1990_);
lean_dec_ref(v_todo_1974_);
v_a_2117_ = lean_ctor_get(v___x_2115_, 0);
v_isSharedCheck_2124_ = !lean_is_exclusive(v___x_2115_);
if (v_isSharedCheck_2124_ == 0)
{
v___x_2119_ = v___x_2115_;
v_isShared_2120_ = v_isSharedCheck_2124_;
goto v_resetjp_2118_;
}
else
{
lean_inc(v_a_2117_);
lean_dec(v___x_2115_);
v___x_2119_ = lean_box(0);
v_isShared_2120_ = v_isSharedCheck_2124_;
goto v_resetjp_2118_;
}
v_resetjp_2118_:
{
lean_object* v___x_2122_; 
if (v_isShared_2120_ == 0)
{
v___x_2122_ = v___x_2119_;
goto v_reusejp_2121_;
}
else
{
lean_object* v_reuseFailAlloc_2123_; 
v_reuseFailAlloc_2123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2123_, 0, v_a_2117_);
v___x_2122_ = v_reuseFailAlloc_2123_;
goto v_reusejp_2121_;
}
v_reusejp_2121_:
{
return v___x_2122_;
}
}
}
}
v___jp_2099_:
{
uint8_t v___x_2101_; 
v___x_2101_ = l_Lean_Expr_hasLooseBVars(v_b_2100_);
if (v___x_2101_ == 0)
{
lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2107_; 
v___x_2102_ = lean_box(5);
v___x_2103_ = lean_array_push(v_todo_1974_, v_binderType_2097_);
v___x_2104_ = lean_array_push(v___x_2103_, v_b_2100_);
v___x_2105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2105_, 0, v___x_2102_);
lean_ctor_set(v___x_2105_, 1, v___x_2104_);
if (v_isShared_1991_ == 0)
{
lean_ctor_set(v___x_1990_, 0, v___x_2105_);
v___x_2107_ = v___x_1990_;
goto v_reusejp_2106_;
}
else
{
lean_object* v_reuseFailAlloc_2108_; 
v_reuseFailAlloc_2108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2108_, 0, v___x_2105_);
v___x_2107_ = v_reuseFailAlloc_2108_;
goto v_reusejp_2106_;
}
v_reusejp_2106_:
{
return v___x_2107_;
}
}
else
{
lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2112_; 
lean_dec_ref(v_b_2100_);
lean_dec_ref(v_binderType_2097_);
v___x_2109_ = lean_box(4);
v___x_2110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2110_, 0, v___x_2109_);
lean_ctor_set(v___x_2110_, 1, v_todo_1974_);
if (v_isShared_1991_ == 0)
{
lean_ctor_set(v___x_1990_, 0, v___x_2110_);
v___x_2112_ = v___x_1990_;
goto v_reusejp_2111_;
}
else
{
lean_object* v_reuseFailAlloc_2113_; 
v_reuseFailAlloc_2113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2113_, 0, v___x_2110_);
v___x_2112_ = v_reuseFailAlloc_2113_;
goto v_reusejp_2111_;
}
v_reusejp_2111_:
{
return v___x_2112_;
}
}
}
}
default: 
{
lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2128_; 
lean_dec_ref(v___x_1992_);
lean_dec(v_a_1988_);
v___x_2125_ = lean_box(4);
v___x_2126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2126_, 0, v___x_2125_);
lean_ctor_set(v___x_2126_, 1, v_todo_1974_);
if (v_isShared_1991_ == 0)
{
lean_ctor_set(v___x_1990_, 0, v___x_2126_);
v___x_2128_ = v___x_1990_;
goto v_reusejp_2127_;
}
else
{
lean_object* v_reuseFailAlloc_2129_; 
v_reuseFailAlloc_2129_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2129_, 0, v___x_2126_);
v___x_2128_ = v_reuseFailAlloc_2129_;
goto v_reusejp_2127_;
}
v_reusejp_2127_:
{
return v___x_2128_;
}
}
}
v___jp_1993_:
{
lean_object* v___x_2001_; 
lean_inc(v_nargs_1995_);
v___x_2001_ = l_Lean_Meta_getFunInfoNArgs(v___x_1992_, v_nargs_1995_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_);
if (lean_ptr_tag(v___x_2001_) == 0)
{
lean_object* v_a_2002_; lean_object* v_paramInfo_2003_; lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2029_; 
v_a_2002_ = lean_ctor_get(v___x_2001_, 0);
lean_inc(v_a_2002_);
lean_dec_ref_known(v___x_2001_, 1);
v_paramInfo_2003_ = lean_ctor_get(v_a_2002_, 0);
v_isSharedCheck_2029_ = !lean_is_exclusive(v_a_2002_);
if (v_isSharedCheck_2029_ == 0)
{
lean_object* v_unused_2030_; 
v_unused_2030_ = lean_ctor_get(v_a_2002_, 1);
lean_dec(v_unused_2030_);
v___x_2005_ = v_a_2002_;
v_isShared_2006_ = v_isSharedCheck_2029_;
goto v_resetjp_2004_;
}
else
{
lean_inc(v_paramInfo_2003_);
lean_dec(v_a_2002_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2029_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; 
v___x_2007_ = lean_unsigned_to_nat(1u);
v___x_2008_ = lean_nat_sub(v_nargs_1995_, v___x_2007_);
lean_dec(v_nargs_1995_);
v___x_2009_ = l_Lean_Meta_LazyDiscrTree_MatchClone_pushArgsAux(v_paramInfo_2003_, v___x_2008_, v_a_1988_, v_todo_1996_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_);
lean_dec_ref(v_paramInfo_2003_);
if (lean_ptr_tag(v___x_2009_) == 0)
{
lean_object* v_a_2010_; lean_object* v___x_2012_; uint8_t v_isShared_2013_; uint8_t v_isSharedCheck_2020_; 
v_a_2010_ = lean_ctor_get(v___x_2009_, 0);
v_isSharedCheck_2020_ = !lean_is_exclusive(v___x_2009_);
if (v_isSharedCheck_2020_ == 0)
{
v___x_2012_ = v___x_2009_;
v_isShared_2013_ = v_isSharedCheck_2020_;
goto v_resetjp_2011_;
}
else
{
lean_inc(v_a_2010_);
lean_dec(v___x_2009_);
v___x_2012_ = lean_box(0);
v_isShared_2013_ = v_isSharedCheck_2020_;
goto v_resetjp_2011_;
}
v_resetjp_2011_:
{
lean_object* v___x_2015_; 
if (v_isShared_2006_ == 0)
{
lean_ctor_set(v___x_2005_, 1, v_a_2010_);
lean_ctor_set(v___x_2005_, 0, v_k_1994_);
v___x_2015_ = v___x_2005_;
goto v_reusejp_2014_;
}
else
{
lean_object* v_reuseFailAlloc_2019_; 
v_reuseFailAlloc_2019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2019_, 0, v_k_1994_);
lean_ctor_set(v_reuseFailAlloc_2019_, 1, v_a_2010_);
v___x_2015_ = v_reuseFailAlloc_2019_;
goto v_reusejp_2014_;
}
v_reusejp_2014_:
{
lean_object* v___x_2017_; 
if (v_isShared_2013_ == 0)
{
lean_ctor_set(v___x_2012_, 0, v___x_2015_);
v___x_2017_ = v___x_2012_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v___x_2015_);
v___x_2017_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
return v___x_2017_;
}
}
}
}
else
{
lean_object* v_a_2021_; lean_object* v___x_2023_; uint8_t v_isShared_2024_; uint8_t v_isSharedCheck_2028_; 
lean_del_object(v___x_2005_);
lean_dec(v_k_1994_);
v_a_2021_ = lean_ctor_get(v___x_2009_, 0);
v_isSharedCheck_2028_ = !lean_is_exclusive(v___x_2009_);
if (v_isSharedCheck_2028_ == 0)
{
v___x_2023_ = v___x_2009_;
v_isShared_2024_ = v_isSharedCheck_2028_;
goto v_resetjp_2022_;
}
else
{
lean_inc(v_a_2021_);
lean_dec(v___x_2009_);
v___x_2023_ = lean_box(0);
v_isShared_2024_ = v_isSharedCheck_2028_;
goto v_resetjp_2022_;
}
v_resetjp_2022_:
{
lean_object* v___x_2026_; 
if (v_isShared_2024_ == 0)
{
v___x_2026_ = v___x_2023_;
goto v_reusejp_2025_;
}
else
{
lean_object* v_reuseFailAlloc_2027_; 
v_reuseFailAlloc_2027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2027_, 0, v_a_2021_);
v___x_2026_ = v_reuseFailAlloc_2027_;
goto v_reusejp_2025_;
}
v_reusejp_2025_:
{
return v___x_2026_;
}
}
}
}
}
else
{
lean_object* v_a_2031_; lean_object* v___x_2033_; uint8_t v_isShared_2034_; uint8_t v_isSharedCheck_2038_; 
lean_dec_ref(v_todo_1996_);
lean_dec(v_nargs_1995_);
lean_dec(v_k_1994_);
lean_dec(v_a_1988_);
v_a_2031_ = lean_ctor_get(v___x_2001_, 0);
v_isSharedCheck_2038_ = !lean_is_exclusive(v___x_2001_);
if (v_isSharedCheck_2038_ == 0)
{
v___x_2033_ = v___x_2001_;
v_isShared_2034_ = v_isSharedCheck_2038_;
goto v_resetjp_2032_;
}
else
{
lean_inc(v_a_2031_);
lean_dec(v___x_2001_);
v___x_2033_ = lean_box(0);
v_isShared_2034_ = v_isSharedCheck_2038_;
goto v_resetjp_2032_;
}
v_resetjp_2032_:
{
lean_object* v___x_2036_; 
if (v_isShared_2034_ == 0)
{
v___x_2036_ = v___x_2033_;
goto v_reusejp_2035_;
}
else
{
lean_object* v_reuseFailAlloc_2037_; 
v_reuseFailAlloc_2037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2037_, 0, v_a_2031_);
v___x_2036_ = v_reuseFailAlloc_2037_;
goto v_reusejp_2035_;
}
v_reusejp_2035_:
{
return v___x_2036_;
}
}
}
}
}
}
else
{
lean_object* v_a_2131_; lean_object* v___x_2133_; uint8_t v_isShared_2134_; uint8_t v_isSharedCheck_2138_; 
lean_dec_ref(v_todo_1974_);
v_a_2131_ = lean_ctor_get(v___x_1987_, 0);
v_isSharedCheck_2138_ = !lean_is_exclusive(v___x_1987_);
if (v_isSharedCheck_2138_ == 0)
{
v___x_2133_ = v___x_1987_;
v_isShared_2134_ = v_isSharedCheck_2138_;
goto v_resetjp_2132_;
}
else
{
lean_inc(v_a_2131_);
lean_dec(v___x_1987_);
v___x_2133_ = lean_box(0);
v_isShared_2134_ = v_isSharedCheck_2138_;
goto v_resetjp_2132_;
}
v_resetjp_2132_:
{
lean_object* v___x_2136_; 
if (v_isShared_2134_ == 0)
{
v___x_2136_ = v___x_2133_;
goto v_reusejp_2135_;
}
else
{
lean_object* v_reuseFailAlloc_2137_; 
v_reuseFailAlloc_2137_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2137_, 0, v_a_2131_);
v___x_2136_ = v_reuseFailAlloc_2137_;
goto v_reusejp_2135_;
}
v_reusejp_2135_:
{
return v___x_2136_;
}
}
}
}
else
{
lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; 
lean_dec_ref(v_e_1975_);
v___x_2139_ = lean_box(3);
v___x_2140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2140_, 0, v___x_2139_);
lean_ctor_set(v___x_2140_, 1, v_todo_1974_);
v___x_2141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2141_, 0, v___x_2140_);
return v___x_2141_;
}
v___jp_1981_:
{
lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; 
v___x_1983_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1983_, 0, v_v_1982_);
v___x_1984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1984_, 0, v___x_1983_);
lean_ctor_set(v___x_1984_, 1, v_todo_1974_);
v___x_1985_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1985_, 0, v___x_1984_);
return v___x_1985_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushArgs___boxed(lean_object* v_root_2142_, lean_object* v_todo_2143_, lean_object* v_e_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_, lean_object* v_a_2148_, lean_object* v_a_2149_){
_start:
{
uint8_t v_root_boxed_2150_; lean_object* v_res_2151_; 
v_root_boxed_2150_ = lean_unbox(v_root_2142_);
v_res_2151_ = l_Lean_Meta_LazyDiscrTree_pushArgs(v_root_boxed_2150_, v_todo_2143_, v_e_2144_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_);
lean_dec(v_a_2148_);
lean_dec_ref(v_a_2147_);
lean_dec(v_a_2146_);
lean_dec_ref(v_a_2145_);
return v_res_2151_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0(lean_object* v_00_u03b1_2152_, lean_object* v_msg_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_){
_start:
{
lean_object* v___x_2159_; 
v___x_2159_ = l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___redArg(v_msg_2153_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_);
return v___x_2159_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0___boxed(lean_object* v_00_u03b1_2160_, lean_object* v_msg_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_){
_start:
{
lean_object* v_res_2167_; 
v_res_2167_ = l_Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0(v_00_u03b1_2160_, v_msg_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
lean_dec(v___y_2165_);
lean_dec_ref(v___y_2164_);
lean_dec(v___y_2163_);
lean_dec_ref(v___y_2162_);
return v_res_2167_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_initCapacity(void){
_start:
{
lean_object* v___x_2168_; 
v___x_2168_ = lean_unsigned_to_nat(8u);
return v___x_2168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_rootKey(lean_object* v_e_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_, lean_object* v_a_2172_, lean_object* v_a_2173_){
_start:
{
uint8_t v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___x_2175_ = 1;
v___x_2176_ = lean_unsigned_to_nat(8u);
v___x_2177_ = lean_mk_empty_array_with_capacity(v___x_2176_);
v___x_2178_ = l_Lean_Meta_LazyDiscrTree_pushArgs(v___x_2175_, v___x_2177_, v_e_2169_, v_a_2170_, v_a_2171_, v_a_2172_, v_a_2173_);
return v___x_2178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_rootKey___boxed(lean_object* v_e_2179_, lean_object* v_a_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_, lean_object* v_a_2184_){
_start:
{
lean_object* v_res_2185_; 
v_res_2185_ = l_Lean_Meta_LazyDiscrTree_rootKey(v_e_2179_, v_a_2180_, v_a_2181_, v_a_2182_, v_a_2183_);
lean_dec(v_a_2183_);
lean_dec_ref(v_a_2182_);
lean_dec(v_a_2181_);
lean_dec_ref(v_a_2180_);
return v_res_2185_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_buildPath(lean_object* v_op_2186_, uint8_t v_root_2187_, lean_object* v_todo_2188_, lean_object* v_keys_2189_, lean_object* v_a_2190_, lean_object* v_a_2191_, lean_object* v_a_2192_, lean_object* v_a_2193_){
_start:
{
lean_object* v___x_2195_; lean_object* v___x_2196_; uint8_t v___x_2197_; 
v___x_2195_ = lean_array_get_size(v_todo_2188_);
v___x_2196_ = lean_unsigned_to_nat(0u);
v___x_2197_ = lean_nat_dec_eq(v___x_2195_, v___x_2196_);
if (v___x_2197_ == 0)
{
lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v_e_2201_; lean_object* v_todo_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; 
v___x_2198_ = l_Lean_instInhabitedExpr;
v___x_2199_ = lean_unsigned_to_nat(1u);
v___x_2200_ = lean_nat_sub(v___x_2195_, v___x_2199_);
v_e_2201_ = lean_array_get(v___x_2198_, v_todo_2188_, v___x_2200_);
lean_dec(v___x_2200_);
v_todo_2202_ = lean_array_pop(v_todo_2188_);
v___x_2203_ = lean_box(v_root_2187_);
lean_inc_ref(v_op_2186_);
lean_inc(v_a_2193_);
lean_inc_ref(v_a_2192_);
lean_inc(v_a_2191_);
lean_inc_ref(v_a_2190_);
v___x_2204_ = lean_apply_8(v_op_2186_, v___x_2203_, v_todo_2202_, v_e_2201_, v_a_2190_, v_a_2191_, v_a_2192_, v_a_2193_, lean_box(0));
if (lean_ptr_tag(v___x_2204_) == 0)
{
lean_object* v_a_2205_; lean_object* v_fst_2206_; lean_object* v_snd_2207_; lean_object* v___x_2208_; 
v_a_2205_ = lean_ctor_get(v___x_2204_, 0);
lean_inc(v_a_2205_);
lean_dec_ref_known(v___x_2204_, 1);
v_fst_2206_ = lean_ctor_get(v_a_2205_, 0);
lean_inc(v_fst_2206_);
v_snd_2207_ = lean_ctor_get(v_a_2205_, 1);
lean_inc(v_snd_2207_);
lean_dec(v_a_2205_);
v___x_2208_ = lean_array_push(v_keys_2189_, v_fst_2206_);
v_root_2187_ = v___x_2197_;
v_todo_2188_ = v_snd_2207_;
v_keys_2189_ = v___x_2208_;
goto _start;
}
else
{
lean_object* v_a_2210_; lean_object* v___x_2212_; uint8_t v_isShared_2213_; uint8_t v_isSharedCheck_2217_; 
lean_dec_ref(v_keys_2189_);
lean_dec_ref(v_op_2186_);
v_a_2210_ = lean_ctor_get(v___x_2204_, 0);
v_isSharedCheck_2217_ = !lean_is_exclusive(v___x_2204_);
if (v_isSharedCheck_2217_ == 0)
{
v___x_2212_ = v___x_2204_;
v_isShared_2213_ = v_isSharedCheck_2217_;
goto v_resetjp_2211_;
}
else
{
lean_inc(v_a_2210_);
lean_dec(v___x_2204_);
v___x_2212_ = lean_box(0);
v_isShared_2213_ = v_isSharedCheck_2217_;
goto v_resetjp_2211_;
}
v_resetjp_2211_:
{
lean_object* v___x_2215_; 
if (v_isShared_2213_ == 0)
{
v___x_2215_ = v___x_2212_;
goto v_reusejp_2214_;
}
else
{
lean_object* v_reuseFailAlloc_2216_; 
v_reuseFailAlloc_2216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2216_, 0, v_a_2210_);
v___x_2215_ = v_reuseFailAlloc_2216_;
goto v_reusejp_2214_;
}
v_reusejp_2214_:
{
return v___x_2215_;
}
}
}
}
else
{
lean_object* v___x_2218_; 
lean_dec_ref(v_todo_2188_);
lean_dec_ref(v_op_2186_);
v___x_2218_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2218_, 0, v_keys_2189_);
return v___x_2218_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_buildPath___boxed(lean_object* v_op_2219_, lean_object* v_root_2220_, lean_object* v_todo_2221_, lean_object* v_keys_2222_, lean_object* v_a_2223_, lean_object* v_a_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_){
_start:
{
uint8_t v_root_boxed_2228_; lean_object* v_res_2229_; 
v_root_boxed_2228_ = lean_unbox(v_root_2220_);
v_res_2229_ = l_Lean_Meta_LazyDiscrTree_buildPath(v_op_2219_, v_root_boxed_2228_, v_todo_2221_, v_keys_2222_, v_a_2223_, v_a_2224_, v_a_2225_, v_a_2226_);
lean_dec(v_a_2226_);
lean_dec_ref(v_a_2225_);
lean_dec(v_a_2224_);
lean_dec_ref(v_a_2223_);
return v_res_2229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_patternPath(lean_object* v_e_2231_, lean_object* v_a_2232_, lean_object* v_a_2233_, lean_object* v_a_2234_, lean_object* v_a_2235_){
_start:
{
lean_object* v_op_2237_; lean_object* v___x_2238_; lean_object* v_todo_2239_; uint8_t v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; 
v_op_2237_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_patternPath___closed__0));
v___x_2238_ = lean_unsigned_to_nat(8u);
v_todo_2239_ = lean_mk_empty_array_with_capacity(v___x_2238_);
v___x_2240_ = 1;
lean_inc_ref(v_todo_2239_);
v___x_2241_ = lean_array_push(v_todo_2239_, v_e_2231_);
v___x_2242_ = l_Lean_Meta_LazyDiscrTree_buildPath(v_op_2237_, v___x_2240_, v___x_2241_, v_todo_2239_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_);
return v___x_2242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_patternPath___boxed(lean_object* v_e_2243_, lean_object* v_a_2244_, lean_object* v_a_2245_, lean_object* v_a_2246_, lean_object* v_a_2247_, lean_object* v_a_2248_){
_start:
{
lean_object* v_res_2249_; 
v_res_2249_ = l_Lean_Meta_LazyDiscrTree_patternPath(v_e_2243_, v_a_2244_, v_a_2245_, v_a_2246_, v_a_2247_);
lean_dec(v_a_2247_);
lean_dec_ref(v_a_2246_);
lean_dec(v_a_2245_);
lean_dec_ref(v_a_2244_);
return v_res_2249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_targetPath___lam__0(uint8_t v_root_2250_, lean_object* v_todo_2251_, lean_object* v_e_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_){
_start:
{
uint8_t v___x_2258_; lean_object* v___x_2259_; 
v___x_2258_ = 1;
v___x_2259_ = l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(v_e_2252_, v___x_2258_, v_root_2250_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_);
if (lean_ptr_tag(v___x_2259_) == 0)
{
lean_object* v_a_2260_; lean_object* v___x_2262_; uint8_t v_isShared_2263_; uint8_t v_isSharedCheck_2277_; 
v_a_2260_ = lean_ctor_get(v___x_2259_, 0);
v_isSharedCheck_2277_ = !lean_is_exclusive(v___x_2259_);
if (v_isSharedCheck_2277_ == 0)
{
v___x_2262_ = v___x_2259_;
v_isShared_2263_ = v_isSharedCheck_2277_;
goto v_resetjp_2261_;
}
else
{
lean_inc(v_a_2260_);
lean_dec(v___x_2259_);
v___x_2262_ = lean_box(0);
v_isShared_2263_ = v_isSharedCheck_2277_;
goto v_resetjp_2261_;
}
v_resetjp_2261_:
{
lean_object* v_fst_2264_; lean_object* v_snd_2265_; lean_object* v___x_2267_; uint8_t v_isShared_2268_; uint8_t v_isSharedCheck_2276_; 
v_fst_2264_ = lean_ctor_get(v_a_2260_, 0);
v_snd_2265_ = lean_ctor_get(v_a_2260_, 1);
v_isSharedCheck_2276_ = !lean_is_exclusive(v_a_2260_);
if (v_isSharedCheck_2276_ == 0)
{
v___x_2267_ = v_a_2260_;
v_isShared_2268_ = v_isSharedCheck_2276_;
goto v_resetjp_2266_;
}
else
{
lean_inc(v_snd_2265_);
lean_inc(v_fst_2264_);
lean_dec(v_a_2260_);
v___x_2267_ = lean_box(0);
v_isShared_2268_ = v_isSharedCheck_2276_;
goto v_resetjp_2266_;
}
v_resetjp_2266_:
{
lean_object* v___x_2269_; lean_object* v___x_2271_; 
v___x_2269_ = l_Array_append___redArg(v_todo_2251_, v_snd_2265_);
lean_dec(v_snd_2265_);
if (v_isShared_2268_ == 0)
{
lean_ctor_set(v___x_2267_, 1, v___x_2269_);
v___x_2271_ = v___x_2267_;
goto v_reusejp_2270_;
}
else
{
lean_object* v_reuseFailAlloc_2275_; 
v_reuseFailAlloc_2275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2275_, 0, v_fst_2264_);
lean_ctor_set(v_reuseFailAlloc_2275_, 1, v___x_2269_);
v___x_2271_ = v_reuseFailAlloc_2275_;
goto v_reusejp_2270_;
}
v_reusejp_2270_:
{
lean_object* v___x_2273_; 
if (v_isShared_2263_ == 0)
{
lean_ctor_set(v___x_2262_, 0, v___x_2271_);
v___x_2273_ = v___x_2262_;
goto v_reusejp_2272_;
}
else
{
lean_object* v_reuseFailAlloc_2274_; 
v_reuseFailAlloc_2274_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2274_, 0, v___x_2271_);
v___x_2273_ = v_reuseFailAlloc_2274_;
goto v_reusejp_2272_;
}
v_reusejp_2272_:
{
return v___x_2273_;
}
}
}
}
}
else
{
lean_dec_ref(v_todo_2251_);
return v___x_2259_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_targetPath___lam__0___boxed(lean_object* v_root_2278_, lean_object* v_todo_2279_, lean_object* v_e_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_){
_start:
{
uint8_t v_root_boxed_2286_; lean_object* v_res_2287_; 
v_root_boxed_2286_ = lean_unbox(v_root_2278_);
v_res_2287_ = l_Lean_Meta_LazyDiscrTree_targetPath___lam__0(v_root_boxed_2286_, v_todo_2279_, v_e_2280_, v___y_2281_, v___y_2282_, v___y_2283_, v___y_2284_);
lean_dec(v___y_2284_);
lean_dec_ref(v___y_2283_);
lean_dec(v___y_2282_);
lean_dec_ref(v___y_2281_);
return v_res_2287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_targetPath(lean_object* v_e_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_){
_start:
{
lean_object* v_op_2295_; lean_object* v___x_2296_; lean_object* v_todo_2297_; uint8_t v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; 
v_op_2295_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_targetPath___closed__0));
v___x_2296_ = lean_unsigned_to_nat(8u);
v_todo_2297_ = lean_mk_empty_array_with_capacity(v___x_2296_);
v___x_2298_ = 1;
lean_inc_ref(v_todo_2297_);
v___x_2299_ = lean_array_push(v_todo_2297_, v_e_2289_);
v___x_2300_ = l_Lean_Meta_LazyDiscrTree_buildPath(v_op_2295_, v___x_2298_, v___x_2299_, v_todo_2297_, v_a_2290_, v_a_2291_, v_a_2292_, v_a_2293_);
return v___x_2300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_targetPath___boxed(lean_object* v_e_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_){
_start:
{
lean_object* v_res_2307_; 
v_res_2307_ = l_Lean_Meta_LazyDiscrTree_targetPath(v_e_2301_, v_a_2302_, v_a_2303_, v_a_2304_, v_a_2305_);
lean_dec(v_a_2305_);
lean_dec_ref(v_a_2304_);
lean_dec(v_a_2303_);
lean_dec_ref(v_a_2302_);
return v_res_2307_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0(lean_object* v_tries_2308_, lean_object* v_m_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_){
_start:
{
lean_object* v___x_2315_; lean_object* v___x_2316_; 
v___x_2315_ = lean_st_mk_ref(v_tries_2308_);
lean_inc(v___x_2315_);
v___x_2316_ = lean_apply_6(v_m_2309_, v___x_2315_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_, lean_box(0));
if (lean_ptr_tag(v___x_2316_) == 0)
{
lean_object* v_a_2317_; lean_object* v___x_2319_; uint8_t v_isShared_2320_; uint8_t v_isSharedCheck_2326_; 
v_a_2317_ = lean_ctor_get(v___x_2316_, 0);
v_isSharedCheck_2326_ = !lean_is_exclusive(v___x_2316_);
if (v_isSharedCheck_2326_ == 0)
{
v___x_2319_ = v___x_2316_;
v_isShared_2320_ = v_isSharedCheck_2326_;
goto v_resetjp_2318_;
}
else
{
lean_inc(v_a_2317_);
lean_dec(v___x_2316_);
v___x_2319_ = lean_box(0);
v_isShared_2320_ = v_isSharedCheck_2326_;
goto v_resetjp_2318_;
}
v_resetjp_2318_:
{
lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2324_; 
v___x_2321_ = lean_st_ref_get(v___x_2315_);
lean_dec(v___x_2315_);
v___x_2322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2322_, 0, v_a_2317_);
lean_ctor_set(v___x_2322_, 1, v___x_2321_);
if (v_isShared_2320_ == 0)
{
lean_ctor_set(v___x_2319_, 0, v___x_2322_);
v___x_2324_ = v___x_2319_;
goto v_reusejp_2323_;
}
else
{
lean_object* v_reuseFailAlloc_2325_; 
v_reuseFailAlloc_2325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2325_, 0, v___x_2322_);
v___x_2324_ = v_reuseFailAlloc_2325_;
goto v_reusejp_2323_;
}
v_reusejp_2323_:
{
return v___x_2324_;
}
}
}
else
{
lean_object* v_a_2327_; lean_object* v___x_2329_; uint8_t v_isShared_2330_; uint8_t v_isSharedCheck_2334_; 
lean_dec(v___x_2315_);
v_a_2327_ = lean_ctor_get(v___x_2316_, 0);
v_isSharedCheck_2334_ = !lean_is_exclusive(v___x_2316_);
if (v_isSharedCheck_2334_ == 0)
{
v___x_2329_ = v___x_2316_;
v_isShared_2330_ = v_isSharedCheck_2334_;
goto v_resetjp_2328_;
}
else
{
lean_inc(v_a_2327_);
lean_dec(v___x_2316_);
v___x_2329_ = lean_box(0);
v_isShared_2330_ = v_isSharedCheck_2334_;
goto v_resetjp_2328_;
}
v_resetjp_2328_:
{
lean_object* v___x_2332_; 
if (v_isShared_2330_ == 0)
{
v___x_2332_ = v___x_2329_;
goto v_reusejp_2331_;
}
else
{
lean_object* v_reuseFailAlloc_2333_; 
v_reuseFailAlloc_2333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2333_, 0, v_a_2327_);
v___x_2332_ = v_reuseFailAlloc_2333_;
goto v_reusejp_2331_;
}
v_reusejp_2331_:
{
return v___x_2332_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0___boxed(lean_object* v_tries_2335_, lean_object* v_m_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_){
_start:
{
lean_object* v_res_2342_; 
v_res_2342_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0(v_tries_2335_, v_m_2336_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_);
return v_res_2342_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___redArg(lean_object* v_d_2343_, lean_object* v_m_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_){
_start:
{
lean_object* v_tries_2350_; lean_object* v_roots_2351_; lean_object* v___x_2353_; uint8_t v_isShared_2354_; uint8_t v_isSharedCheck_2404_; 
v_tries_2350_ = lean_ctor_get(v_d_2343_, 0);
v_roots_2351_ = lean_ctor_get(v_d_2343_, 1);
v_isSharedCheck_2404_ = !lean_is_exclusive(v_d_2343_);
if (v_isSharedCheck_2404_ == 0)
{
v___x_2353_ = v_d_2343_;
v_isShared_2354_ = v_isSharedCheck_2404_;
goto v_resetjp_2352_;
}
else
{
lean_inc(v_roots_2351_);
lean_inc(v_tries_2350_);
lean_dec(v_d_2343_);
v___x_2353_ = lean_box(0);
v_isShared_2354_ = v_isSharedCheck_2404_;
goto v_resetjp_2352_;
}
v_resetjp_2352_:
{
lean_object* v___y_2356_; lean_object* v___x_2385_; uint8_t v_transparency_2386_; uint8_t v___x_2387_; uint8_t v___x_2388_; 
v___x_2385_ = l_Lean_Meta_Context_config(v_a_2345_);
v_transparency_2386_ = lean_ctor_get_uint8(v___x_2385_, 9);
lean_dec_ref(v___x_2385_);
v___x_2387_ = 2;
v___x_2388_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2386_, v___x_2387_);
if (v___x_2388_ == 0)
{
lean_object* v_keyedConfig_2389_; uint8_t v_trackZetaDelta_2390_; lean_object* v_zetaDeltaSet_2391_; lean_object* v_lctx_2392_; lean_object* v_localInstances_2393_; lean_object* v_defEqCtx_x3f_2394_; lean_object* v_synthPendingDepth_2395_; lean_object* v_customCanUnfoldPredicate_x3f_2396_; uint8_t v_univApprox_2397_; uint8_t v_inTypeClassResolution_2398_; uint8_t v_cacheInferType_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; 
v_keyedConfig_2389_ = lean_ctor_get(v_a_2345_, 0);
v_trackZetaDelta_2390_ = lean_ctor_get_uint8(v_a_2345_, sizeof(void*)*7);
v_zetaDeltaSet_2391_ = lean_ctor_get(v_a_2345_, 1);
v_lctx_2392_ = lean_ctor_get(v_a_2345_, 2);
v_localInstances_2393_ = lean_ctor_get(v_a_2345_, 3);
v_defEqCtx_x3f_2394_ = lean_ctor_get(v_a_2345_, 4);
v_synthPendingDepth_2395_ = lean_ctor_get(v_a_2345_, 5);
v_customCanUnfoldPredicate_x3f_2396_ = lean_ctor_get(v_a_2345_, 6);
v_univApprox_2397_ = lean_ctor_get_uint8(v_a_2345_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2398_ = lean_ctor_get_uint8(v_a_2345_, sizeof(void*)*7 + 2);
v_cacheInferType_2399_ = lean_ctor_get_uint8(v_a_2345_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2389_);
v___x_2400_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2387_, v_keyedConfig_2389_);
lean_inc(v_customCanUnfoldPredicate_x3f_2396_);
lean_inc(v_synthPendingDepth_2395_);
lean_inc(v_defEqCtx_x3f_2394_);
lean_inc_ref(v_localInstances_2393_);
lean_inc_ref(v_lctx_2392_);
lean_inc(v_zetaDeltaSet_2391_);
v___x_2401_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2401_, 0, v___x_2400_);
lean_ctor_set(v___x_2401_, 1, v_zetaDeltaSet_2391_);
lean_ctor_set(v___x_2401_, 2, v_lctx_2392_);
lean_ctor_set(v___x_2401_, 3, v_localInstances_2393_);
lean_ctor_set(v___x_2401_, 4, v_defEqCtx_x3f_2394_);
lean_ctor_set(v___x_2401_, 5, v_synthPendingDepth_2395_);
lean_ctor_set(v___x_2401_, 6, v_customCanUnfoldPredicate_x3f_2396_);
lean_ctor_set_uint8(v___x_2401_, sizeof(void*)*7, v_trackZetaDelta_2390_);
lean_ctor_set_uint8(v___x_2401_, sizeof(void*)*7 + 1, v_univApprox_2397_);
lean_ctor_set_uint8(v___x_2401_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2398_);
lean_ctor_set_uint8(v___x_2401_, sizeof(void*)*7 + 3, v_cacheInferType_2399_);
lean_inc(v_a_2348_);
lean_inc_ref(v_a_2347_);
lean_inc(v_a_2346_);
v___x_2402_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0(v_tries_2350_, v_m_2344_, v___x_2401_, v_a_2346_, v_a_2347_, v_a_2348_);
v___y_2356_ = v___x_2402_;
goto v___jp_2355_;
}
else
{
lean_object* v___x_2403_; 
lean_inc(v_a_2348_);
lean_inc_ref(v_a_2347_);
lean_inc(v_a_2346_);
lean_inc_ref(v_a_2345_);
v___x_2403_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg___lam__0(v_tries_2350_, v_m_2344_, v_a_2345_, v_a_2346_, v_a_2347_, v_a_2348_);
v___y_2356_ = v___x_2403_;
goto v___jp_2355_;
}
v___jp_2355_:
{
if (lean_ptr_tag(v___y_2356_) == 0)
{
lean_object* v_a_2357_; lean_object* v___x_2359_; uint8_t v_isShared_2360_; uint8_t v_isSharedCheck_2376_; 
v_a_2357_ = lean_ctor_get(v___y_2356_, 0);
v_isSharedCheck_2376_ = !lean_is_exclusive(v___y_2356_);
if (v_isSharedCheck_2376_ == 0)
{
v___x_2359_ = v___y_2356_;
v_isShared_2360_ = v_isSharedCheck_2376_;
goto v_resetjp_2358_;
}
else
{
lean_inc(v_a_2357_);
lean_dec(v___y_2356_);
v___x_2359_ = lean_box(0);
v_isShared_2360_ = v_isSharedCheck_2376_;
goto v_resetjp_2358_;
}
v_resetjp_2358_:
{
lean_object* v_fst_2361_; lean_object* v_snd_2362_; lean_object* v___x_2364_; uint8_t v_isShared_2365_; uint8_t v_isSharedCheck_2375_; 
v_fst_2361_ = lean_ctor_get(v_a_2357_, 0);
v_snd_2362_ = lean_ctor_get(v_a_2357_, 1);
v_isSharedCheck_2375_ = !lean_is_exclusive(v_a_2357_);
if (v_isSharedCheck_2375_ == 0)
{
v___x_2364_ = v_a_2357_;
v_isShared_2365_ = v_isSharedCheck_2375_;
goto v_resetjp_2363_;
}
else
{
lean_inc(v_snd_2362_);
lean_inc(v_fst_2361_);
lean_dec(v_a_2357_);
v___x_2364_ = lean_box(0);
v_isShared_2365_ = v_isSharedCheck_2375_;
goto v_resetjp_2363_;
}
v_resetjp_2363_:
{
lean_object* v___x_2367_; 
if (v_isShared_2354_ == 0)
{
lean_ctor_set(v___x_2353_, 0, v_snd_2362_);
v___x_2367_ = v___x_2353_;
goto v_reusejp_2366_;
}
else
{
lean_object* v_reuseFailAlloc_2374_; 
v_reuseFailAlloc_2374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2374_, 0, v_snd_2362_);
lean_ctor_set(v_reuseFailAlloc_2374_, 1, v_roots_2351_);
v___x_2367_ = v_reuseFailAlloc_2374_;
goto v_reusejp_2366_;
}
v_reusejp_2366_:
{
lean_object* v___x_2369_; 
if (v_isShared_2365_ == 0)
{
lean_ctor_set(v___x_2364_, 1, v___x_2367_);
v___x_2369_ = v___x_2364_;
goto v_reusejp_2368_;
}
else
{
lean_object* v_reuseFailAlloc_2373_; 
v_reuseFailAlloc_2373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2373_, 0, v_fst_2361_);
lean_ctor_set(v_reuseFailAlloc_2373_, 1, v___x_2367_);
v___x_2369_ = v_reuseFailAlloc_2373_;
goto v_reusejp_2368_;
}
v_reusejp_2368_:
{
lean_object* v___x_2371_; 
if (v_isShared_2360_ == 0)
{
lean_ctor_set(v___x_2359_, 0, v___x_2369_);
v___x_2371_ = v___x_2359_;
goto v_reusejp_2370_;
}
else
{
lean_object* v_reuseFailAlloc_2372_; 
v_reuseFailAlloc_2372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2372_, 0, v___x_2369_);
v___x_2371_ = v_reuseFailAlloc_2372_;
goto v_reusejp_2370_;
}
v_reusejp_2370_:
{
return v___x_2371_;
}
}
}
}
}
}
else
{
lean_object* v_a_2377_; lean_object* v___x_2379_; uint8_t v_isShared_2380_; uint8_t v_isSharedCheck_2384_; 
lean_del_object(v___x_2353_);
lean_dec_ref(v_roots_2351_);
v_a_2377_ = lean_ctor_get(v___y_2356_, 0);
v_isSharedCheck_2384_ = !lean_is_exclusive(v___y_2356_);
if (v_isSharedCheck_2384_ == 0)
{
v___x_2379_ = v___y_2356_;
v_isShared_2380_ = v_isSharedCheck_2384_;
goto v_resetjp_2378_;
}
else
{
lean_inc(v_a_2377_);
lean_dec(v___y_2356_);
v___x_2379_ = lean_box(0);
v_isShared_2380_ = v_isSharedCheck_2384_;
goto v_resetjp_2378_;
}
v_resetjp_2378_:
{
lean_object* v___x_2382_; 
if (v_isShared_2380_ == 0)
{
v___x_2382_ = v___x_2379_;
goto v_reusejp_2381_;
}
else
{
lean_object* v_reuseFailAlloc_2383_; 
v_reuseFailAlloc_2383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2383_, 0, v_a_2377_);
v___x_2382_ = v_reuseFailAlloc_2383_;
goto v_reusejp_2381_;
}
v_reusejp_2381_:
{
return v___x_2382_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___redArg___boxed(lean_object* v_d_2405_, lean_object* v_m_2406_, lean_object* v_a_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_, lean_object* v_a_2411_){
_start:
{
lean_object* v_res_2412_; 
v_res_2412_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_d_2405_, v_m_2406_, v_a_2407_, v_a_2408_, v_a_2409_, v_a_2410_);
lean_dec(v_a_2410_);
lean_dec_ref(v_a_2409_);
lean_dec(v_a_2408_);
lean_dec_ref(v_a_2407_);
return v_res_2412_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch(lean_object* v_00_u03b1_2413_, lean_object* v_00_u03b2_2414_, lean_object* v_d_2415_, lean_object* v_m_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_, lean_object* v_a_2419_, lean_object* v_a_2420_){
_start:
{
lean_object* v___x_2422_; 
v___x_2422_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_d_2415_, v_m_2416_, v_a_2417_, v_a_2418_, v_a_2419_, v_a_2420_);
return v___x_2422_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_runMatch___boxed(lean_object* v_00_u03b1_2423_, lean_object* v_00_u03b2_2424_, lean_object* v_d_2425_, lean_object* v_m_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_, lean_object* v_a_2431_){
_start:
{
lean_object* v_res_2432_; 
v_res_2432_ = l_Lean_Meta_LazyDiscrTree_runMatch(v_00_u03b1_2423_, v_00_u03b2_2424_, v_d_2425_, v_m_2426_, v_a_2427_, v_a_2428_, v_a_2429_, v_a_2430_);
lean_dec(v_a_2430_);
lean_dec_ref(v_a_2429_);
lean_dec(v_a_2428_);
lean_dec_ref(v_a_2427_);
return v_res_2432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_setTrie___redArg(lean_object* v_i_2433_, lean_object* v_v_2434_, lean_object* v_a_2435_){
_start:
{
lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; 
v___x_2437_ = lean_st_ref_take(v_a_2435_);
v___x_2438_ = lean_box(0);
v___x_2439_ = lean_array_set(v___x_2437_, v_i_2433_, v_v_2434_);
v___x_2440_ = lean_st_ref_put(v_a_2435_, v___x_2439_);
v___x_2441_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2441_, 0, v___x_2438_);
return v___x_2441_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_setTrie___redArg___boxed(lean_object* v_i_2442_, lean_object* v_v_2443_, lean_object* v_a_2444_, lean_object* v_a_2445_){
_start:
{
lean_object* v_res_2446_; 
v_res_2446_ = l_Lean_Meta_LazyDiscrTree_setTrie___redArg(v_i_2442_, v_v_2443_, v_a_2444_);
lean_dec(v_a_2444_);
lean_dec(v_i_2442_);
return v_res_2446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_setTrie(lean_object* v_00_u03b1_2447_, lean_object* v_i_2448_, lean_object* v_v_2449_, lean_object* v_a_2450_, lean_object* v_a_2451_, lean_object* v_a_2452_, lean_object* v_a_2453_, lean_object* v_a_2454_){
_start:
{
lean_object* v___x_2456_; 
v___x_2456_ = l_Lean_Meta_LazyDiscrTree_setTrie___redArg(v_i_2448_, v_v_2449_, v_a_2450_);
return v___x_2456_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_setTrie___boxed(lean_object* v_00_u03b1_2457_, lean_object* v_i_2458_, lean_object* v_v_2459_, lean_object* v_a_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_, lean_object* v_a_2463_, lean_object* v_a_2464_, lean_object* v_a_2465_){
_start:
{
lean_object* v_res_2466_; 
v_res_2466_ = l_Lean_Meta_LazyDiscrTree_setTrie(v_00_u03b1_2457_, v_i_2458_, v_v_2459_, v_a_2460_, v_a_2461_, v_a_2462_, v_a_2463_, v_a_2464_);
lean_dec(v_a_2464_);
lean_dec_ref(v_a_2463_);
lean_dec(v_a_2462_);
lean_dec_ref(v_a_2461_);
lean_dec(v_a_2460_);
lean_dec(v_i_2458_);
return v_res_2466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___redArg___lam__0(lean_object* v_e_2467_, lean_object* v_a_2468_){
_start:
{
lean_object* v_sz_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; 
v_sz_2469_ = lean_array_get_size(v_a_2468_);
v___x_2470_ = lean_unsigned_to_nat(0u);
v___x_2471_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_2472_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_2473_ = lean_unsigned_to_nat(1u);
v___x_2474_ = lean_mk_empty_array_with_capacity(v___x_2473_);
v___x_2475_ = lean_array_push(v___x_2474_, v_e_2467_);
v___x_2476_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2476_, 0, v___x_2471_);
lean_ctor_set(v___x_2476_, 1, v___x_2470_);
lean_ctor_set(v___x_2476_, 2, v___x_2472_);
lean_ctor_set(v___x_2476_, 3, v___x_2475_);
v___x_2477_ = lean_array_push(v_a_2468_, v___x_2476_);
v___x_2478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2478_, 0, v_sz_2469_);
lean_ctor_set(v___x_2478_, 1, v___x_2477_);
return v___x_2478_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___redArg(lean_object* v_inst_2479_, lean_object* v_e_2480_){
_start:
{
lean_object* v_modifyGet_2481_; lean_object* v___f_2482_; lean_object* v___x_2483_; 
v_modifyGet_2481_ = lean_ctor_get(v_inst_2479_, 2);
lean_inc(v_modifyGet_2481_);
lean_dec_ref(v_inst_2479_);
v___f_2482_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_newTrie___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2482_, 0, v_e_2480_);
v___x_2483_ = lean_apply_2(v_modifyGet_2481_, lean_box(0), v___f_2482_);
return v___x_2483_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie(lean_object* v_m_2484_, lean_object* v_00_u03b1_2485_, lean_object* v_inst_2486_, lean_object* v_inst_2487_, lean_object* v_e_2488_){
_start:
{
lean_object* v___x_2489_; 
v___x_2489_ = l_Lean_Meta_LazyDiscrTree_newTrie___redArg(v_inst_2487_, v_e_2488_);
return v___x_2489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___boxed(lean_object* v_m_2490_, lean_object* v_00_u03b1_2491_, lean_object* v_inst_2492_, lean_object* v_inst_2493_, lean_object* v_e_2494_){
_start:
{
lean_object* v_res_2495_; 
v_res_2495_ = l_Lean_Meta_LazyDiscrTree_newTrie(v_m_2490_, v_00_u03b1_2491_, v_inst_2492_, v_inst_2493_, v_e_2494_);
lean_dec_ref(v_inst_2492_);
return v_res_2495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(lean_object* v_i_2496_, lean_object* v_e_2497_, lean_object* v_a_2498_){
_start:
{
lean_object* v___x_2500_; lean_object* v_fst_2502_; lean_object* v_snd_2503_; lean_object* v___x_2506_; lean_object* v___x_2507_; uint8_t v___x_2508_; 
v___x_2500_ = lean_st_ref_take(v_a_2498_);
v___x_2506_ = lean_box(0);
v___x_2507_ = lean_array_get_size(v___x_2500_);
v___x_2508_ = lean_nat_dec_lt(v_i_2496_, v___x_2507_);
if (v___x_2508_ == 0)
{
lean_dec_ref(v_e_2497_);
v_fst_2502_ = v___x_2506_;
v_snd_2503_ = v___x_2500_;
goto v___jp_2501_;
}
else
{
lean_object* v_xs_2509_; lean_object* v_v_2510_; lean_object* v_xs_x27_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; 
v_xs_2509_ = lean_ensure_exclusive_array(v___x_2500_);
v_v_2510_ = lean_array_fget_borrowed(v_xs_2509_, v_i_2496_);
v_xs_x27_2511_ = lean_array_fset_exclusive_no_dec(v_xs_2509_, v_i_2496_, v___x_2506_);
v___x_2512_ = l_Lean_Meta_LazyDiscrTree_Trie_pushPending___redArg(v_v_2510_, v_e_2497_);
v___x_2513_ = lean_array_fset(v_xs_x27_2511_, v_i_2496_, v___x_2512_);
v_fst_2502_ = v___x_2506_;
v_snd_2503_ = v___x_2513_;
goto v___jp_2501_;
}
v___jp_2501_:
{
lean_object* v___x_2504_; lean_object* v___x_2505_; 
v___x_2504_ = lean_st_ref_put(v_a_2498_, v_snd_2503_);
v___x_2505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2505_, 0, v_fst_2502_);
return v___x_2505_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg___boxed(lean_object* v_i_2514_, lean_object* v_e_2515_, lean_object* v_a_2516_, lean_object* v_a_2517_){
_start:
{
lean_object* v_res_2518_; 
v_res_2518_ = l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(v_i_2514_, v_e_2515_, v_a_2516_);
lean_dec(v_a_2516_);
lean_dec(v_i_2514_);
return v_res_2518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie(lean_object* v_00_u03b1_2519_, lean_object* v_i_2520_, lean_object* v_e_2521_, lean_object* v_a_2522_, lean_object* v_a_2523_, lean_object* v_a_2524_, lean_object* v_a_2525_, lean_object* v_a_2526_){
_start:
{
lean_object* v___x_2528_; 
v___x_2528_ = l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(v_i_2520_, v_e_2521_, v_a_2522_);
return v___x_2528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___boxed(lean_object* v_00_u03b1_2529_, lean_object* v_i_2530_, lean_object* v_e_2531_, lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_){
_start:
{
lean_object* v_res_2538_; 
v_res_2538_ = l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie(v_00_u03b1_2529_, v_i_2530_, v_e_2531_, v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_, v_a_2536_);
lean_dec(v_a_2536_);
lean_dec_ref(v_a_2535_);
lean_dec(v_a_2534_);
lean_dec_ref(v_a_2533_);
lean_dec(v_a_2532_);
lean_dec(v_i_2530_);
return v_res_2538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___lam__0(lean_object* v_x_2539_, lean_object* v___y_2540_, lean_object* v___y_2541_, lean_object* v___y_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_){
_start:
{
lean_object* v___x_2546_; 
lean_inc(v___y_2540_);
v___x_2546_ = lean_apply_6(v_x_2539_, v___y_2540_, v___y_2541_, v___y_2542_, v___y_2543_, v___y_2544_, lean_box(0));
return v___x_2546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___lam__0___boxed(lean_object* v_x_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_){
_start:
{
lean_object* v_res_2554_; 
v_res_2554_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___lam__0(v_x_2547_, v___y_2548_, v___y_2549_, v___y_2550_, v___y_2551_, v___y_2552_);
lean_dec(v___y_2548_);
return v_res_2554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg(lean_object* v_lctx_2555_, lean_object* v_localInsts_2556_, lean_object* v_x_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_){
_start:
{
lean_object* v___f_2564_; lean_object* v___x_2565_; 
lean_inc(v___y_2558_);
v___f_2564_ = lean_alloc_closure((void*)(l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2564_, 0, v_x_2557_);
lean_closure_set(v___f_2564_, 1, v___y_2558_);
v___x_2565_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_2555_, v_localInsts_2556_, v___f_2564_, v___y_2559_, v___y_2560_, v___y_2561_, v___y_2562_);
if (lean_ptr_tag(v___x_2565_) == 0)
{
return v___x_2565_;
}
else
{
lean_object* v_a_2566_; lean_object* v___x_2568_; uint8_t v_isShared_2569_; uint8_t v_isSharedCheck_2573_; 
v_a_2566_ = lean_ctor_get(v___x_2565_, 0);
v_isSharedCheck_2573_ = !lean_is_exclusive(v___x_2565_);
if (v_isSharedCheck_2573_ == 0)
{
v___x_2568_ = v___x_2565_;
v_isShared_2569_ = v_isSharedCheck_2573_;
goto v_resetjp_2567_;
}
else
{
lean_inc(v_a_2566_);
lean_dec(v___x_2565_);
v___x_2568_ = lean_box(0);
v_isShared_2569_ = v_isSharedCheck_2573_;
goto v_resetjp_2567_;
}
v_resetjp_2567_:
{
lean_object* v___x_2571_; 
if (v_isShared_2569_ == 0)
{
v___x_2571_ = v___x_2568_;
goto v_reusejp_2570_;
}
else
{
lean_object* v_reuseFailAlloc_2572_; 
v_reuseFailAlloc_2572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2572_, 0, v_a_2566_);
v___x_2571_ = v_reuseFailAlloc_2572_;
goto v_reusejp_2570_;
}
v_reusejp_2570_:
{
return v___x_2571_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg___boxed(lean_object* v_lctx_2574_, lean_object* v_localInsts_2575_, lean_object* v_x_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_, lean_object* v___y_2581_, lean_object* v___y_2582_){
_start:
{
lean_object* v_res_2583_; 
v_res_2583_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg(v_lctx_2574_, v_localInsts_2575_, v_x_2576_, v___y_2577_, v___y_2578_, v___y_2579_, v___y_2580_, v___y_2581_);
lean_dec(v___y_2581_);
lean_dec_ref(v___y_2580_);
lean_dec(v___y_2579_);
lean_dec_ref(v___y_2578_);
lean_dec(v___y_2577_);
return v_res_2583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0(lean_object* v_00_u03b1_2584_, lean_object* v_00_u03b1_2585_, lean_object* v_lctx_2586_, lean_object* v_localInsts_2587_, lean_object* v_x_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_){
_start:
{
lean_object* v___x_2595_; 
v___x_2595_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg(v_lctx_2586_, v_localInsts_2587_, v_x_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_, v___y_2593_);
return v___x_2595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___boxed(lean_object* v_00_u03b1_2596_, lean_object* v_00_u03b1_2597_, lean_object* v_lctx_2598_, lean_object* v_localInsts_2599_, lean_object* v_x_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_, lean_object* v___y_2606_){
_start:
{
lean_object* v_res_2607_; 
v_res_2607_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0(v_00_u03b1_2596_, v_00_u03b1_2597_, v_lctx_2598_, v_localInsts_2599_, v_x_2600_, v___y_2601_, v___y_2602_, v___y_2603_, v___y_2604_, v___y_2605_);
lean_dec(v___y_2605_);
lean_dec_ref(v___y_2604_);
lean_dec(v___y_2603_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
return v_res_2607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(lean_object* v_e_2608_, lean_object* v___y_2609_){
_start:
{
lean_object* v___x_2611_; lean_object* v_sz_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; 
v___x_2611_ = lean_st_ref_take(v___y_2609_);
v_sz_2612_ = lean_array_get_size(v___x_2611_);
v___x_2613_ = lean_unsigned_to_nat(0u);
v___x_2614_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_2615_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_2616_ = lean_unsigned_to_nat(1u);
v___x_2617_ = lean_mk_empty_array_with_capacity(v___x_2616_);
v___x_2618_ = lean_array_push(v___x_2617_, v_e_2608_);
v___x_2619_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2619_, 0, v___x_2614_);
lean_ctor_set(v___x_2619_, 1, v___x_2613_);
lean_ctor_set(v___x_2619_, 2, v___x_2615_);
lean_ctor_set(v___x_2619_, 3, v___x_2618_);
v___x_2620_ = lean_array_push(v___x_2611_, v___x_2619_);
v___x_2621_ = lean_st_ref_put(v___y_2609_, v___x_2620_);
v___x_2622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2622_, 0, v_sz_2612_);
return v___x_2622_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg___boxed(lean_object* v_e_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_){
_start:
{
lean_object* v_res_2626_; 
v_res_2626_ = l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(v_e_2623_, v___y_2624_);
lean_dec(v___y_2624_);
return v_res_2626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2(lean_object* v_00_u03b1_2627_, lean_object* v_e_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_){
_start:
{
lean_object* v___x_2635_; 
v___x_2635_ = l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(v_e_2628_, v___y_2629_);
return v___x_2635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___boxed(lean_object* v_00_u03b1_2636_, lean_object* v_e_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_, lean_object* v___y_2643_){
_start:
{
lean_object* v_res_2644_; 
v_res_2644_ = l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2(v_00_u03b1_2636_, v_e_2637_, v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_);
lean_dec(v___y_2642_);
lean_dec_ref(v___y_2641_);
lean_dec(v___y_2640_);
lean_dec_ref(v___y_2639_);
lean_dec(v___y_2638_);
return v_res_2644_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___lam__0(uint8_t v___x_2645_, lean_object* v_todo_2646_, lean_object* v_e_2647_, lean_object* v___y_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_){
_start:
{
lean_object* v___x_2654_; 
v___x_2654_ = l_Lean_Meta_LazyDiscrTree_pushArgs(v___x_2645_, v_todo_2646_, v_e_2647_, v___y_2649_, v___y_2650_, v___y_2651_, v___y_2652_);
return v___x_2654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___lam__0___boxed(lean_object* v___x_2655_, lean_object* v_todo_2656_, lean_object* v_e_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_){
_start:
{
uint8_t v___x_2843__boxed_2664_; lean_object* v_res_2665_; 
v___x_2843__boxed_2664_ = lean_unbox(v___x_2655_);
v_res_2665_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___lam__0(v___x_2843__boxed_2664_, v_todo_2656_, v_e_2657_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_, v___y_2662_);
lean_dec(v___y_2662_);
lean_dec_ref(v___y_2661_);
lean_dec(v___y_2660_);
lean_dec_ref(v___y_2659_);
lean_dec(v___y_2658_);
return v_res_2665_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6___redArg(lean_object* v_a_2666_, lean_object* v_b_2667_, lean_object* v_x_2668_){
_start:
{
if (!lean_is_scalar(v_x_2668_))
{
lean_object* v_key_2669_; lean_object* v_value_2670_; lean_object* v_tail_2671_; lean_object* v___x_2673_; uint8_t v_isShared_2674_; uint8_t v_isSharedCheck_2683_; 
v_key_2669_ = lean_ctor_get(v_x_2668_, 0);
v_value_2670_ = lean_ctor_get(v_x_2668_, 1);
v_tail_2671_ = lean_ctor_get(v_x_2668_, 2);
v_isSharedCheck_2683_ = !lean_is_exclusive(v_x_2668_);
if (v_isSharedCheck_2683_ == 0)
{
v___x_2673_ = v_x_2668_;
v_isShared_2674_ = v_isSharedCheck_2683_;
goto v_resetjp_2672_;
}
else
{
lean_inc(v_tail_2671_);
lean_inc(v_value_2670_);
lean_inc(v_key_2669_);
lean_dec(v_x_2668_);
v___x_2673_ = lean_box(0);
v_isShared_2674_ = v_isSharedCheck_2683_;
goto v_resetjp_2672_;
}
v_resetjp_2672_:
{
uint8_t v___x_2675_; 
v___x_2675_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_key_2669_, v_a_2666_);
if (v___x_2675_ == 0)
{
lean_object* v___x_2676_; lean_object* v___x_2678_; 
v___x_2676_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6___redArg(v_a_2666_, v_b_2667_, v_tail_2671_);
if (v_isShared_2674_ == 0)
{
lean_ctor_set(v___x_2673_, 2, v___x_2676_);
v___x_2678_ = v___x_2673_;
goto v_reusejp_2677_;
}
else
{
lean_object* v_reuseFailAlloc_2679_; 
v_reuseFailAlloc_2679_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2679_, 0, v_key_2669_);
lean_ctor_set(v_reuseFailAlloc_2679_, 1, v_value_2670_);
lean_ctor_set(v_reuseFailAlloc_2679_, 2, v___x_2676_);
v___x_2678_ = v_reuseFailAlloc_2679_;
goto v_reusejp_2677_;
}
v_reusejp_2677_:
{
return v___x_2678_;
}
}
else
{
lean_object* v___x_2681_; 
lean_dec(v_value_2670_);
lean_dec(v_key_2669_);
if (v_isShared_2674_ == 0)
{
lean_ctor_set(v___x_2673_, 1, v_b_2667_);
lean_ctor_set(v___x_2673_, 0, v_a_2666_);
v___x_2681_ = v___x_2673_;
goto v_reusejp_2680_;
}
else
{
lean_object* v_reuseFailAlloc_2682_; 
v_reuseFailAlloc_2682_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2682_, 0, v_a_2666_);
lean_ctor_set(v_reuseFailAlloc_2682_, 1, v_b_2667_);
lean_ctor_set(v_reuseFailAlloc_2682_, 2, v_tail_2671_);
v___x_2681_ = v_reuseFailAlloc_2682_;
goto v_reusejp_2680_;
}
v_reusejp_2680_:
{
return v___x_2681_;
}
}
}
}
else
{
lean_dec(v_b_2667_);
lean_dec(v_a_2666_);
return v_x_2668_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg(lean_object* v_a_2684_, lean_object* v_x_2685_){
_start:
{
if (!lean_is_scalar(v_x_2685_))
{
lean_object* v_key_2687_; lean_object* v_tail_2688_; uint8_t v___x_2689_; 
v_key_2687_ = lean_ctor_get(v_x_2685_, 0);
v_tail_2688_ = lean_ctor_get(v_x_2685_, 2);
v___x_2689_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_key_2687_, v_a_2684_);
if (v___x_2689_ == 0)
{
v_x_2685_ = v_tail_2688_;
goto _start;
}
else
{
return v___x_2689_;
}
}
else
{
uint8_t v___x_2686_; 
v___x_2686_ = 0;
return v___x_2686_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg___boxed(lean_object* v_a_2691_, lean_object* v_x_2692_){
_start:
{
uint8_t v_res_2693_; lean_object* v_r_2694_; 
v_res_2693_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg(v_a_2691_, v_x_2692_);
lean_dec(v_x_2692_);
lean_dec(v_a_2691_);
v_r_2694_ = lean_box(v_res_2693_);
return v_r_2694_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6_spec__7___redArg(lean_object* v_x_2695_, lean_object* v_x_2696_){
_start:
{
if (!lean_is_scalar(v_x_2696_))
{
lean_object* v_key_2697_; lean_object* v_value_2698_; lean_object* v_tail_2699_; lean_object* v___x_2701_; uint8_t v_isShared_2702_; uint8_t v_isSharedCheck_2722_; 
v_key_2697_ = lean_ctor_get(v_x_2696_, 0);
v_value_2698_ = lean_ctor_get(v_x_2696_, 1);
v_tail_2699_ = lean_ctor_get(v_x_2696_, 2);
v_isSharedCheck_2722_ = !lean_is_exclusive(v_x_2696_);
if (v_isSharedCheck_2722_ == 0)
{
v___x_2701_ = v_x_2696_;
v_isShared_2702_ = v_isSharedCheck_2722_;
goto v_resetjp_2700_;
}
else
{
lean_inc(v_tail_2699_);
lean_inc(v_value_2698_);
lean_inc(v_key_2697_);
lean_dec(v_x_2696_);
v___x_2701_ = lean_box(0);
v_isShared_2702_ = v_isSharedCheck_2722_;
goto v_resetjp_2700_;
}
v_resetjp_2700_:
{
lean_object* v___x_2703_; uint64_t v___x_2704_; uint64_t v___x_2705_; uint64_t v___x_2706_; uint64_t v_fold_2707_; uint64_t v___x_2708_; uint64_t v___x_2709_; uint64_t v___x_2710_; size_t v___x_2711_; size_t v___x_2712_; size_t v___x_2713_; size_t v___x_2714_; size_t v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2718_; 
v___x_2703_ = lean_array_get_size(v_x_2695_);
v___x_2704_ = l_Lean_Meta_LazyDiscrTree_Key_hash(v_key_2697_);
v___x_2705_ = 32ULL;
v___x_2706_ = lean_uint64_shift_right(v___x_2704_, v___x_2705_);
v_fold_2707_ = lean_uint64_xor(v___x_2704_, v___x_2706_);
v___x_2708_ = 16ULL;
v___x_2709_ = lean_uint64_shift_right(v_fold_2707_, v___x_2708_);
v___x_2710_ = lean_uint64_xor(v_fold_2707_, v___x_2709_);
v___x_2711_ = lean_uint64_to_usize(v___x_2710_);
v___x_2712_ = lean_usize_of_nat(v___x_2703_);
v___x_2713_ = ((size_t)1ULL);
v___x_2714_ = lean_usize_sub(v___x_2712_, v___x_2713_);
v___x_2715_ = lean_usize_land(v___x_2711_, v___x_2714_);
v___x_2716_ = lean_array_uget_borrowed(v_x_2695_, v___x_2715_);
lean_inc(v___x_2716_);
if (v_isShared_2702_ == 0)
{
lean_ctor_set(v___x_2701_, 2, v___x_2716_);
v___x_2718_ = v___x_2701_;
goto v_reusejp_2717_;
}
else
{
lean_object* v_reuseFailAlloc_2721_; 
v_reuseFailAlloc_2721_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2721_, 0, v_key_2697_);
lean_ctor_set(v_reuseFailAlloc_2721_, 1, v_value_2698_);
lean_ctor_set(v_reuseFailAlloc_2721_, 2, v___x_2716_);
v___x_2718_ = v_reuseFailAlloc_2721_;
goto v_reusejp_2717_;
}
v_reusejp_2717_:
{
lean_object* v___x_2719_; 
v___x_2719_ = lean_array_uset(v_x_2695_, v___x_2715_, v___x_2718_);
v_x_2695_ = v___x_2719_;
v_x_2696_ = v_tail_2699_;
goto _start;
}
}
}
else
{
return v_x_2695_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6___redArg(lean_object* v_i_2723_, lean_object* v_source_2724_, lean_object* v_target_2725_){
_start:
{
lean_object* v___x_2726_; uint8_t v___x_2727_; 
v___x_2726_ = lean_array_get_size(v_source_2724_);
v___x_2727_ = lean_nat_dec_lt(v_i_2723_, v___x_2726_);
if (v___x_2727_ == 0)
{
lean_dec_ref(v_source_2724_);
lean_dec(v_i_2723_);
return v_target_2725_;
}
else
{
lean_object* v_xs_2728_; lean_object* v_es_2729_; lean_object* v___x_2730_; lean_object* v_source_2731_; lean_object* v_target_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; 
v_xs_2728_ = lean_ensure_exclusive_array(v_source_2724_);
v_es_2729_ = lean_array_fget_borrowed(v_xs_2728_, v_i_2723_);
v___x_2730_ = lean_box(0);
v_source_2731_ = lean_array_fset_exclusive_no_dec(v_xs_2728_, v_i_2723_, v___x_2730_);
v_target_2732_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6_spec__7___redArg(v_target_2725_, v_es_2729_);
v___x_2733_ = lean_unsigned_to_nat(1u);
v___x_2734_ = lean_nat_add(v_i_2723_, v___x_2733_);
lean_dec(v_i_2723_);
v_i_2723_ = v___x_2734_;
v_source_2724_ = v_source_2731_;
v_target_2725_ = v_target_2732_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5___redArg(lean_object* v_data_2736_){
_start:
{
lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v_nbuckets_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; 
v___x_2737_ = lean_array_get_size(v_data_2736_);
v___x_2738_ = lean_unsigned_to_nat(2u);
v_nbuckets_2739_ = lean_nat_mul(v___x_2737_, v___x_2738_);
v___x_2740_ = lean_unsigned_to_nat(0u);
v___x_2741_ = lean_box(0);
v___x_2742_ = lean_mk_array(v_nbuckets_2739_, v___x_2741_);
v___x_2743_ = lean_array_propagate_mark(v_data_2736_, v___x_2742_);
v___x_2744_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6___redArg(v___x_2740_, v_data_2736_, v___x_2743_);
return v___x_2744_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3___redArg(lean_object* v_m_2745_, lean_object* v_a_2746_, lean_object* v_b_2747_){
_start:
{
lean_object* v_size_2748_; lean_object* v_buckets_2749_; lean_object* v___x_2751_; uint8_t v_isShared_2752_; uint8_t v_isSharedCheck_2792_; 
v_size_2748_ = lean_ctor_get(v_m_2745_, 0);
v_buckets_2749_ = lean_ctor_get(v_m_2745_, 1);
v_isSharedCheck_2792_ = !lean_is_exclusive(v_m_2745_);
if (v_isSharedCheck_2792_ == 0)
{
v___x_2751_ = v_m_2745_;
v_isShared_2752_ = v_isSharedCheck_2792_;
goto v_resetjp_2750_;
}
else
{
lean_inc(v_buckets_2749_);
lean_inc(v_size_2748_);
lean_dec(v_m_2745_);
v___x_2751_ = lean_box(0);
v_isShared_2752_ = v_isSharedCheck_2792_;
goto v_resetjp_2750_;
}
v_resetjp_2750_:
{
lean_object* v___x_2753_; uint64_t v___x_2754_; uint64_t v___x_2755_; uint64_t v___x_2756_; uint64_t v_fold_2757_; uint64_t v___x_2758_; uint64_t v___x_2759_; uint64_t v___x_2760_; size_t v___x_2761_; size_t v___x_2762_; size_t v___x_2763_; size_t v___x_2764_; size_t v___x_2765_; lean_object* v_bkt_2766_; uint8_t v___x_2767_; 
v___x_2753_ = lean_array_get_size(v_buckets_2749_);
v___x_2754_ = l_Lean_Meta_LazyDiscrTree_Key_hash(v_a_2746_);
v___x_2755_ = 32ULL;
v___x_2756_ = lean_uint64_shift_right(v___x_2754_, v___x_2755_);
v_fold_2757_ = lean_uint64_xor(v___x_2754_, v___x_2756_);
v___x_2758_ = 16ULL;
v___x_2759_ = lean_uint64_shift_right(v_fold_2757_, v___x_2758_);
v___x_2760_ = lean_uint64_xor(v_fold_2757_, v___x_2759_);
v___x_2761_ = lean_uint64_to_usize(v___x_2760_);
v___x_2762_ = lean_usize_of_nat(v___x_2753_);
v___x_2763_ = ((size_t)1ULL);
v___x_2764_ = lean_usize_sub(v___x_2762_, v___x_2763_);
v___x_2765_ = lean_usize_land(v___x_2761_, v___x_2764_);
v_bkt_2766_ = lean_array_uget_borrowed(v_buckets_2749_, v___x_2765_);
v___x_2767_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg(v_a_2746_, v_bkt_2766_);
if (v___x_2767_ == 0)
{
lean_object* v___x_2768_; lean_object* v_size_x27_2769_; lean_object* v___x_2770_; lean_object* v_buckets_x27_2771_; lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; uint8_t v___x_2777_; 
v___x_2768_ = lean_unsigned_to_nat(1u);
v_size_x27_2769_ = lean_nat_add(v_size_2748_, v___x_2768_);
lean_dec(v_size_2748_);
lean_inc(v_bkt_2766_);
v___x_2770_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2770_, 0, v_a_2746_);
lean_ctor_set(v___x_2770_, 1, v_b_2747_);
lean_ctor_set(v___x_2770_, 2, v_bkt_2766_);
v_buckets_x27_2771_ = lean_array_uset(v_buckets_2749_, v___x_2765_, v___x_2770_);
v___x_2772_ = lean_unsigned_to_nat(4u);
v___x_2773_ = lean_nat_mul(v_size_x27_2769_, v___x_2772_);
v___x_2774_ = lean_unsigned_to_nat(3u);
v___x_2775_ = lean_nat_div(v___x_2773_, v___x_2774_);
lean_dec(v___x_2773_);
v___x_2776_ = lean_array_get_size(v_buckets_x27_2771_);
v___x_2777_ = lean_nat_dec_le(v___x_2775_, v___x_2776_);
lean_dec(v___x_2775_);
if (v___x_2777_ == 0)
{
lean_object* v_val_2778_; lean_object* v___x_2780_; 
v_val_2778_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5___redArg(v_buckets_x27_2771_);
if (v_isShared_2752_ == 0)
{
lean_ctor_set(v___x_2751_, 1, v_val_2778_);
lean_ctor_set(v___x_2751_, 0, v_size_x27_2769_);
v___x_2780_ = v___x_2751_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2781_; 
v_reuseFailAlloc_2781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2781_, 0, v_size_x27_2769_);
lean_ctor_set(v_reuseFailAlloc_2781_, 1, v_val_2778_);
v___x_2780_ = v_reuseFailAlloc_2781_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
return v___x_2780_;
}
}
else
{
lean_object* v___x_2783_; 
if (v_isShared_2752_ == 0)
{
lean_ctor_set(v___x_2751_, 1, v_buckets_x27_2771_);
lean_ctor_set(v___x_2751_, 0, v_size_x27_2769_);
v___x_2783_ = v___x_2751_;
goto v_reusejp_2782_;
}
else
{
lean_object* v_reuseFailAlloc_2784_; 
v_reuseFailAlloc_2784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2784_, 0, v_size_x27_2769_);
lean_ctor_set(v_reuseFailAlloc_2784_, 1, v_buckets_x27_2771_);
v___x_2783_ = v_reuseFailAlloc_2784_;
goto v_reusejp_2782_;
}
v_reusejp_2782_:
{
return v___x_2783_;
}
}
}
else
{
lean_object* v___x_2785_; lean_object* v_buckets_x27_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___x_2790_; 
lean_inc(v_bkt_2766_);
v___x_2785_ = lean_box(0);
v_buckets_x27_2786_ = lean_array_uset(v_buckets_2749_, v___x_2765_, v___x_2785_);
v___x_2787_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6___redArg(v_a_2746_, v_b_2747_, v_bkt_2766_);
v___x_2788_ = lean_array_uset(v_buckets_x27_2786_, v___x_2765_, v___x_2787_);
if (v_isShared_2752_ == 0)
{
lean_ctor_set(v___x_2751_, 1, v___x_2788_);
v___x_2790_ = v___x_2751_;
goto v_reusejp_2789_;
}
else
{
lean_object* v_reuseFailAlloc_2791_; 
v_reuseFailAlloc_2791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2791_, 0, v_size_2748_);
lean_ctor_set(v_reuseFailAlloc_2791_, 1, v___x_2788_);
v___x_2790_ = v_reuseFailAlloc_2791_;
goto v_reusejp_2789_;
}
v_reusejp_2789_:
{
return v___x_2790_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg(lean_object* v_a_2793_, lean_object* v_x_2794_){
_start:
{
if (!lean_is_scalar(v_x_2794_))
{
lean_object* v_key_2796_; lean_object* v_value_2797_; lean_object* v_tail_2798_; uint8_t v___x_2799_; 
v_key_2796_ = lean_ctor_get(v_x_2794_, 0);
v_value_2797_ = lean_ctor_get(v_x_2794_, 1);
v_tail_2798_ = lean_ctor_get(v_x_2794_, 2);
v___x_2799_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_key_2796_, v_a_2793_);
if (v___x_2799_ == 0)
{
v_x_2794_ = v_tail_2798_;
goto _start;
}
else
{
lean_object* v___x_2801_; 
lean_inc(v_value_2797_);
v___x_2801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2801_, 0, v_value_2797_);
return v___x_2801_;
}
}
else
{
lean_object* v___x_2795_; 
v___x_2795_ = lean_box(0);
return v___x_2795_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg___boxed(lean_object* v_a_2802_, lean_object* v_x_2803_){
_start:
{
lean_object* v_res_2804_; 
v_res_2804_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg(v_a_2802_, v_x_2803_);
lean_dec(v_x_2803_);
lean_dec(v_a_2802_);
return v_res_2804_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(lean_object* v_m_2805_, lean_object* v_a_2806_){
_start:
{
lean_object* v_buckets_2807_; lean_object* v___x_2808_; uint64_t v___x_2809_; uint64_t v___x_2810_; uint64_t v___x_2811_; uint64_t v_fold_2812_; uint64_t v___x_2813_; uint64_t v___x_2814_; uint64_t v___x_2815_; size_t v___x_2816_; size_t v___x_2817_; size_t v___x_2818_; size_t v___x_2819_; size_t v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; 
v_buckets_2807_ = lean_ctor_get(v_m_2805_, 1);
v___x_2808_ = lean_array_get_size(v_buckets_2807_);
v___x_2809_ = l_Lean_Meta_LazyDiscrTree_Key_hash(v_a_2806_);
v___x_2810_ = 32ULL;
v___x_2811_ = lean_uint64_shift_right(v___x_2809_, v___x_2810_);
v_fold_2812_ = lean_uint64_xor(v___x_2809_, v___x_2811_);
v___x_2813_ = 16ULL;
v___x_2814_ = lean_uint64_shift_right(v_fold_2812_, v___x_2813_);
v___x_2815_ = lean_uint64_xor(v_fold_2812_, v___x_2814_);
v___x_2816_ = lean_uint64_to_usize(v___x_2815_);
v___x_2817_ = lean_usize_of_nat(v___x_2808_);
v___x_2818_ = ((size_t)1ULL);
v___x_2819_ = lean_usize_sub(v___x_2817_, v___x_2818_);
v___x_2820_ = lean_usize_land(v___x_2816_, v___x_2819_);
v___x_2821_ = lean_array_uget_borrowed(v_buckets_2807_, v___x_2820_);
v___x_2822_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg(v_a_2806_, v___x_2821_);
return v___x_2822_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg___boxed(lean_object* v_m_2823_, lean_object* v_a_2824_){
_start:
{
lean_object* v_res_2825_; 
v_res_2825_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_m_2823_, v_a_2824_);
lean_dec(v_a_2824_);
lean_dec_ref(v_m_2823_);
return v_res_2825_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg(lean_object* v_p_2826_, lean_object* v_entry_2827_, lean_object* v_a_2828_, lean_object* v_a_2829_, lean_object* v_a_2830_, lean_object* v_a_2831_, lean_object* v_a_2832_){
_start:
{
lean_object* v_snd_2834_; lean_object* v_snd_2835_; lean_object* v_fst_2836_; lean_object* v_fst_2837_; lean_object* v_snd_2838_; lean_object* v_fst_2839_; lean_object* v_fst_2840_; lean_object* v_snd_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; uint8_t v___x_2844_; 
v_snd_2834_ = lean_ctor_get(v_p_2826_, 1);
v_snd_2835_ = lean_ctor_get(v_entry_2827_, 1);
lean_inc(v_snd_2835_);
v_fst_2836_ = lean_ctor_get(v_p_2826_, 0);
v_fst_2837_ = lean_ctor_get(v_snd_2834_, 0);
v_snd_2838_ = lean_ctor_get(v_snd_2834_, 1);
v_fst_2839_ = lean_ctor_get(v_entry_2827_, 0);
lean_inc(v_fst_2839_);
lean_dec_ref(v_entry_2827_);
v_fst_2840_ = lean_ctor_get(v_snd_2835_, 0);
lean_inc(v_fst_2840_);
v_snd_2841_ = lean_ctor_get(v_snd_2835_, 1);
v___x_2842_ = lean_array_get_size(v_fst_2839_);
v___x_2843_ = lean_unsigned_to_nat(0u);
v___x_2844_ = lean_nat_dec_eq(v___x_2842_, v___x_2843_);
if (v___x_2844_ == 0)
{
lean_object* v_fst_2845_; lean_object* v_snd_2846_; lean_object* v___x_2848_; uint8_t v_isShared_2849_; uint8_t v_isSharedCheck_2951_; 
v_fst_2845_ = lean_ctor_get(v_fst_2840_, 0);
v_snd_2846_ = lean_ctor_get(v_fst_2840_, 1);
v_isSharedCheck_2951_ = !lean_is_exclusive(v_fst_2840_);
if (v_isSharedCheck_2951_ == 0)
{
v___x_2848_ = v_fst_2840_;
v_isShared_2849_ = v_isSharedCheck_2951_;
goto v_resetjp_2847_;
}
else
{
lean_inc(v_snd_2846_);
lean_inc(v_fst_2845_);
lean_dec(v_fst_2840_);
v___x_2848_ = lean_box(0);
v_isShared_2849_ = v_isSharedCheck_2951_;
goto v_resetjp_2847_;
}
v_resetjp_2847_:
{
lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v_e_2853_; lean_object* v_todo_2854_; lean_object* v___x_2855_; lean_object* v___f_2856_; lean_object* v___x_2857_; 
v___x_2850_ = l_Lean_instInhabitedExpr;
v___x_2851_ = lean_unsigned_to_nat(1u);
v___x_2852_ = lean_nat_sub(v___x_2842_, v___x_2851_);
v_e_2853_ = lean_array_get(v___x_2850_, v_fst_2839_, v___x_2852_);
lean_dec(v___x_2852_);
v_todo_2854_ = lean_array_pop(v_fst_2839_);
v___x_2855_ = lean_box(v___x_2844_);
v___f_2856_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_2856_, 0, v___x_2855_);
lean_closure_set(v___f_2856_, 1, v_todo_2854_);
lean_closure_set(v___f_2856_, 2, v_e_2853_);
v___x_2857_ = l_Lean_Meta_withLCtx___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__0___redArg(v_fst_2845_, v_snd_2846_, v___f_2856_, v_a_2828_, v_a_2829_, v_a_2830_, v_a_2831_, v_a_2832_);
if (lean_ptr_tag(v___x_2857_) == 0)
{
lean_object* v_a_2858_; lean_object* v_fst_2859_; lean_object* v_snd_2860_; lean_object* v___x_2862_; uint8_t v_isShared_2863_; uint8_t v_isSharedCheck_2942_; 
v_a_2858_ = lean_ctor_get(v___x_2857_, 0);
lean_inc(v_a_2858_);
lean_dec_ref_known(v___x_2857_, 1);
v_fst_2859_ = lean_ctor_get(v_a_2858_, 0);
v_snd_2860_ = lean_ctor_get(v_a_2858_, 1);
v_isSharedCheck_2942_ = !lean_is_exclusive(v_a_2858_);
if (v_isSharedCheck_2942_ == 0)
{
v___x_2862_ = v_a_2858_;
v_isShared_2863_ = v_isSharedCheck_2942_;
goto v_resetjp_2861_;
}
else
{
lean_inc(v_snd_2860_);
lean_inc(v_fst_2859_);
lean_dec(v_a_2858_);
v___x_2862_ = lean_box(0);
v_isShared_2863_ = v_isSharedCheck_2942_;
goto v_resetjp_2861_;
}
v_resetjp_2861_:
{
lean_object* v___x_2864_; uint8_t v___x_2865_; 
v___x_2864_ = lean_box(3);
v___x_2865_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_fst_2859_, v___x_2864_);
if (v___x_2865_ == 0)
{
lean_object* v___x_2866_; 
v___x_2866_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_snd_2838_, v_fst_2859_);
if (!lean_is_scalar(v___x_2866_))
{
lean_object* v_val_2892_; lean_object* v___x_2894_; 
lean_dec(v_fst_2859_);
lean_del_object(v___x_2848_);
v_val_2892_ = lean_ctor_get(v___x_2866_, 0);
lean_inc(v_val_2892_);
lean_dec_ref_known(v___x_2866_, 1);
if (v_isShared_2863_ == 0)
{
lean_ctor_set(v___x_2862_, 1, v_snd_2835_);
lean_ctor_set(v___x_2862_, 0, v_snd_2860_);
v___x_2894_ = v___x_2862_;
goto v_reusejp_2893_;
}
else
{
lean_object* v_reuseFailAlloc_2904_; 
v_reuseFailAlloc_2904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2904_, 0, v_snd_2860_);
lean_ctor_set(v_reuseFailAlloc_2904_, 1, v_snd_2835_);
v___x_2894_ = v_reuseFailAlloc_2904_;
goto v_reusejp_2893_;
}
v_reusejp_2893_:
{
lean_object* v___x_2895_; lean_object* v___x_2897_; uint8_t v_isShared_2898_; uint8_t v_isSharedCheck_2902_; 
v___x_2895_ = l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(v_val_2892_, v___x_2894_, v_a_2828_);
lean_dec(v_val_2892_);
v_isSharedCheck_2902_ = !lean_is_exclusive(v___x_2895_);
if (v_isSharedCheck_2902_ == 0)
{
lean_object* v_unused_2903_; 
v_unused_2903_ = lean_ctor_get(v___x_2895_, 0);
lean_dec(v_unused_2903_);
v___x_2897_ = v___x_2895_;
v_isShared_2898_ = v_isSharedCheck_2902_;
goto v_resetjp_2896_;
}
else
{
lean_dec(v___x_2895_);
v___x_2897_ = lean_box(0);
v_isShared_2898_ = v_isSharedCheck_2902_;
goto v_resetjp_2896_;
}
v_resetjp_2896_:
{
lean_object* v___x_2900_; 
if (v_isShared_2898_ == 0)
{
lean_ctor_set(v___x_2897_, 0, v_p_2826_);
v___x_2900_ = v___x_2897_;
goto v_reusejp_2899_;
}
else
{
lean_object* v_reuseFailAlloc_2901_; 
v_reuseFailAlloc_2901_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2901_, 0, v_p_2826_);
v___x_2900_ = v_reuseFailAlloc_2901_;
goto v_reusejp_2899_;
}
v_reusejp_2899_:
{
return v___x_2900_;
}
}
}
}
else
{
lean_object* v___x_2868_; 
lean_inc(v_snd_2838_);
lean_inc(v_fst_2837_);
lean_inc(v_fst_2836_);
lean_dec_ref(v_p_2826_);
lean_inc(v_snd_2835_);
if (v_isShared_2863_ == 0)
{
lean_ctor_set(v___x_2862_, 1, v_snd_2835_);
lean_ctor_set(v___x_2862_, 0, v_snd_2860_);
v___x_2868_ = v___x_2862_;
goto v_reusejp_2867_;
}
else
{
lean_object* v_reuseFailAlloc_2891_; 
v_reuseFailAlloc_2891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2891_, 0, v_snd_2860_);
lean_ctor_set(v_reuseFailAlloc_2891_, 1, v_snd_2835_);
v___x_2868_ = v_reuseFailAlloc_2891_;
goto v_reusejp_2867_;
}
v_reusejp_2867_:
{
lean_object* v___x_2870_; uint8_t v_isShared_2871_; uint8_t v_isSharedCheck_2888_; 
v_isSharedCheck_2888_ = !lean_is_exclusive(v_snd_2835_);
if (v_isSharedCheck_2888_ == 0)
{
lean_object* v_unused_2889_; lean_object* v_unused_2890_; 
v_unused_2889_ = lean_ctor_get(v_snd_2835_, 1);
lean_dec(v_unused_2889_);
v_unused_2890_ = lean_ctor_get(v_snd_2835_, 0);
lean_dec(v_unused_2890_);
v___x_2870_ = v_snd_2835_;
v_isShared_2871_ = v_isSharedCheck_2888_;
goto v_resetjp_2869_;
}
else
{
lean_dec(v_snd_2835_);
v___x_2870_ = lean_box(0);
v_isShared_2871_ = v_isSharedCheck_2888_;
goto v_resetjp_2869_;
}
v_resetjp_2869_:
{
lean_object* v___x_2872_; lean_object* v_a_2873_; lean_object* v___x_2875_; uint8_t v_isShared_2876_; uint8_t v_isSharedCheck_2887_; 
v___x_2872_ = l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(v___x_2868_, v_a_2828_);
v_a_2873_ = lean_ctor_get(v___x_2872_, 0);
v_isSharedCheck_2887_ = !lean_is_exclusive(v___x_2872_);
if (v_isSharedCheck_2887_ == 0)
{
v___x_2875_ = v___x_2872_;
v_isShared_2876_ = v_isSharedCheck_2887_;
goto v_resetjp_2874_;
}
else
{
lean_inc(v_a_2873_);
lean_dec(v___x_2872_);
v___x_2875_ = lean_box(0);
v_isShared_2876_ = v_isSharedCheck_2887_;
goto v_resetjp_2874_;
}
v_resetjp_2874_:
{
lean_object* v___x_2877_; lean_object* v___x_2879_; 
v___x_2877_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3___redArg(v_snd_2838_, v_fst_2859_, v_a_2873_);
if (v_isShared_2849_ == 0)
{
lean_ctor_set(v___x_2848_, 1, v___x_2877_);
lean_ctor_set(v___x_2848_, 0, v_fst_2837_);
v___x_2879_ = v___x_2848_;
goto v_reusejp_2878_;
}
else
{
lean_object* v_reuseFailAlloc_2886_; 
v_reuseFailAlloc_2886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2886_, 0, v_fst_2837_);
lean_ctor_set(v_reuseFailAlloc_2886_, 1, v___x_2877_);
v___x_2879_ = v_reuseFailAlloc_2886_;
goto v_reusejp_2878_;
}
v_reusejp_2878_:
{
lean_object* v___x_2881_; 
if (v_isShared_2871_ == 0)
{
lean_ctor_set(v___x_2870_, 1, v___x_2879_);
lean_ctor_set(v___x_2870_, 0, v_fst_2836_);
v___x_2881_ = v___x_2870_;
goto v_reusejp_2880_;
}
else
{
lean_object* v_reuseFailAlloc_2885_; 
v_reuseFailAlloc_2885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2885_, 0, v_fst_2836_);
lean_ctor_set(v_reuseFailAlloc_2885_, 1, v___x_2879_);
v___x_2881_ = v_reuseFailAlloc_2885_;
goto v_reusejp_2880_;
}
v_reusejp_2880_:
{
lean_object* v___x_2883_; 
if (v_isShared_2876_ == 0)
{
lean_ctor_set(v___x_2875_, 0, v___x_2881_);
v___x_2883_ = v___x_2875_;
goto v_reusejp_2882_;
}
else
{
lean_object* v_reuseFailAlloc_2884_; 
v_reuseFailAlloc_2884_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2884_, 0, v___x_2881_);
v___x_2883_ = v_reuseFailAlloc_2884_;
goto v_reusejp_2882_;
}
v_reusejp_2882_:
{
return v___x_2883_;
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
uint8_t v___x_2905_; 
lean_dec(v_fst_2859_);
v___x_2905_ = lean_nat_dec_eq(v_fst_2837_, v___x_2843_);
if (v___x_2905_ == 0)
{
lean_object* v___x_2907_; 
lean_del_object(v___x_2848_);
if (v_isShared_2863_ == 0)
{
lean_ctor_set(v___x_2862_, 1, v_snd_2835_);
lean_ctor_set(v___x_2862_, 0, v_snd_2860_);
v___x_2907_ = v___x_2862_;
goto v_reusejp_2906_;
}
else
{
lean_object* v_reuseFailAlloc_2917_; 
v_reuseFailAlloc_2917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2917_, 0, v_snd_2860_);
lean_ctor_set(v_reuseFailAlloc_2917_, 1, v_snd_2835_);
v___x_2907_ = v_reuseFailAlloc_2917_;
goto v_reusejp_2906_;
}
v_reusejp_2906_:
{
lean_object* v___x_2908_; lean_object* v___x_2910_; uint8_t v_isShared_2911_; uint8_t v_isSharedCheck_2915_; 
v___x_2908_ = l_Lean_Meta_LazyDiscrTree_addLazyEntryToTrie___redArg(v_fst_2837_, v___x_2907_, v_a_2828_);
v_isSharedCheck_2915_ = !lean_is_exclusive(v___x_2908_);
if (v_isSharedCheck_2915_ == 0)
{
lean_object* v_unused_2916_; 
v_unused_2916_ = lean_ctor_get(v___x_2908_, 0);
lean_dec(v_unused_2916_);
v___x_2910_ = v___x_2908_;
v_isShared_2911_ = v_isSharedCheck_2915_;
goto v_resetjp_2909_;
}
else
{
lean_dec(v___x_2908_);
v___x_2910_ = lean_box(0);
v_isShared_2911_ = v_isSharedCheck_2915_;
goto v_resetjp_2909_;
}
v_resetjp_2909_:
{
lean_object* v___x_2913_; 
if (v_isShared_2911_ == 0)
{
lean_ctor_set(v___x_2910_, 0, v_p_2826_);
v___x_2913_ = v___x_2910_;
goto v_reusejp_2912_;
}
else
{
lean_object* v_reuseFailAlloc_2914_; 
v_reuseFailAlloc_2914_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2914_, 0, v_p_2826_);
v___x_2913_ = v_reuseFailAlloc_2914_;
goto v_reusejp_2912_;
}
v_reusejp_2912_:
{
return v___x_2913_;
}
}
}
}
else
{
lean_object* v___x_2919_; 
lean_inc(v_snd_2838_);
lean_inc(v_fst_2836_);
lean_dec_ref(v_p_2826_);
lean_inc(v_snd_2835_);
if (v_isShared_2863_ == 0)
{
lean_ctor_set(v___x_2862_, 1, v_snd_2835_);
lean_ctor_set(v___x_2862_, 0, v_snd_2860_);
v___x_2919_ = v___x_2862_;
goto v_reusejp_2918_;
}
else
{
lean_object* v_reuseFailAlloc_2941_; 
v_reuseFailAlloc_2941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2941_, 0, v_snd_2860_);
lean_ctor_set(v_reuseFailAlloc_2941_, 1, v_snd_2835_);
v___x_2919_ = v_reuseFailAlloc_2941_;
goto v_reusejp_2918_;
}
v_reusejp_2918_:
{
lean_object* v___x_2921_; uint8_t v_isShared_2922_; uint8_t v_isSharedCheck_2938_; 
v_isSharedCheck_2938_ = !lean_is_exclusive(v_snd_2835_);
if (v_isSharedCheck_2938_ == 0)
{
lean_object* v_unused_2939_; lean_object* v_unused_2940_; 
v_unused_2939_ = lean_ctor_get(v_snd_2835_, 1);
lean_dec(v_unused_2939_);
v_unused_2940_ = lean_ctor_get(v_snd_2835_, 0);
lean_dec(v_unused_2940_);
v___x_2921_ = v_snd_2835_;
v_isShared_2922_ = v_isSharedCheck_2938_;
goto v_resetjp_2920_;
}
else
{
lean_dec(v_snd_2835_);
v___x_2921_ = lean_box(0);
v_isShared_2922_ = v_isSharedCheck_2938_;
goto v_resetjp_2920_;
}
v_resetjp_2920_:
{
lean_object* v___x_2923_; lean_object* v_a_2924_; lean_object* v___x_2926_; uint8_t v_isShared_2927_; uint8_t v_isSharedCheck_2937_; 
v___x_2923_ = l_Lean_Meta_LazyDiscrTree_newTrie___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__2___redArg(v___x_2919_, v_a_2828_);
v_a_2924_ = lean_ctor_get(v___x_2923_, 0);
v_isSharedCheck_2937_ = !lean_is_exclusive(v___x_2923_);
if (v_isSharedCheck_2937_ == 0)
{
v___x_2926_ = v___x_2923_;
v_isShared_2927_ = v_isSharedCheck_2937_;
goto v_resetjp_2925_;
}
else
{
lean_inc(v_a_2924_);
lean_dec(v___x_2923_);
v___x_2926_ = lean_box(0);
v_isShared_2927_ = v_isSharedCheck_2937_;
goto v_resetjp_2925_;
}
v_resetjp_2925_:
{
lean_object* v___x_2929_; 
if (v_isShared_2849_ == 0)
{
lean_ctor_set(v___x_2848_, 1, v_snd_2838_);
lean_ctor_set(v___x_2848_, 0, v_a_2924_);
v___x_2929_ = v___x_2848_;
goto v_reusejp_2928_;
}
else
{
lean_object* v_reuseFailAlloc_2936_; 
v_reuseFailAlloc_2936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2936_, 0, v_a_2924_);
lean_ctor_set(v_reuseFailAlloc_2936_, 1, v_snd_2838_);
v___x_2929_ = v_reuseFailAlloc_2936_;
goto v_reusejp_2928_;
}
v_reusejp_2928_:
{
lean_object* v___x_2931_; 
if (v_isShared_2922_ == 0)
{
lean_ctor_set(v___x_2921_, 1, v___x_2929_);
lean_ctor_set(v___x_2921_, 0, v_fst_2836_);
v___x_2931_ = v___x_2921_;
goto v_reusejp_2930_;
}
else
{
lean_object* v_reuseFailAlloc_2935_; 
v_reuseFailAlloc_2935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2935_, 0, v_fst_2836_);
lean_ctor_set(v_reuseFailAlloc_2935_, 1, v___x_2929_);
v___x_2931_ = v_reuseFailAlloc_2935_;
goto v_reusejp_2930_;
}
v_reusejp_2930_:
{
lean_object* v___x_2933_; 
if (v_isShared_2927_ == 0)
{
lean_ctor_set(v___x_2926_, 0, v___x_2931_);
v___x_2933_ = v___x_2926_;
goto v_reusejp_2932_;
}
else
{
lean_object* v_reuseFailAlloc_2934_; 
v_reuseFailAlloc_2934_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2934_, 0, v___x_2931_);
v___x_2933_ = v_reuseFailAlloc_2934_;
goto v_reusejp_2932_;
}
v_reusejp_2932_:
{
return v___x_2933_;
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
lean_object* v_a_2943_; lean_object* v___x_2945_; uint8_t v_isShared_2946_; uint8_t v_isSharedCheck_2950_; 
lean_del_object(v___x_2848_);
lean_dec(v_snd_2835_);
lean_dec_ref(v_p_2826_);
v_a_2943_ = lean_ctor_get(v___x_2857_, 0);
v_isSharedCheck_2950_ = !lean_is_exclusive(v___x_2857_);
if (v_isSharedCheck_2950_ == 0)
{
v___x_2945_ = v___x_2857_;
v_isShared_2946_ = v_isSharedCheck_2950_;
goto v_resetjp_2944_;
}
else
{
lean_inc(v_a_2943_);
lean_dec(v___x_2857_);
v___x_2945_ = lean_box(0);
v_isShared_2946_ = v_isSharedCheck_2950_;
goto v_resetjp_2944_;
}
v_resetjp_2944_:
{
lean_object* v___x_2948_; 
if (v_isShared_2946_ == 0)
{
v___x_2948_ = v___x_2945_;
goto v_reusejp_2947_;
}
else
{
lean_object* v_reuseFailAlloc_2949_; 
v_reuseFailAlloc_2949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2949_, 0, v_a_2943_);
v___x_2948_ = v_reuseFailAlloc_2949_;
goto v_reusejp_2947_;
}
v_reusejp_2947_:
{
return v___x_2948_;
}
}
}
}
}
else
{
lean_object* v___x_2953_; uint8_t v_isShared_2954_; uint8_t v_isSharedCheck_2960_; 
lean_inc(v_snd_2841_);
lean_inc(v_fst_2836_);
lean_inc(v_snd_2834_);
lean_dec(v_fst_2840_);
lean_dec(v_fst_2839_);
lean_dec_ref(v_p_2826_);
v_isSharedCheck_2960_ = !lean_is_exclusive(v_snd_2835_);
if (v_isSharedCheck_2960_ == 0)
{
lean_object* v_unused_2961_; lean_object* v_unused_2962_; 
v_unused_2961_ = lean_ctor_get(v_snd_2835_, 1);
lean_dec(v_unused_2961_);
v_unused_2962_ = lean_ctor_get(v_snd_2835_, 0);
lean_dec(v_unused_2962_);
v___x_2953_ = v_snd_2835_;
v_isShared_2954_ = v_isSharedCheck_2960_;
goto v_resetjp_2952_;
}
else
{
lean_dec(v_snd_2835_);
v___x_2953_ = lean_box(0);
v_isShared_2954_ = v_isSharedCheck_2960_;
goto v_resetjp_2952_;
}
v_resetjp_2952_:
{
lean_object* v_values_2955_; lean_object* v___x_2957_; 
v_values_2955_ = lean_array_push(v_fst_2836_, v_snd_2841_);
if (v_isShared_2954_ == 0)
{
lean_ctor_set(v___x_2953_, 1, v_snd_2834_);
lean_ctor_set(v___x_2953_, 0, v_values_2955_);
v___x_2957_ = v___x_2953_;
goto v_reusejp_2956_;
}
else
{
lean_object* v_reuseFailAlloc_2959_; 
v_reuseFailAlloc_2959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2959_, 0, v_values_2955_);
lean_ctor_set(v_reuseFailAlloc_2959_, 1, v_snd_2834_);
v___x_2957_ = v_reuseFailAlloc_2959_;
goto v_reusejp_2956_;
}
v_reusejp_2956_:
{
lean_object* v___x_2958_; 
v___x_2958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2958_, 0, v___x_2957_);
return v___x_2958_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg___boxed(lean_object* v_p_2963_, lean_object* v_entry_2964_, lean_object* v_a_2965_, lean_object* v_a_2966_, lean_object* v_a_2967_, lean_object* v_a_2968_, lean_object* v_a_2969_, lean_object* v_a_2970_){
_start:
{
lean_object* v_res_2971_; 
v_res_2971_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg(v_p_2963_, v_entry_2964_, v_a_2965_, v_a_2966_, v_a_2967_, v_a_2968_, v_a_2969_);
lean_dec(v_a_2969_);
lean_dec_ref(v_a_2968_);
lean_dec(v_a_2967_);
lean_dec_ref(v_a_2966_);
lean_dec(v_a_2965_);
return v_res_2971_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry(lean_object* v_00_u03b1_2972_, lean_object* v_p_2973_, lean_object* v_entry_2974_, lean_object* v_a_2975_, lean_object* v_a_2976_, lean_object* v_a_2977_, lean_object* v_a_2978_, lean_object* v_a_2979_){
_start:
{
lean_object* v___x_2981_; 
v___x_2981_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg(v_p_2973_, v_entry_2974_, v_a_2975_, v_a_2976_, v_a_2977_, v_a_2978_, v_a_2979_);
return v___x_2981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntry___boxed(lean_object* v_00_u03b1_2982_, lean_object* v_p_2983_, lean_object* v_entry_2984_, lean_object* v_a_2985_, lean_object* v_a_2986_, lean_object* v_a_2987_, lean_object* v_a_2988_, lean_object* v_a_2989_, lean_object* v_a_2990_){
_start:
{
lean_object* v_res_2991_; 
v_res_2991_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntry(v_00_u03b1_2982_, v_p_2983_, v_entry_2984_, v_a_2985_, v_a_2986_, v_a_2987_, v_a_2988_, v_a_2989_);
lean_dec(v_a_2989_);
lean_dec_ref(v_a_2988_);
lean_dec(v_a_2987_);
lean_dec_ref(v_a_2986_);
lean_dec(v_a_2985_);
return v_res_2991_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1(lean_object* v_00_u03b2_2992_, lean_object* v_m_2993_, lean_object* v_a_2994_){
_start:
{
lean_object* v___x_2995_; 
v___x_2995_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_m_2993_, v_a_2994_);
return v___x_2995_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___boxed(lean_object* v_00_u03b2_2996_, lean_object* v_m_2997_, lean_object* v_a_2998_){
_start:
{
lean_object* v_res_2999_; 
v_res_2999_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1(v_00_u03b2_2996_, v_m_2997_, v_a_2998_);
lean_dec(v_a_2998_);
lean_dec_ref(v_m_2997_);
return v_res_2999_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3(lean_object* v_00_u03b2_3000_, lean_object* v_m_3001_, lean_object* v_a_3002_, lean_object* v_b_3003_){
_start:
{
lean_object* v___x_3004_; 
v___x_3004_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3___redArg(v_m_3001_, v_a_3002_, v_b_3003_);
return v___x_3004_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1(lean_object* v_00_u03b2_3005_, lean_object* v_a_3006_, lean_object* v_x_3007_){
_start:
{
lean_object* v___x_3008_; 
v___x_3008_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___redArg(v_a_3006_, v_x_3007_);
return v___x_3008_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1___boxed(lean_object* v_00_u03b2_3009_, lean_object* v_a_3010_, lean_object* v_x_3011_){
_start:
{
lean_object* v_res_3012_; 
v_res_3012_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1_spec__1(v_00_u03b2_3009_, v_a_3010_, v_x_3011_);
lean_dec(v_x_3011_);
lean_dec(v_a_3010_);
return v_res_3012_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4(lean_object* v_00_u03b2_3013_, lean_object* v_a_3014_, lean_object* v_x_3015_){
_start:
{
uint8_t v___x_3016_; 
v___x_3016_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___redArg(v_a_3014_, v_x_3015_);
return v___x_3016_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4___boxed(lean_object* v_00_u03b2_3017_, lean_object* v_a_3018_, lean_object* v_x_3019_){
_start:
{
uint8_t v_res_3020_; lean_object* v_r_3021_; 
v_res_3020_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__4(v_00_u03b2_3017_, v_a_3018_, v_x_3019_);
lean_dec(v_x_3019_);
lean_dec(v_a_3018_);
v_r_3021_ = lean_box(v_res_3020_);
return v_r_3021_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5(lean_object* v_00_u03b2_3022_, lean_object* v_data_3023_){
_start:
{
lean_object* v___x_3024_; 
v___x_3024_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5___redArg(v_data_3023_);
return v___x_3024_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6(lean_object* v_00_u03b2_3025_, lean_object* v_a_3026_, lean_object* v_b_3027_, lean_object* v_x_3028_){
_start:
{
lean_object* v___x_3029_; 
v___x_3029_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__6___redArg(v_a_3026_, v_b_3027_, v_x_3028_);
return v___x_3029_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6(lean_object* v_00_u03b2_3030_, lean_object* v_i_3031_, lean_object* v_source_3032_, lean_object* v_target_3033_){
_start:
{
lean_object* v___x_3034_; 
v___x_3034_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6___redArg(v_i_3031_, v_source_3032_, v_target_3033_);
return v___x_3034_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6_spec__7(lean_object* v_00_u03b2_3035_, lean_object* v_x_3036_, lean_object* v_x_3037_){
_start:
{
lean_object* v___x_3038_; 
v___x_3038_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3_spec__5_spec__6_spec__7___redArg(v_x_3036_, v_x_3037_);
return v___x_3038_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg(lean_object* v_as_3039_, size_t v_i_3040_, size_t v_stop_3041_, lean_object* v_b_3042_, lean_object* v___y_3043_, lean_object* v___y_3044_, lean_object* v___y_3045_, lean_object* v___y_3046_, lean_object* v___y_3047_){
_start:
{
uint8_t v___x_3049_; 
v___x_3049_ = lean_usize_dec_eq(v_i_3040_, v_stop_3041_);
if (v___x_3049_ == 0)
{
lean_object* v___x_3050_; lean_object* v___x_3051_; 
v___x_3050_ = lean_array_uget_borrowed(v_as_3039_, v_i_3040_);
lean_inc(v___x_3050_);
v___x_3051_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntry___redArg(v_b_3042_, v___x_3050_, v___y_3043_, v___y_3044_, v___y_3045_, v___y_3046_, v___y_3047_);
if (lean_ptr_tag(v___x_3051_) == 0)
{
lean_object* v_a_3052_; size_t v___x_3053_; size_t v___x_3054_; 
v_a_3052_ = lean_ctor_get(v___x_3051_, 0);
lean_inc(v_a_3052_);
lean_dec_ref_known(v___x_3051_, 1);
v___x_3053_ = ((size_t)1ULL);
v___x_3054_ = lean_usize_add(v_i_3040_, v___x_3053_);
v_i_3040_ = v___x_3054_;
v_b_3042_ = v_a_3052_;
goto _start;
}
else
{
return v___x_3051_;
}
}
else
{
lean_object* v___x_3056_; 
v___x_3056_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3056_, 0, v_b_3042_);
return v___x_3056_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg___boxed(lean_object* v_as_3057_, lean_object* v_i_3058_, lean_object* v_stop_3059_, lean_object* v_b_3060_, lean_object* v___y_3061_, lean_object* v___y_3062_, lean_object* v___y_3063_, lean_object* v___y_3064_, lean_object* v___y_3065_, lean_object* v___y_3066_){
_start:
{
size_t v_i_boxed_3067_; size_t v_stop_boxed_3068_; lean_object* v_res_3069_; 
v_i_boxed_3067_ = lean_unbox_usize(v_i_3058_);
lean_dec(v_i_3058_);
v_stop_boxed_3068_ = lean_unbox_usize(v_stop_3059_);
lean_dec(v_stop_3059_);
v_res_3069_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg(v_as_3057_, v_i_boxed_3067_, v_stop_boxed_3068_, v_b_3060_, v___y_3061_, v___y_3062_, v___y_3063_, v___y_3064_, v___y_3065_);
lean_dec(v___y_3065_);
lean_dec_ref(v___y_3064_);
lean_dec(v___y_3063_);
lean_dec_ref(v___y_3062_);
lean_dec(v___y_3061_);
lean_dec_ref(v_as_3057_);
return v_res_3069_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg(lean_object* v_values_3070_, lean_object* v_starIdx_3071_, lean_object* v_children_3072_, lean_object* v_entries_3073_, lean_object* v_a_3074_, lean_object* v_a_3075_, lean_object* v_a_3076_, lean_object* v_a_3077_, lean_object* v_a_3078_){
_start:
{
lean_object* v___x_3080_; lean_object* v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; uint8_t v___x_3084_; 
v___x_3080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3080_, 0, v_starIdx_3071_);
lean_ctor_set(v___x_3080_, 1, v_children_3072_);
v___x_3081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3081_, 0, v_values_3070_);
lean_ctor_set(v___x_3081_, 1, v___x_3080_);
v___x_3082_ = lean_unsigned_to_nat(0u);
v___x_3083_ = lean_array_get_size(v_entries_3073_);
v___x_3084_ = lean_nat_dec_lt(v___x_3082_, v___x_3083_);
if (v___x_3084_ == 0)
{
lean_object* v___x_3085_; 
v___x_3085_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3085_, 0, v___x_3081_);
return v___x_3085_;
}
else
{
size_t v___x_3086_; size_t v___x_3087_; lean_object* v___x_3088_; 
v___x_3086_ = ((size_t)0ULL);
v___x_3087_ = lean_usize_of_nat(v___x_3083_);
v___x_3088_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg(v_entries_3073_, v___x_3086_, v___x_3087_, v___x_3081_, v_a_3074_, v_a_3075_, v_a_3076_, v_a_3077_, v_a_3078_);
return v___x_3088_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg___boxed(lean_object* v_values_3089_, lean_object* v_starIdx_3090_, lean_object* v_children_3091_, lean_object* v_entries_3092_, lean_object* v_a_3093_, lean_object* v_a_3094_, lean_object* v_a_3095_, lean_object* v_a_3096_, lean_object* v_a_3097_, lean_object* v_a_3098_){
_start:
{
lean_object* v_res_3099_; 
v_res_3099_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg(v_values_3089_, v_starIdx_3090_, v_children_3091_, v_entries_3092_, v_a_3093_, v_a_3094_, v_a_3095_, v_a_3096_, v_a_3097_);
lean_dec(v_a_3097_);
lean_dec_ref(v_a_3096_);
lean_dec(v_a_3095_);
lean_dec_ref(v_a_3094_);
lean_dec(v_a_3093_);
lean_dec_ref(v_entries_3092_);
return v_res_3099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntries(lean_object* v_00_u03b1_3100_, lean_object* v_values_3101_, lean_object* v_starIdx_3102_, lean_object* v_children_3103_, lean_object* v_entries_3104_, lean_object* v_a_3105_, lean_object* v_a_3106_, lean_object* v_a_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_){
_start:
{
lean_object* v___x_3111_; 
v___x_3111_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg(v_values_3101_, v_starIdx_3102_, v_children_3103_, v_entries_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_, v_a_3109_);
return v___x_3111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalLazyEntries___boxed(lean_object* v_00_u03b1_3112_, lean_object* v_values_3113_, lean_object* v_starIdx_3114_, lean_object* v_children_3115_, lean_object* v_entries_3116_, lean_object* v_a_3117_, lean_object* v_a_3118_, lean_object* v_a_3119_, lean_object* v_a_3120_, lean_object* v_a_3121_, lean_object* v_a_3122_){
_start:
{
lean_object* v_res_3123_; 
v_res_3123_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntries(v_00_u03b1_3112_, v_values_3113_, v_starIdx_3114_, v_children_3115_, v_entries_3116_, v_a_3117_, v_a_3118_, v_a_3119_, v_a_3120_, v_a_3121_);
lean_dec(v_a_3121_);
lean_dec_ref(v_a_3120_);
lean_dec(v_a_3119_);
lean_dec_ref(v_a_3118_);
lean_dec(v_a_3117_);
lean_dec_ref(v_entries_3116_);
return v_res_3123_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0(lean_object* v_00_u03b1_3124_, lean_object* v_as_3125_, size_t v_i_3126_, size_t v_stop_3127_, lean_object* v_b_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_, lean_object* v___y_3133_){
_start:
{
lean_object* v___x_3135_; 
v___x_3135_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___redArg(v_as_3125_, v_i_3126_, v_stop_3127_, v_b_3128_, v___y_3129_, v___y_3130_, v___y_3131_, v___y_3132_, v___y_3133_);
return v___x_3135_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0___boxed(lean_object* v_00_u03b1_3136_, lean_object* v_as_3137_, lean_object* v_i_3138_, lean_object* v_stop_3139_, lean_object* v_b_3140_, lean_object* v___y_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_){
_start:
{
size_t v_i_boxed_3147_; size_t v_stop_boxed_3148_; lean_object* v_res_3149_; 
v_i_boxed_3147_ = lean_unbox_usize(v_i_3138_);
lean_dec(v_i_3138_);
v_stop_boxed_3148_ = lean_unbox_usize(v_stop_3139_);
lean_dec(v_stop_3139_);
v_res_3149_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_evalLazyEntries_spec__0(v_00_u03b1_3136_, v_as_3137_, v_i_boxed_3147_, v_stop_boxed_3148_, v_b_3140_, v___y_3141_, v___y_3142_, v___y_3143_, v___y_3144_, v___y_3145_);
lean_dec(v___y_3145_);
lean_dec_ref(v___y_3144_);
lean_dec(v___y_3143_);
lean_dec_ref(v___y_3142_);
lean_dec(v___y_3141_);
lean_dec_ref(v_as_3137_);
return v_res_3149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalNode___redArg(lean_object* v_c_3150_, lean_object* v_a_3151_, lean_object* v_a_3152_, lean_object* v_a_3153_, lean_object* v_a_3154_, lean_object* v_a_3155_){
_start:
{
lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v_values_3160_; lean_object* v_star_3161_; lean_object* v_children_3162_; lean_object* v_pending_3163_; lean_object* v___x_3165_; uint8_t v_isShared_3166_; uint8_t v_isSharedCheck_3193_; 
v___x_3157_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___closed__0);
v___x_3158_ = lean_st_ref_get(v_a_3151_);
v___x_3159_ = lean_array_get(v___x_3157_, v___x_3158_, v_c_3150_);
lean_dec(v___x_3158_);
v_values_3160_ = lean_ctor_get(v___x_3159_, 0);
v_star_3161_ = lean_ctor_get(v___x_3159_, 1);
v_children_3162_ = lean_ctor_get(v___x_3159_, 2);
v_pending_3163_ = lean_ctor_get(v___x_3159_, 3);
v_isSharedCheck_3193_ = !lean_is_exclusive(v___x_3159_);
if (v_isSharedCheck_3193_ == 0)
{
v___x_3165_ = v___x_3159_;
v_isShared_3166_ = v_isSharedCheck_3193_;
goto v_resetjp_3164_;
}
else
{
lean_inc(v_pending_3163_);
lean_inc(v_children_3162_);
lean_inc(v_star_3161_);
lean_inc(v_values_3160_);
lean_dec(v___x_3159_);
v___x_3165_ = lean_box(0);
v_isShared_3166_ = v_isSharedCheck_3193_;
goto v_resetjp_3164_;
}
v_resetjp_3164_:
{
lean_object* v___x_3167_; lean_object* v___x_3168_; uint8_t v___x_3169_; 
v___x_3167_ = lean_array_get_size(v_pending_3163_);
v___x_3168_ = lean_unsigned_to_nat(0u);
v___x_3169_ = lean_nat_dec_eq(v___x_3167_, v___x_3168_);
if (v___x_3169_ == 0)
{
lean_object* v___x_3170_; lean_object* v___x_3171_; 
v___x_3170_ = l_Lean_Meta_LazyDiscrTree_setTrie___redArg(v_c_3150_, v___x_3157_, v_a_3151_);
lean_dec_ref(v___x_3170_);
v___x_3171_ = l_Lean_Meta_LazyDiscrTree_evalLazyEntries___redArg(v_values_3160_, v_star_3161_, v_children_3162_, v_pending_3163_, v_a_3151_, v_a_3152_, v_a_3153_, v_a_3154_, v_a_3155_);
lean_dec_ref(v_pending_3163_);
if (lean_ptr_tag(v___x_3171_) == 0)
{
lean_object* v_a_3172_; lean_object* v_snd_3173_; lean_object* v_fst_3174_; lean_object* v_fst_3175_; lean_object* v_snd_3176_; lean_object* v___x_3177_; lean_object* v___x_3179_; 
v_a_3172_ = lean_ctor_get(v___x_3171_, 0);
lean_inc(v_a_3172_);
lean_dec_ref_known(v___x_3171_, 1);
v_snd_3173_ = lean_ctor_get(v_a_3172_, 1);
v_fst_3174_ = lean_ctor_get(v_a_3172_, 0);
v_fst_3175_ = lean_ctor_get(v_snd_3173_, 0);
v_snd_3176_ = lean_ctor_get(v_snd_3173_, 1);
v___x_3177_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__3));
lean_inc(v_snd_3176_);
lean_inc(v_fst_3175_);
lean_inc(v_fst_3174_);
if (v_isShared_3166_ == 0)
{
lean_ctor_set(v___x_3165_, 3, v___x_3177_);
lean_ctor_set(v___x_3165_, 2, v_snd_3176_);
lean_ctor_set(v___x_3165_, 1, v_fst_3175_);
lean_ctor_set(v___x_3165_, 0, v_fst_3174_);
v___x_3179_ = v___x_3165_;
goto v_reusejp_3178_;
}
else
{
lean_object* v_reuseFailAlloc_3189_; 
v_reuseFailAlloc_3189_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3189_, 0, v_fst_3174_);
lean_ctor_set(v_reuseFailAlloc_3189_, 1, v_fst_3175_);
lean_ctor_set(v_reuseFailAlloc_3189_, 2, v_snd_3176_);
lean_ctor_set(v_reuseFailAlloc_3189_, 3, v___x_3177_);
v___x_3179_ = v_reuseFailAlloc_3189_;
goto v_reusejp_3178_;
}
v_reusejp_3178_:
{
lean_object* v___x_3180_; lean_object* v___x_3182_; uint8_t v_isShared_3183_; uint8_t v_isSharedCheck_3187_; 
v___x_3180_ = l_Lean_Meta_LazyDiscrTree_setTrie___redArg(v_c_3150_, v___x_3179_, v_a_3151_);
v_isSharedCheck_3187_ = !lean_is_exclusive(v___x_3180_);
if (v_isSharedCheck_3187_ == 0)
{
lean_object* v_unused_3188_; 
v_unused_3188_ = lean_ctor_get(v___x_3180_, 0);
lean_dec(v_unused_3188_);
v___x_3182_ = v___x_3180_;
v_isShared_3183_ = v_isSharedCheck_3187_;
goto v_resetjp_3181_;
}
else
{
lean_dec(v___x_3180_);
v___x_3182_ = lean_box(0);
v_isShared_3183_ = v_isSharedCheck_3187_;
goto v_resetjp_3181_;
}
v_resetjp_3181_:
{
lean_object* v___x_3185_; 
if (v_isShared_3183_ == 0)
{
lean_ctor_set(v___x_3182_, 0, v_a_3172_);
v___x_3185_ = v___x_3182_;
goto v_reusejp_3184_;
}
else
{
lean_object* v_reuseFailAlloc_3186_; 
v_reuseFailAlloc_3186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3186_, 0, v_a_3172_);
v___x_3185_ = v_reuseFailAlloc_3186_;
goto v_reusejp_3184_;
}
v_reusejp_3184_:
{
return v___x_3185_;
}
}
}
}
else
{
lean_del_object(v___x_3165_);
return v___x_3171_;
}
}
else
{
lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; 
lean_del_object(v___x_3165_);
lean_dec_ref(v_pending_3163_);
v___x_3190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3190_, 0, v_star_3161_);
lean_ctor_set(v___x_3190_, 1, v_children_3162_);
v___x_3191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3191_, 0, v_values_3160_);
lean_ctor_set(v___x_3191_, 1, v___x_3190_);
v___x_3192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3192_, 0, v___x_3191_);
return v___x_3192_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalNode___redArg___boxed(lean_object* v_c_3194_, lean_object* v_a_3195_, lean_object* v_a_3196_, lean_object* v_a_3197_, lean_object* v_a_3198_, lean_object* v_a_3199_, lean_object* v_a_3200_){
_start:
{
lean_object* v_res_3201_; 
v_res_3201_ = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_c_3194_, v_a_3195_, v_a_3196_, v_a_3197_, v_a_3198_, v_a_3199_);
lean_dec(v_a_3199_);
lean_dec_ref(v_a_3198_);
lean_dec(v_a_3197_);
lean_dec_ref(v_a_3196_);
lean_dec(v_a_3195_);
lean_dec(v_c_3194_);
return v_res_3201_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalNode(lean_object* v_00_u03b1_3202_, lean_object* v_c_3203_, lean_object* v_a_3204_, lean_object* v_a_3205_, lean_object* v_a_3206_, lean_object* v_a_3207_, lean_object* v_a_3208_){
_start:
{
lean_object* v___x_3210_; 
v___x_3210_ = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_c_3203_, v_a_3204_, v_a_3205_, v_a_3206_, v_a_3207_, v_a_3208_);
return v___x_3210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_evalNode___boxed(lean_object* v_00_u03b1_3211_, lean_object* v_c_3212_, lean_object* v_a_3213_, lean_object* v_a_3214_, lean_object* v_a_3215_, lean_object* v_a_3216_, lean_object* v_a_3217_, lean_object* v_a_3218_){
_start:
{
lean_object* v_res_3219_; 
v_res_3219_ = l_Lean_Meta_LazyDiscrTree_evalNode(v_00_u03b1_3211_, v_c_3212_, v_a_3213_, v_a_3214_, v_a_3215_, v_a_3216_, v_a_3217_);
lean_dec(v_a_3217_);
lean_dec_ref(v_a_3216_);
lean_dec(v_a_3215_);
lean_dec_ref(v_a_3214_);
lean_dec(v_a_3213_);
lean_dec(v_c_3212_);
return v_res_3219_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg(lean_object* v_a_3220_, lean_object* v_fallback_3221_, lean_object* v_x_3222_){
_start:
{
if (!lean_is_scalar(v_x_3222_))
{
lean_object* v_key_3223_; lean_object* v_value_3224_; lean_object* v_tail_3225_; uint8_t v___x_3226_; 
v_key_3223_ = lean_ctor_get(v_x_3222_, 0);
v_value_3224_ = lean_ctor_get(v_x_3222_, 1);
v_tail_3225_ = lean_ctor_get(v_x_3222_, 2);
v___x_3226_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_key_3223_, v_a_3220_);
if (v___x_3226_ == 0)
{
v_x_3222_ = v_tail_3225_;
goto _start;
}
else
{
lean_inc(v_value_3224_);
return v_value_3224_;
}
}
else
{
lean_inc(v_fallback_3221_);
return v_fallback_3221_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg___boxed(lean_object* v_a_3228_, lean_object* v_fallback_3229_, lean_object* v_x_3230_){
_start:
{
lean_object* v_res_3231_; 
v_res_3231_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg(v_a_3228_, v_fallback_3229_, v_x_3230_);
lean_dec(v_x_3230_);
lean_dec(v_fallback_3229_);
lean_dec(v_a_3228_);
return v_res_3231_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(lean_object* v_m_3232_, lean_object* v_a_3233_, lean_object* v_fallback_3234_){
_start:
{
lean_object* v_buckets_3235_; lean_object* v___x_3236_; uint64_t v___x_3237_; uint64_t v___x_3238_; uint64_t v___x_3239_; uint64_t v_fold_3240_; uint64_t v___x_3241_; uint64_t v___x_3242_; uint64_t v___x_3243_; size_t v___x_3244_; size_t v___x_3245_; size_t v___x_3246_; size_t v___x_3247_; size_t v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; 
v_buckets_3235_ = lean_ctor_get(v_m_3232_, 1);
v___x_3236_ = lean_array_get_size(v_buckets_3235_);
v___x_3237_ = l_Lean_Meta_LazyDiscrTree_Key_hash(v_a_3233_);
v___x_3238_ = 32ULL;
v___x_3239_ = lean_uint64_shift_right(v___x_3237_, v___x_3238_);
v_fold_3240_ = lean_uint64_xor(v___x_3237_, v___x_3239_);
v___x_3241_ = 16ULL;
v___x_3242_ = lean_uint64_shift_right(v_fold_3240_, v___x_3241_);
v___x_3243_ = lean_uint64_xor(v_fold_3240_, v___x_3242_);
v___x_3244_ = lean_uint64_to_usize(v___x_3243_);
v___x_3245_ = lean_usize_of_nat(v___x_3236_);
v___x_3246_ = ((size_t)1ULL);
v___x_3247_ = lean_usize_sub(v___x_3245_, v___x_3246_);
v___x_3248_ = lean_usize_land(v___x_3244_, v___x_3247_);
v___x_3249_ = lean_array_uget_borrowed(v_buckets_3235_, v___x_3248_);
v___x_3250_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg(v_a_3233_, v_fallback_3234_, v___x_3249_);
return v___x_3250_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg___boxed(lean_object* v_m_3251_, lean_object* v_a_3252_, lean_object* v_fallback_3253_){
_start:
{
lean_object* v_res_3254_; 
v_res_3254_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_m_3251_, v_a_3252_, v_fallback_3253_);
lean_dec(v_fallback_3253_);
lean_dec(v_a_3252_);
lean_dec_ref(v_m_3251_);
return v_res_3254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeyAux___redArg(lean_object* v_next_3255_, lean_object* v_rest_3256_, lean_object* v_a_3257_, lean_object* v_a_3258_, lean_object* v_a_3259_, lean_object* v_a_3260_, lean_object* v_a_3261_){
_start:
{
lean_object* v___x_3263_; uint8_t v___x_3264_; 
v___x_3263_ = lean_unsigned_to_nat(0u);
v___x_3264_ = lean_nat_dec_eq(v_next_3255_, v___x_3263_);
if (v___x_3264_ == 0)
{
lean_object* v___x_3265_; 
v___x_3265_ = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_next_3255_, v_a_3257_, v_a_3258_, v_a_3259_, v_a_3260_, v_a_3261_);
if (lean_ptr_tag(v___x_3265_) == 0)
{
lean_object* v_a_3266_; lean_object* v___x_3268_; uint8_t v_isShared_3269_; uint8_t v_isSharedCheck_3291_; 
v_a_3266_ = lean_ctor_get(v___x_3265_, 0);
v_isSharedCheck_3291_ = !lean_is_exclusive(v___x_3265_);
if (v_isSharedCheck_3291_ == 0)
{
v___x_3268_ = v___x_3265_;
v_isShared_3269_ = v_isSharedCheck_3291_;
goto v_resetjp_3267_;
}
else
{
lean_inc(v_a_3266_);
lean_dec(v___x_3265_);
v___x_3268_ = lean_box(0);
v_isShared_3269_ = v_isSharedCheck_3291_;
goto v_resetjp_3267_;
}
v_resetjp_3267_:
{
lean_object* v_snd_3270_; 
v_snd_3270_ = lean_ctor_get(v_a_3266_, 1);
lean_inc(v_snd_3270_);
lean_dec(v_a_3266_);
if (!lean_is_scalar(v_rest_3256_))
{
lean_object* v_fst_3282_; lean_object* v_snd_3283_; lean_object* v_head_3284_; lean_object* v_tail_3285_; lean_object* v___x_3286_; uint8_t v___x_3287_; 
lean_del_object(v___x_3268_);
lean_dec(v_next_3255_);
v_fst_3282_ = lean_ctor_get(v_snd_3270_, 0);
lean_inc(v_fst_3282_);
v_snd_3283_ = lean_ctor_get(v_snd_3270_, 1);
lean_inc(v_snd_3283_);
lean_dec(v_snd_3270_);
v_head_3284_ = lean_ctor_get(v_rest_3256_, 0);
v_tail_3285_ = lean_ctor_get(v_rest_3256_, 1);
v___x_3286_ = lean_box(3);
v___x_3287_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_head_3284_, v___x_3286_);
if (v___x_3287_ == 0)
{
lean_object* v___x_3288_; 
lean_dec(v_fst_3282_);
v___x_3288_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_snd_3283_, v_head_3284_, v___x_3263_);
lean_dec(v_snd_3283_);
v_next_3255_ = v___x_3288_;
v_rest_3256_ = v_tail_3285_;
goto _start;
}
else
{
lean_dec(v_snd_3283_);
v_next_3255_ = v_fst_3282_;
v_rest_3256_ = v_tail_3285_;
goto _start;
}
}
else
{
lean_object* v_fst_3271_; lean_object* v_snd_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v___x_3278_; lean_object* v___x_3280_; 
v_fst_3271_ = lean_ctor_get(v_snd_3270_, 0);
lean_inc(v_fst_3271_);
v_snd_3272_ = lean_ctor_get(v_snd_3270_, 1);
lean_inc(v_snd_3272_);
lean_dec(v_snd_3270_);
v___x_3273_ = lean_st_ref_take(v_a_3257_);
v___x_3274_ = lean_box(0);
v___x_3275_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_3276_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3276_, 0, v___x_3275_);
lean_ctor_set(v___x_3276_, 1, v_fst_3271_);
lean_ctor_set(v___x_3276_, 2, v_snd_3272_);
lean_ctor_set(v___x_3276_, 3, v___x_3275_);
v___x_3277_ = lean_array_set(v___x_3273_, v_next_3255_, v___x_3276_);
lean_dec(v_next_3255_);
v___x_3278_ = lean_st_ref_put(v_a_3257_, v___x_3277_);
if (v_isShared_3269_ == 0)
{
lean_ctor_set(v___x_3268_, 0, v___x_3274_);
v___x_3280_ = v___x_3268_;
goto v_reusejp_3279_;
}
else
{
lean_object* v_reuseFailAlloc_3281_; 
v_reuseFailAlloc_3281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3281_, 0, v___x_3274_);
v___x_3280_ = v_reuseFailAlloc_3281_;
goto v_reusejp_3279_;
}
v_reusejp_3279_:
{
return v___x_3280_;
}
}
}
}
else
{
lean_object* v_a_3292_; lean_object* v___x_3294_; uint8_t v_isShared_3295_; uint8_t v_isSharedCheck_3299_; 
lean_dec(v_next_3255_);
v_a_3292_ = lean_ctor_get(v___x_3265_, 0);
v_isSharedCheck_3299_ = !lean_is_exclusive(v___x_3265_);
if (v_isSharedCheck_3299_ == 0)
{
v___x_3294_ = v___x_3265_;
v_isShared_3295_ = v_isSharedCheck_3299_;
goto v_resetjp_3293_;
}
else
{
lean_inc(v_a_3292_);
lean_dec(v___x_3265_);
v___x_3294_ = lean_box(0);
v_isShared_3295_ = v_isSharedCheck_3299_;
goto v_resetjp_3293_;
}
v_resetjp_3293_:
{
lean_object* v___x_3297_; 
if (v_isShared_3295_ == 0)
{
v___x_3297_ = v___x_3294_;
goto v_reusejp_3296_;
}
else
{
lean_object* v_reuseFailAlloc_3298_; 
v_reuseFailAlloc_3298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3298_, 0, v_a_3292_);
v___x_3297_ = v_reuseFailAlloc_3298_;
goto v_reusejp_3296_;
}
v_reusejp_3296_:
{
return v___x_3297_;
}
}
}
}
else
{
lean_object* v___x_3300_; lean_object* v___x_3301_; 
lean_dec(v_next_3255_);
v___x_3300_ = lean_box(0);
v___x_3301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3301_, 0, v___x_3300_);
return v___x_3301_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeyAux___redArg___boxed(lean_object* v_next_3302_, lean_object* v_rest_3303_, lean_object* v_a_3304_, lean_object* v_a_3305_, lean_object* v_a_3306_, lean_object* v_a_3307_, lean_object* v_a_3308_, lean_object* v_a_3309_){
_start:
{
lean_object* v_res_3310_; 
v_res_3310_ = l_Lean_Meta_LazyDiscrTree_dropKeyAux___redArg(v_next_3302_, v_rest_3303_, v_a_3304_, v_a_3305_, v_a_3306_, v_a_3307_, v_a_3308_);
lean_dec(v_a_3308_);
lean_dec_ref(v_a_3307_);
lean_dec(v_a_3306_);
lean_dec_ref(v_a_3305_);
lean_dec(v_a_3304_);
lean_dec(v_rest_3303_);
return v_res_3310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeyAux(lean_object* v_00_u03b1_3311_, lean_object* v_next_3312_, lean_object* v_rest_3313_, lean_object* v_a_3314_, lean_object* v_a_3315_, lean_object* v_a_3316_, lean_object* v_a_3317_, lean_object* v_a_3318_){
_start:
{
lean_object* v___x_3320_; 
v___x_3320_ = l_Lean_Meta_LazyDiscrTree_dropKeyAux___redArg(v_next_3312_, v_rest_3313_, v_a_3314_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
return v___x_3320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeyAux___boxed(lean_object* v_00_u03b1_3321_, lean_object* v_next_3322_, lean_object* v_rest_3323_, lean_object* v_a_3324_, lean_object* v_a_3325_, lean_object* v_a_3326_, lean_object* v_a_3327_, lean_object* v_a_3328_, lean_object* v_a_3329_){
_start:
{
lean_object* v_res_3330_; 
v_res_3330_ = l_Lean_Meta_LazyDiscrTree_dropKeyAux(v_00_u03b1_3321_, v_next_3322_, v_rest_3323_, v_a_3324_, v_a_3325_, v_a_3326_, v_a_3327_, v_a_3328_);
lean_dec(v_a_3328_);
lean_dec_ref(v_a_3327_);
lean_dec(v_a_3326_);
lean_dec_ref(v_a_3325_);
lean_dec(v_a_3324_);
lean_dec(v_rest_3323_);
return v_res_3330_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0(lean_object* v_00_u03b2_3331_, lean_object* v_m_3332_, lean_object* v_a_3333_, lean_object* v_fallback_3334_){
_start:
{
lean_object* v___x_3335_; 
v___x_3335_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_m_3332_, v_a_3333_, v_fallback_3334_);
return v___x_3335_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___boxed(lean_object* v_00_u03b2_3336_, lean_object* v_m_3337_, lean_object* v_a_3338_, lean_object* v_fallback_3339_){
_start:
{
lean_object* v_res_3340_; 
v_res_3340_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0(v_00_u03b2_3336_, v_m_3337_, v_a_3338_, v_fallback_3339_);
lean_dec(v_fallback_3339_);
lean_dec(v_a_3338_);
lean_dec_ref(v_m_3337_);
return v_res_3340_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0(lean_object* v_00_u03b2_3341_, lean_object* v_a_3342_, lean_object* v_fallback_3343_, lean_object* v_x_3344_){
_start:
{
lean_object* v___x_3345_; 
v___x_3345_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___redArg(v_a_3342_, v_fallback_3343_, v_x_3344_);
return v___x_3345_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3346_, lean_object* v_a_3347_, lean_object* v_fallback_3348_, lean_object* v_x_3349_){
_start:
{
lean_object* v_res_3350_; 
v_res_3350_ = l_Std_DHashMap_Internal_AssocList_getD___at___00Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0_spec__0(v_00_u03b2_3346_, v_a_3347_, v_fallback_3348_, v_x_3349_);
lean_dec(v_x_3349_);
lean_dec(v_fallback_3348_);
lean_dec(v_a_3347_);
return v_res_3350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKey___redArg(lean_object* v_t_3351_, lean_object* v_path_3352_, lean_object* v_a_3353_, lean_object* v_a_3354_, lean_object* v_a_3355_, lean_object* v_a_3356_){
_start:
{
if (!lean_is_scalar(v_path_3352_))
{
lean_object* v_head_3359_; lean_object* v_tail_3360_; lean_object* v_roots_3361_; lean_object* v___x_3362_; lean_object* v_idx_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; 
v_head_3359_ = lean_ctor_get(v_path_3352_, 0);
lean_inc(v_head_3359_);
v_tail_3360_ = lean_ctor_get(v_path_3352_, 1);
lean_inc(v_tail_3360_);
lean_dec_ref_known(v_path_3352_, 2);
v_roots_3361_ = lean_ctor_get(v_t_3351_, 1);
v___x_3362_ = lean_unsigned_to_nat(0u);
v_idx_3363_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_roots_3361_, v_head_3359_, v___x_3362_);
lean_dec(v_head_3359_);
v___x_3364_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_dropKeyAux___boxed), 9, 3);
lean_closure_set(v___x_3364_, 0, lean_box(0));
lean_closure_set(v___x_3364_, 1, v_idx_3363_);
lean_closure_set(v___x_3364_, 2, v_tail_3360_);
v___x_3365_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_t_3351_, v___x_3364_, v_a_3353_, v_a_3354_, v_a_3355_, v_a_3356_);
if (lean_ptr_tag(v___x_3365_) == 0)
{
lean_object* v_a_3366_; lean_object* v___x_3368_; uint8_t v_isShared_3369_; uint8_t v_isSharedCheck_3374_; 
v_a_3366_ = lean_ctor_get(v___x_3365_, 0);
v_isSharedCheck_3374_ = !lean_is_exclusive(v___x_3365_);
if (v_isSharedCheck_3374_ == 0)
{
v___x_3368_ = v___x_3365_;
v_isShared_3369_ = v_isSharedCheck_3374_;
goto v_resetjp_3367_;
}
else
{
lean_inc(v_a_3366_);
lean_dec(v___x_3365_);
v___x_3368_ = lean_box(0);
v_isShared_3369_ = v_isSharedCheck_3374_;
goto v_resetjp_3367_;
}
v_resetjp_3367_:
{
lean_object* v_snd_3370_; lean_object* v___x_3372_; 
v_snd_3370_ = lean_ctor_get(v_a_3366_, 1);
lean_inc(v_snd_3370_);
lean_dec(v_a_3366_);
if (v_isShared_3369_ == 0)
{
lean_ctor_set(v___x_3368_, 0, v_snd_3370_);
v___x_3372_ = v___x_3368_;
goto v_reusejp_3371_;
}
else
{
lean_object* v_reuseFailAlloc_3373_; 
v_reuseFailAlloc_3373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3373_, 0, v_snd_3370_);
v___x_3372_ = v_reuseFailAlloc_3373_;
goto v_reusejp_3371_;
}
v_reusejp_3371_:
{
return v___x_3372_;
}
}
}
else
{
lean_object* v_a_3375_; lean_object* v___x_3377_; uint8_t v_isShared_3378_; uint8_t v_isSharedCheck_3382_; 
v_a_3375_ = lean_ctor_get(v___x_3365_, 0);
v_isSharedCheck_3382_ = !lean_is_exclusive(v___x_3365_);
if (v_isSharedCheck_3382_ == 0)
{
v___x_3377_ = v___x_3365_;
v_isShared_3378_ = v_isSharedCheck_3382_;
goto v_resetjp_3376_;
}
else
{
lean_inc(v_a_3375_);
lean_dec(v___x_3365_);
v___x_3377_ = lean_box(0);
v_isShared_3378_ = v_isSharedCheck_3382_;
goto v_resetjp_3376_;
}
v_resetjp_3376_:
{
lean_object* v___x_3380_; 
if (v_isShared_3378_ == 0)
{
v___x_3380_ = v___x_3377_;
goto v_reusejp_3379_;
}
else
{
lean_object* v_reuseFailAlloc_3381_; 
v_reuseFailAlloc_3381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3381_, 0, v_a_3375_);
v___x_3380_ = v_reuseFailAlloc_3381_;
goto v_reusejp_3379_;
}
v_reusejp_3379_:
{
return v___x_3380_;
}
}
}
}
else
{
lean_object* v___x_3358_; 
v___x_3358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3358_, 0, v_t_3351_);
return v___x_3358_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKey___redArg___boxed(lean_object* v_t_3383_, lean_object* v_path_3384_, lean_object* v_a_3385_, lean_object* v_a_3386_, lean_object* v_a_3387_, lean_object* v_a_3388_, lean_object* v_a_3389_){
_start:
{
lean_object* v_res_3390_; 
v_res_3390_ = l_Lean_Meta_LazyDiscrTree_dropKey___redArg(v_t_3383_, v_path_3384_, v_a_3385_, v_a_3386_, v_a_3387_, v_a_3388_);
lean_dec(v_a_3388_);
lean_dec_ref(v_a_3387_);
lean_dec(v_a_3386_);
lean_dec_ref(v_a_3385_);
return v_res_3390_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKey(lean_object* v_00_u03b1_3391_, lean_object* v_t_3392_, lean_object* v_path_3393_, lean_object* v_a_3394_, lean_object* v_a_3395_, lean_object* v_a_3396_, lean_object* v_a_3397_){
_start:
{
lean_object* v___x_3399_; 
v___x_3399_ = l_Lean_Meta_LazyDiscrTree_dropKey___redArg(v_t_3392_, v_path_3393_, v_a_3394_, v_a_3395_, v_a_3396_, v_a_3397_);
return v___x_3399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKey___boxed(lean_object* v_00_u03b1_3400_, lean_object* v_t_3401_, lean_object* v_path_3402_, lean_object* v_a_3403_, lean_object* v_a_3404_, lean_object* v_a_3405_, lean_object* v_a_3406_, lean_object* v_a_3407_){
_start:
{
lean_object* v_res_3408_; 
v_res_3408_ = l_Lean_Meta_LazyDiscrTree_dropKey(v_00_u03b1_3400_, v_t_3401_, v_path_3402_, v_a_3403_, v_a_3404_, v_a_3405_, v_a_3406_);
lean_dec(v_a_3406_);
lean_dec_ref(v_a_3405_);
lean_dec(v_a_3404_);
lean_dec_ref(v_a_3403_);
return v_res_3408_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg(lean_object* v_score_3411_, lean_object* v_e_3412_, lean_object* v_a_3413_){
_start:
{
lean_object* v___x_3414_; uint8_t v___x_3415_; 
v___x_3414_ = lean_array_get_size(v_a_3413_);
v___x_3415_ = lean_nat_dec_lt(v___x_3414_, v_score_3411_);
if (v___x_3415_ == 0)
{
lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; 
v___x_3416_ = lean_unsigned_to_nat(1u);
v___x_3417_ = lean_mk_empty_array_with_capacity(v___x_3416_);
v___x_3418_ = lean_array_push(v___x_3417_, v_e_3412_);
v___x_3419_ = lean_array_push(v_a_3413_, v___x_3418_);
return v___x_3419_;
}
else
{
lean_object* v___x_3420_; lean_object* v___x_3421_; 
v___x_3420_ = ((lean_object*)(l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg___closed__0));
v___x_3421_ = lean_array_push(v_a_3413_, v___x_3420_);
v_a_3413_ = v___x_3421_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg___boxed(lean_object* v_score_3423_, lean_object* v_e_3424_, lean_object* v_a_3425_){
_start:
{
lean_object* v_res_3426_; 
v_res_3426_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg(v_score_3423_, v_e_3424_, v_a_3425_);
lean_dec(v_score_3423_);
return v_res_3426_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop(lean_object* v_00_u03b1_3427_, lean_object* v_score_3428_, lean_object* v_e_3429_, lean_object* v_a_3430_){
_start:
{
lean_object* v___x_3431_; 
v___x_3431_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg(v_score_3428_, v_e_3429_, v_a_3430_);
return v___x_3431_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___boxed(lean_object* v_00_u03b1_3432_, lean_object* v_score_3433_, lean_object* v_e_3434_, lean_object* v_a_3435_){
_start:
{
lean_object* v_res_3436_; 
v_res_3436_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop(v_00_u03b1_3432_, v_score_3433_, v_e_3434_, v_a_3435_);
lean_dec(v_score_3433_);
return v_res_3436_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg(lean_object* v_r_3437_, lean_object* v_score_3438_, lean_object* v_e_3439_){
_start:
{
lean_object* v___x_3440_; lean_object* v___x_3441_; uint8_t v___x_3442_; 
v___x_3440_ = lean_array_get_size(v_e_3439_);
v___x_3441_ = lean_unsigned_to_nat(0u);
v___x_3442_ = lean_nat_dec_eq(v___x_3440_, v___x_3441_);
if (v___x_3442_ == 0)
{
lean_object* v___x_3443_; uint8_t v___x_3444_; 
v___x_3443_ = lean_array_get_size(v_r_3437_);
v___x_3444_ = lean_nat_dec_lt(v_score_3438_, v___x_3443_);
if (v___x_3444_ == 0)
{
lean_object* v___x_3445_; 
v___x_3445_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_MatchResult_push_loop___redArg(v_score_3438_, v_e_3439_, v_r_3437_);
return v___x_3445_;
}
else
{
lean_object* v_xs_3446_; lean_object* v_v_3447_; lean_object* v___x_3448_; lean_object* v_xs_x27_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; 
v_xs_3446_ = lean_ensure_exclusive_array(v_r_3437_);
v_v_3447_ = lean_array_fget_borrowed(v_xs_3446_, v_score_3438_);
v___x_3448_ = lean_box(0);
v_xs_x27_3449_ = lean_array_fset_exclusive_no_dec(v_xs_3446_, v_score_3438_, v___x_3448_);
v___x_3450_ = lean_array_push(v_v_3447_, v_e_3439_);
v___x_3451_ = lean_array_fset(v_xs_x27_3449_, v_score_3438_, v___x_3450_);
return v___x_3451_;
}
}
else
{
lean_dec_ref(v_e_3439_);
return v_r_3437_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg___boxed(lean_object* v_r_3452_, lean_object* v_score_3453_, lean_object* v_e_3454_){
_start:
{
lean_object* v_res_3455_; 
v_res_3455_ = l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg(v_r_3452_, v_score_3453_, v_e_3454_);
lean_dec(v_score_3453_);
return v_res_3455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_push(lean_object* v_00_u03b1_3456_, lean_object* v_r_3457_, lean_object* v_score_3458_, lean_object* v_e_3459_){
_start:
{
lean_object* v___x_3460_; 
v___x_3460_ = l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg(v_r_3457_, v_score_3458_, v_e_3459_);
return v___x_3460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_push___boxed(lean_object* v_00_u03b1_3461_, lean_object* v_r_3462_, lean_object* v_score_3463_, lean_object* v_e_3464_){
_start:
{
lean_object* v_res_3465_; 
v_res_3465_ = l_Lean_Meta_LazyDiscrTree_MatchResult_push(v_00_u03b1_3461_, v_r_3462_, v_score_3463_, v_e_3464_);
lean_dec(v_score_3463_);
return v_res_3465_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg(lean_object* v_as_3466_, size_t v_i_3467_, size_t v_stop_3468_, lean_object* v_b_3469_){
_start:
{
uint8_t v___x_3470_; 
v___x_3470_ = lean_usize_dec_eq(v_i_3467_, v_stop_3468_);
if (v___x_3470_ == 0)
{
lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; size_t v___x_3474_; size_t v___x_3475_; 
v___x_3471_ = lean_array_uget_borrowed(v_as_3466_, v_i_3467_);
v___x_3472_ = lean_array_get_size(v___x_3471_);
v___x_3473_ = lean_nat_add(v_b_3469_, v___x_3472_);
lean_dec(v_b_3469_);
v___x_3474_ = ((size_t)1ULL);
v___x_3475_ = lean_usize_add(v_i_3467_, v___x_3474_);
v_i_3467_ = v___x_3475_;
v_b_3469_ = v___x_3473_;
goto _start;
}
else
{
return v_b_3469_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg___boxed(lean_object* v_as_3477_, lean_object* v_i_3478_, lean_object* v_stop_3479_, lean_object* v_b_3480_){
_start:
{
size_t v_i_boxed_3481_; size_t v_stop_boxed_3482_; lean_object* v_res_3483_; 
v_i_boxed_3481_ = lean_unbox_usize(v_i_3478_);
lean_dec(v_i_3478_);
v_stop_boxed_3482_ = lean_unbox_usize(v_stop_3479_);
lean_dec(v_stop_3479_);
v_res_3483_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg(v_as_3477_, v_i_boxed_3481_, v_stop_boxed_3482_, v_b_3480_);
lean_dec_ref(v_as_3477_);
return v_res_3483_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg(lean_object* v_as_3484_, size_t v_i_3485_, size_t v_stop_3486_, lean_object* v_b_3487_){
_start:
{
lean_object* v___y_3489_; uint8_t v___x_3493_; 
v___x_3493_ = lean_usize_dec_eq(v_i_3485_, v_stop_3486_);
if (v___x_3493_ == 0)
{
lean_object* v___x_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; uint8_t v___x_3497_; 
v___x_3494_ = lean_array_uget_borrowed(v_as_3484_, v_i_3485_);
v___x_3495_ = lean_unsigned_to_nat(0u);
v___x_3496_ = lean_array_get_size(v___x_3494_);
v___x_3497_ = lean_nat_dec_lt(v___x_3495_, v___x_3496_);
if (v___x_3497_ == 0)
{
v___y_3489_ = v_b_3487_;
goto v___jp_3488_;
}
else
{
size_t v___x_3498_; size_t v___x_3499_; lean_object* v___x_3500_; 
v___x_3498_ = ((size_t)0ULL);
v___x_3499_ = lean_usize_of_nat(v___x_3496_);
v___x_3500_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg(v___x_3494_, v___x_3498_, v___x_3499_, v_b_3487_);
v___y_3489_ = v___x_3500_;
goto v___jp_3488_;
}
}
else
{
return v_b_3487_;
}
v___jp_3488_:
{
size_t v___x_3490_; size_t v___x_3491_; 
v___x_3490_ = ((size_t)1ULL);
v___x_3491_ = lean_usize_add(v_i_3485_, v___x_3490_);
v_i_3485_ = v___x_3491_;
v_b_3487_ = v___y_3489_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg___boxed(lean_object* v_as_3501_, lean_object* v_i_3502_, lean_object* v_stop_3503_, lean_object* v_b_3504_){
_start:
{
size_t v_i_boxed_3505_; size_t v_stop_boxed_3506_; lean_object* v_res_3507_; 
v_i_boxed_3505_ = lean_unbox_usize(v_i_3502_);
lean_dec(v_i_3502_);
v_stop_boxed_3506_ = lean_unbox_usize(v_stop_3503_);
lean_dec(v_stop_3503_);
v_res_3507_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg(v_as_3501_, v_i_boxed_3505_, v_stop_boxed_3506_, v_b_3504_);
lean_dec_ref(v_as_3501_);
return v_res_3507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg(lean_object* v_mr_3508_){
_start:
{
lean_object* v___x_3509_; lean_object* v___x_3510_; uint8_t v___x_3511_; 
v___x_3509_ = lean_unsigned_to_nat(0u);
v___x_3510_ = lean_array_get_size(v_mr_3508_);
v___x_3511_ = lean_nat_dec_lt(v___x_3509_, v___x_3510_);
if (v___x_3511_ == 0)
{
return v___x_3509_;
}
else
{
size_t v___x_3512_; size_t v___x_3513_; lean_object* v___x_3514_; 
v___x_3512_ = ((size_t)0ULL);
v___x_3513_ = lean_usize_of_nat(v___x_3510_);
v___x_3514_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg(v_mr_3508_, v___x_3512_, v___x_3513_, v___x_3509_);
return v___x_3514_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg___boxed(lean_object* v_mr_3515_){
_start:
{
lean_object* v_res_3516_; 
v_res_3516_ = l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg(v_mr_3515_);
lean_dec_ref(v_mr_3515_);
return v_res_3516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_size(lean_object* v_00_u03b1_3517_, lean_object* v_mr_3518_){
_start:
{
lean_object* v___x_3519_; 
v___x_3519_ = l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg(v_mr_3518_);
return v___x_3519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_size___boxed(lean_object* v_00_u03b1_3520_, lean_object* v_mr_3521_){
_start:
{
lean_object* v_res_3522_; 
v_res_3522_ = l_Lean_Meta_LazyDiscrTree_MatchResult_size(v_00_u03b1_3520_, v_mr_3521_);
lean_dec_ref(v_mr_3521_);
return v_res_3522_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0(lean_object* v_00_u03b1_3523_, lean_object* v_as_3524_, size_t v_i_3525_, size_t v_stop_3526_, lean_object* v_b_3527_){
_start:
{
lean_object* v___x_3528_; 
v___x_3528_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___redArg(v_as_3524_, v_i_3525_, v_stop_3526_, v_b_3527_);
return v___x_3528_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0___boxed(lean_object* v_00_u03b1_3529_, lean_object* v_as_3530_, lean_object* v_i_3531_, lean_object* v_stop_3532_, lean_object* v_b_3533_){
_start:
{
size_t v_i_boxed_3534_; size_t v_stop_boxed_3535_; lean_object* v_res_3536_; 
v_i_boxed_3534_ = lean_unbox_usize(v_i_3531_);
lean_dec(v_i_3531_);
v_stop_boxed_3535_ = lean_unbox_usize(v_stop_3532_);
lean_dec(v_stop_3532_);
v_res_3536_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__0(v_00_u03b1_3529_, v_as_3530_, v_i_boxed_3534_, v_stop_boxed_3535_, v_b_3533_);
lean_dec_ref(v_as_3530_);
return v_res_3536_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1(lean_object* v_00_u03b1_3537_, lean_object* v_as_3538_, size_t v_i_3539_, size_t v_stop_3540_, lean_object* v_b_3541_){
_start:
{
lean_object* v___x_3542_; 
v___x_3542_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___redArg(v_as_3538_, v_i_3539_, v_stop_3540_, v_b_3541_);
return v___x_3542_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1___boxed(lean_object* v_00_u03b1_3543_, lean_object* v_as_3544_, lean_object* v_i_3545_, lean_object* v_stop_3546_, lean_object* v_b_3547_){
_start:
{
size_t v_i_boxed_3548_; size_t v_stop_boxed_3549_; lean_object* v_res_3550_; 
v_i_boxed_3548_ = lean_unbox_usize(v_i_3545_);
lean_dec(v_i_3545_);
v_stop_boxed_3549_ = lean_unbox_usize(v_stop_3546_);
lean_dec(v_stop_3546_);
v_res_3550_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_size_spec__1(v_00_u03b1_3543_, v_as_3544_, v_i_boxed_3548_, v_stop_boxed_3549_, v_b_3547_);
lean_dec_ref(v_as_3544_);
return v_res_3550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__0(lean_object* v_f_3551_, lean_object* v_j_3552_, lean_object* v_x_3553_){
_start:
{
lean_object* v___x_3554_; 
v___x_3554_ = lean_apply_2(v_f_3551_, v_j_3552_, v_x_3553_);
return v___x_3554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1(lean_object* v___f_3574_, lean_object* v_x1_3575_, lean_object* v_x2_3576_){
_start:
{
lean_object* v___x_3577_; size_t v_sz_3578_; size_t v___x_3579_; lean_object* v___x_3580_; lean_object* v___x_3581_; 
v___x_3577_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__9));
v_sz_3578_ = lean_array_size(v_x2_3576_);
v___x_3579_ = ((size_t)0ULL);
v___x_3580_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3577_, v___f_3574_, v_sz_3578_, v___x_3579_, v_x2_3576_);
v___x_3581_ = l_Array_append___redArg(v_x1_3575_, v___x_3580_);
lean_dec(v___x_3580_);
return v___x_3581_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__2(lean_object* v_n_3582_, lean_object* v_mr_3583_, lean_object* v_f_3584_, lean_object* v_i_3585_, lean_object* v_x_3586_, lean_object* v_r_3587_){
_start:
{
lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v_j_3590_; lean_object* v_b_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; uint8_t v___x_3595_; 
v___x_3588_ = lean_unsigned_to_nat(1u);
v___x_3589_ = lean_nat_sub(v_n_3582_, v___x_3588_);
v_j_3590_ = lean_nat_sub(v___x_3589_, v_i_3585_);
lean_dec(v___x_3589_);
v_b_3591_ = lean_array_fget_borrowed(v_mr_3583_, v_j_3590_);
v___x_3592_ = lean_unsigned_to_nat(0u);
v___x_3593_ = lean_array_get_size(v_b_3591_);
v___x_3594_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__9));
v___x_3595_ = lean_nat_dec_lt(v___x_3592_, v___x_3593_);
if (v___x_3595_ == 0)
{
lean_dec(v_j_3590_);
lean_dec(v_f_3584_);
return v_r_3587_;
}
else
{
lean_object* v___f_3596_; lean_object* v___f_3597_; size_t v___x_3598_; size_t v___x_3599_; lean_object* v___x_3600_; 
v___f_3596_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3596_, 0, v_f_3584_);
lean_closure_set(v___f_3596_, 1, v_j_3590_);
v___f_3597_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1), 3, 1);
lean_closure_set(v___f_3597_, 0, v___f_3596_);
v___x_3598_ = ((size_t)0ULL);
v___x_3599_ = lean_usize_of_nat(v___x_3593_);
lean_inc(v_b_3591_);
v___x_3600_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3594_, v___f_3597_, v_b_3591_, v___x_3598_, v___x_3599_, v_r_3587_);
return v___x_3600_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__2___boxed(lean_object* v_n_3601_, lean_object* v_mr_3602_, lean_object* v_f_3603_, lean_object* v_i_3604_, lean_object* v_x_3605_, lean_object* v_r_3606_){
_start:
{
lean_object* v_res_3607_; 
v_res_3607_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__2(v_n_3601_, v_mr_3602_, v_f_3603_, v_i_3604_, v_x_3605_, v_r_3606_);
lean_dec(v_i_3604_);
lean_dec_ref(v_mr_3602_);
lean_dec(v_n_3601_);
return v_res_3607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg(lean_object* v_mr_3608_, lean_object* v_a_3609_, lean_object* v_f_3610_){
_start:
{
lean_object* v_n_3611_; lean_object* v___f_3612_; lean_object* v___x_3613_; 
v_n_3611_ = lean_array_get_size(v_mr_3608_);
v___f_3612_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__2___boxed), 6, 3);
lean_closure_set(v___f_3612_, 0, v_n_3611_);
lean_closure_set(v___f_3612_, 1, v_mr_3608_);
lean_closure_set(v___f_3612_, 2, v_f_3610_);
v___x_3613_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop(lean_box(0), v_n_3611_, v___f_3612_, v_n_3611_, lean_box(0), v_a_3609_);
return v___x_3613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux(lean_object* v_00_u03b1_3614_, lean_object* v_00_u03b2_3615_, lean_object* v_mr_3616_, lean_object* v_a_3617_, lean_object* v_f_3618_){
_start:
{
lean_object* v___x_3619_; 
v___x_3619_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg(v_mr_3616_, v_a_3617_, v_f_3618_);
return v___x_3619_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg(size_t v_sz_3620_, size_t v_i_3621_, lean_object* v_bs_3622_){
_start:
{
uint8_t v___x_3623_; 
v___x_3623_ = lean_usize_dec_lt(v_i_3621_, v_sz_3620_);
if (v___x_3623_ == 0)
{
return v_bs_3622_;
}
else
{
lean_object* v_v_3624_; lean_object* v___x_3625_; lean_object* v_bs_x27_3626_; size_t v___x_3627_; size_t v___x_3628_; lean_object* v___x_3629_; 
v_v_3624_ = lean_array_uget(v_bs_3622_, v_i_3621_);
v___x_3625_ = lean_unsigned_to_nat(0u);
v_bs_x27_3626_ = lean_array_uset(v_bs_3622_, v_i_3621_, v___x_3625_);
v___x_3627_ = ((size_t)1ULL);
v___x_3628_ = lean_usize_add(v_i_3621_, v___x_3627_);
v___x_3629_ = lean_array_uset(v_bs_x27_3626_, v_i_3621_, v_v_3624_);
v_i_3621_ = v___x_3628_;
v_bs_3622_ = v___x_3629_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg___boxed(lean_object* v_sz_3631_, lean_object* v_i_3632_, lean_object* v_bs_3633_){
_start:
{
size_t v_sz_boxed_3634_; size_t v_i_boxed_3635_; lean_object* v_res_3636_; 
v_sz_boxed_3634_ = lean_unbox_usize(v_sz_3631_);
lean_dec(v_sz_3631_);
v_i_boxed_3635_ = lean_unbox_usize(v_i_3632_);
lean_dec(v_i_3632_);
v_res_3636_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg(v_sz_boxed_3634_, v_i_boxed_3635_, v_bs_3633_);
return v_res_3636_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg(lean_object* v_as_3637_, size_t v_i_3638_, size_t v_stop_3639_, lean_object* v_b_3640_){
_start:
{
uint8_t v___x_3641_; 
v___x_3641_ = lean_usize_dec_eq(v_i_3638_, v_stop_3639_);
if (v___x_3641_ == 0)
{
lean_object* v___x_3642_; size_t v_sz_3643_; size_t v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; size_t v___x_3647_; size_t v___x_3648_; 
v___x_3642_ = lean_array_uget_borrowed(v_as_3637_, v_i_3638_);
v_sz_3643_ = lean_array_size(v___x_3642_);
v___x_3644_ = ((size_t)0ULL);
lean_inc(v___x_3642_);
v___x_3645_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg(v_sz_3643_, v___x_3644_, v___x_3642_);
v___x_3646_ = l_Array_append___redArg(v_b_3640_, v___x_3645_);
lean_dec_ref(v___x_3645_);
v___x_3647_ = ((size_t)1ULL);
v___x_3648_ = lean_usize_add(v_i_3638_, v___x_3647_);
v_i_3638_ = v___x_3648_;
v_b_3640_ = v___x_3646_;
goto _start;
}
else
{
return v_b_3640_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg___boxed(lean_object* v_as_3650_, lean_object* v_i_3651_, lean_object* v_stop_3652_, lean_object* v_b_3653_){
_start:
{
size_t v_i_boxed_3654_; size_t v_stop_boxed_3655_; lean_object* v_res_3656_; 
v_i_boxed_3654_ = lean_unbox_usize(v_i_3651_);
lean_dec(v_i_3651_);
v_stop_boxed_3655_ = lean_unbox_usize(v_stop_3652_);
lean_dec(v_stop_3652_);
v_res_3656_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg(v_as_3650_, v_i_boxed_3654_, v_stop_boxed_3655_, v_b_3653_);
lean_dec_ref(v_as_3650_);
return v_res_3656_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg(lean_object* v_n_3657_, lean_object* v_aa_3658_, lean_object* v_n_3659_, lean_object* v_j_3660_, lean_object* v_a_3661_){
_start:
{
lean_object* v_zero_3662_; uint8_t v_isZero_3663_; 
v_zero_3662_ = lean_unsigned_to_nat(0u);
v_isZero_3663_ = lean_nat_dec_eq(v_j_3660_, v_zero_3662_);
if (v_isZero_3663_ == 1)
{
lean_dec(v_j_3660_);
return v_a_3661_;
}
else
{
lean_object* v_one_3664_; lean_object* v_n_3665_; lean_object* v___x_3666_; lean_object* v___x_3667_; lean_object* v_j_3668_; lean_object* v_b_3669_; lean_object* v___x_3670_; uint8_t v___x_3671_; 
v_one_3664_ = lean_unsigned_to_nat(1u);
v_n_3665_ = lean_nat_sub(v_j_3660_, v_one_3664_);
v___x_3666_ = lean_nat_sub(v_n_3659_, v_j_3660_);
lean_dec(v_j_3660_);
v___x_3667_ = lean_nat_sub(v_n_3657_, v_one_3664_);
v_j_3668_ = lean_nat_sub(v___x_3667_, v___x_3666_);
lean_dec(v___x_3666_);
lean_dec(v___x_3667_);
v_b_3669_ = lean_array_fget_borrowed(v_aa_3658_, v_j_3668_);
lean_dec(v_j_3668_);
v___x_3670_ = lean_array_get_size(v_b_3669_);
v___x_3671_ = lean_nat_dec_lt(v_zero_3662_, v___x_3670_);
if (v___x_3671_ == 0)
{
v_j_3660_ = v_n_3665_;
goto _start;
}
else
{
size_t v___x_3673_; size_t v___x_3674_; lean_object* v___x_3675_; 
v___x_3673_ = ((size_t)0ULL);
v___x_3674_ = lean_usize_of_nat(v___x_3670_);
v___x_3675_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg(v_b_3669_, v___x_3673_, v___x_3674_, v_a_3661_);
v_j_3660_ = v_n_3665_;
v_a_3661_ = v___x_3675_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg___boxed(lean_object* v_n_3677_, lean_object* v_aa_3678_, lean_object* v_n_3679_, lean_object* v_j_3680_, lean_object* v_a_3681_){
_start:
{
lean_object* v_res_3682_; 
v_res_3682_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg(v_n_3677_, v_aa_3678_, v_n_3679_, v_j_3680_, v_a_3681_);
lean_dec(v_n_3679_);
lean_dec_ref(v_aa_3678_);
lean_dec(v_n_3677_);
return v_res_3682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg(lean_object* v_mr_3683_, lean_object* v_a_3684_){
_start:
{
lean_object* v_n_3685_; lean_object* v___x_3686_; 
v_n_3685_ = lean_array_get_size(v_mr_3683_);
v___x_3686_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg(v_n_3685_, v_mr_3683_, v_n_3685_, v_n_3685_, v_a_3684_);
return v___x_3686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg___boxed(lean_object* v_mr_3687_, lean_object* v_a_3688_){
_start:
{
lean_object* v_res_3689_; 
v_res_3689_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg(v_mr_3687_, v_a_3688_);
lean_dec_ref(v_mr_3687_);
return v_res_3689_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults___redArg(lean_object* v_mr_3690_, lean_object* v_a_3691_){
_start:
{
lean_object* v___x_3692_; 
v___x_3692_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg(v_mr_3690_, v_a_3691_);
return v___x_3692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults___redArg___boxed(lean_object* v_mr_3693_, lean_object* v_a_3694_){
_start:
{
lean_object* v_res_3695_; 
v_res_3695_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults___redArg(v_mr_3693_, v_a_3694_);
lean_dec_ref(v_mr_3693_);
return v_res_3695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults(lean_object* v_00_u03b1_3696_, lean_object* v_mr_3697_, lean_object* v_a_3698_){
_start:
{
lean_object* v___x_3699_; 
v___x_3699_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg(v_mr_3697_, v_a_3698_);
return v___x_3699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults___boxed(lean_object* v_00_u03b1_3700_, lean_object* v_mr_3701_, lean_object* v_a_3702_){
_start:
{
lean_object* v_res_3703_; 
v_res_3703_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResults(v_00_u03b1_3700_, v_mr_3701_, v_a_3702_);
lean_dec_ref(v_mr_3701_);
return v_res_3703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0(lean_object* v_00_u03b1_3704_, lean_object* v_mr_3705_, lean_object* v_a_3706_){
_start:
{
lean_object* v___x_3707_; 
v___x_3707_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___redArg(v_mr_3705_, v_a_3706_);
return v___x_3707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0___boxed(lean_object* v_00_u03b1_3708_, lean_object* v_mr_3709_, lean_object* v_a_3710_){
_start:
{
lean_object* v_res_3711_; 
v_res_3711_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0(v_00_u03b1_3708_, v_mr_3709_, v_a_3710_);
lean_dec_ref(v_mr_3709_);
return v_res_3711_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0(lean_object* v_00_u03b1_3712_, size_t v_sz_3713_, size_t v_i_3714_, lean_object* v_bs_3715_){
_start:
{
lean_object* v___x_3716_; 
v___x_3716_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___redArg(v_sz_3713_, v_i_3714_, v_bs_3715_);
return v___x_3716_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3717_, lean_object* v_sz_3718_, lean_object* v_i_3719_, lean_object* v_bs_3720_){
_start:
{
size_t v_sz_boxed_3721_; size_t v_i_boxed_3722_; lean_object* v_res_3723_; 
v_sz_boxed_3721_ = lean_unbox_usize(v_sz_3718_);
lean_dec(v_sz_3718_);
v_i_boxed_3722_ = lean_unbox_usize(v_i_3719_);
lean_dec(v_i_3719_);
v_res_3723_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__0(v_00_u03b1_3717_, v_sz_boxed_3721_, v_i_boxed_3722_, v_bs_3720_);
return v_res_3723_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1(lean_object* v_00_u03b1_3724_, lean_object* v_as_3725_, size_t v_i_3726_, size_t v_stop_3727_, lean_object* v_b_3728_){
_start:
{
lean_object* v___x_3729_; 
v___x_3729_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___redArg(v_as_3725_, v_i_3726_, v_stop_3727_, v_b_3728_);
return v___x_3729_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3730_, lean_object* v_as_3731_, lean_object* v_i_3732_, lean_object* v_stop_3733_, lean_object* v_b_3734_){
_start:
{
size_t v_i_boxed_3735_; size_t v_stop_boxed_3736_; lean_object* v_res_3737_; 
v_i_boxed_3735_ = lean_unbox_usize(v_i_3732_);
lean_dec(v_i_3732_);
v_stop_boxed_3736_ = lean_unbox_usize(v_stop_3733_);
lean_dec(v_stop_3733_);
v_res_3737_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__1(v_00_u03b1_3730_, v_as_3731_, v_i_boxed_3735_, v_stop_boxed_3736_, v_b_3734_);
lean_dec_ref(v_as_3731_);
return v_res_3737_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2(lean_object* v_00_u03b1_3738_, lean_object* v_n_3739_, lean_object* v_aa_3740_, lean_object* v_n_3741_, lean_object* v_j_3742_, lean_object* v_a_3743_, lean_object* v_a_3744_){
_start:
{
lean_object* v___x_3745_; 
v___x_3745_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___redArg(v_n_3739_, v_aa_3740_, v_n_3741_, v_j_3742_, v_a_3744_);
return v___x_3745_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3746_, lean_object* v_n_3747_, lean_object* v_aa_3748_, lean_object* v_n_3749_, lean_object* v_j_3750_, lean_object* v_a_3751_, lean_object* v_a_3752_){
_start:
{
lean_object* v_res_3753_; 
v_res_3753_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResults_spec__0_spec__2(v_00_u03b1_3746_, v_n_3747_, v_aa_3748_, v_n_3749_, v_j_3750_, v_a_3751_, v_a_3752_);
lean_dec(v_n_3749_);
lean_dec_ref(v_aa_3748_);
lean_dec(v_n_3747_);
return v_res_3753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___lam__0(lean_object* v_snd_3761_, lean_object* v___x_3762_, lean_object* v_score_3763_, lean_object* v___x_3764_, lean_object* v_k_3765_, lean_object* v_args_3766_, lean_object* v_cases_3767_){
_start:
{
lean_object* v___x_3768_; 
v___x_3768_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_snd_3761_, v_k_3765_);
if (!lean_is_scalar(v___x_3768_))
{
lean_object* v_val_3769_; lean_object* v___x_3770_; lean_object* v___x_3771_; lean_object* v___x_3772_; lean_object* v___x_3773_; 
v_val_3769_ = lean_ctor_get(v___x_3768_, 0);
lean_inc(v_val_3769_);
lean_dec_ref_known(v___x_3768_, 1);
v___x_3770_ = l_Array_append___redArg(v___x_3762_, v_args_3766_);
v___x_3771_ = lean_nat_add(v_score_3763_, v___x_3764_);
v___x_3772_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3772_, 0, v___x_3770_);
lean_ctor_set(v___x_3772_, 1, v___x_3771_);
lean_ctor_set(v___x_3772_, 2, v_val_3769_);
v___x_3773_ = lean_array_push(v_cases_3767_, v___x_3772_);
return v___x_3773_;
}
else
{
lean_dec_ref(v___x_3762_);
return v_cases_3767_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___lam__0___boxed(lean_object* v_snd_3774_, lean_object* v___x_3775_, lean_object* v_score_3776_, lean_object* v___x_3777_, lean_object* v_k_3778_, lean_object* v_args_3779_, lean_object* v_cases_3780_){
_start:
{
lean_object* v_res_3781_; 
v_res_3781_ = l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___lam__0(v_snd_3774_, v___x_3775_, v_score_3776_, v___x_3777_, v_k_3778_, v_args_3779_, v_cases_3780_);
lean_dec_ref(v_args_3779_);
lean_dec(v_k_3778_);
lean_dec(v___x_3777_);
lean_dec(v_score_3776_);
lean_dec_ref(v_snd_3774_);
return v_res_3781_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(lean_object* v_cases_3782_, lean_object* v_result_3783_, lean_object* v_a_3784_, lean_object* v_a_3785_, lean_object* v_a_3786_, lean_object* v_a_3787_, lean_object* v_a_3788_){
_start:
{
lean_object* v___x_3790_; lean_object* v___x_3791_; uint8_t v___x_3792_; 
v___x_3790_ = lean_array_get_size(v_cases_3782_);
v___x_3791_ = lean_unsigned_to_nat(0u);
v___x_3792_ = lean_nat_dec_eq(v___x_3790_, v___x_3791_);
if (v___x_3792_ == 0)
{
lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v_ca_3796_; lean_object* v_todo_3797_; lean_object* v_score_3798_; lean_object* v_c_3799_; lean_object* v___x_3801_; uint8_t v_isShared_3802_; uint8_t v_isSharedCheck_3865_; 
v___x_3793_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedPartialMatch_default));
v___x_3794_ = lean_unsigned_to_nat(1u);
v___x_3795_ = lean_nat_sub(v___x_3790_, v___x_3794_);
v_ca_3796_ = lean_array_get(v___x_3793_, v_cases_3782_, v___x_3795_);
lean_dec(v___x_3795_);
v_todo_3797_ = lean_ctor_get(v_ca_3796_, 0);
v_score_3798_ = lean_ctor_get(v_ca_3796_, 1);
v_c_3799_ = lean_ctor_get(v_ca_3796_, 2);
v_isSharedCheck_3865_ = !lean_is_exclusive(v_ca_3796_);
if (v_isSharedCheck_3865_ == 0)
{
v___x_3801_ = v_ca_3796_;
v_isShared_3802_ = v_isSharedCheck_3865_;
goto v_resetjp_3800_;
}
else
{
lean_inc(v_c_3799_);
lean_inc(v_score_3798_);
lean_inc(v_todo_3797_);
lean_dec(v_ca_3796_);
v___x_3801_ = lean_box(0);
v_isShared_3802_ = v_isSharedCheck_3865_;
goto v_resetjp_3800_;
}
v_resetjp_3800_:
{
lean_object* v___x_3803_; lean_object* v_cases_3804_; lean_object* v___x_3805_; 
v___x_3803_ = l_Lean_instInhabitedExpr;
v_cases_3804_ = lean_array_pop(v_cases_3782_);
v___x_3805_ = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_c_3799_, v_a_3784_, v_a_3785_, v_a_3786_, v_a_3787_, v_a_3788_);
lean_dec(v_c_3799_);
if (lean_ptr_tag(v___x_3805_) == 0)
{
lean_object* v_a_3806_; lean_object* v___y_3808_; uint8_t v___y_3809_; lean_object* v___y_3810_; lean_object* v___y_3811_; lean_object* v_snd_3834_; lean_object* v_fst_3835_; lean_object* v_fst_3836_; lean_object* v_snd_3837_; lean_object* v___x_3838_; uint8_t v___y_3840_; uint8_t v___x_3850_; 
v_a_3806_ = lean_ctor_get(v___x_3805_, 0);
lean_inc(v_a_3806_);
lean_dec_ref_known(v___x_3805_, 1);
v_snd_3834_ = lean_ctor_get(v_a_3806_, 1);
lean_inc(v_snd_3834_);
v_fst_3835_ = lean_ctor_get(v_a_3806_, 0);
lean_inc(v_fst_3835_);
lean_dec(v_a_3806_);
v_fst_3836_ = lean_ctor_get(v_snd_3834_, 0);
lean_inc(v_fst_3836_);
v_snd_3837_ = lean_ctor_get(v_snd_3834_, 1);
lean_inc(v_snd_3837_);
lean_dec(v_snd_3834_);
v___x_3838_ = lean_array_get_size(v_todo_3797_);
v___x_3850_ = lean_nat_dec_eq(v___x_3838_, v___x_3791_);
if (v___x_3850_ == 0)
{
uint8_t v___x_3851_; 
lean_dec(v_fst_3835_);
v___x_3851_ = lean_nat_dec_eq(v_fst_3836_, v___x_3791_);
if (v___x_3851_ == 0)
{
v___y_3840_ = v___x_3850_;
goto v___jp_3839_;
}
else
{
lean_object* v_size_3852_; uint8_t v___x_3853_; 
v_size_3852_ = lean_ctor_get(v_snd_3837_, 0);
v___x_3853_ = lean_nat_dec_eq(v_size_3852_, v___x_3791_);
if (v___x_3853_ == 0)
{
v___y_3840_ = v___x_3853_;
goto v___jp_3839_;
}
else
{
lean_dec(v_snd_3837_);
lean_dec(v_fst_3836_);
lean_del_object(v___x_3801_);
lean_dec(v_score_3798_);
lean_dec_ref(v_todo_3797_);
v_cases_3782_ = v_cases_3804_;
goto _start;
}
}
}
else
{
lean_object* v___x_3855_; 
lean_dec(v_snd_3837_);
lean_dec(v_fst_3836_);
lean_del_object(v___x_3801_);
lean_dec_ref(v_todo_3797_);
v___x_3855_ = l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg(v_result_3783_, v_score_3798_, v_fst_3835_);
lean_dec(v_score_3798_);
v_cases_3782_ = v_cases_3804_;
v_result_3783_ = v___x_3855_;
goto _start;
}
v___jp_3807_:
{
uint8_t v___x_3812_; lean_object* v___x_3813_; 
v___x_3812_ = 1;
v___x_3813_ = l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(v___y_3810_, v___x_3812_, v___y_3809_, v_a_3785_, v_a_3786_, v_a_3787_, v_a_3788_);
if (lean_ptr_tag(v___x_3813_) == 0)
{
lean_object* v_a_3814_; lean_object* v_fst_3815_; 
v_a_3814_ = lean_ctor_get(v___x_3813_, 0);
lean_inc(v_a_3814_);
lean_dec_ref_known(v___x_3813_, 1);
v_fst_3815_ = lean_ctor_get(v_a_3814_, 0);
lean_inc(v_fst_3815_);
switch(lean_obj_tag(v_fst_3815_))
{
case 3:
{
lean_dec(v_a_3814_);
lean_dec_ref(v___y_3808_);
v_cases_3782_ = v___y_3811_;
goto _start;
}
case 5:
{
lean_object* v_snd_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; 
v_snd_3817_ = lean_ctor_get(v_a_3814_, 1);
lean_inc(v_snd_3817_);
lean_dec(v_a_3814_);
v___x_3818_ = lean_box(4);
v___x_3819_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
lean_inc_ref(v___y_3808_);
v___x_3820_ = lean_apply_3(v___y_3808_, v___x_3818_, v___x_3819_, v___y_3811_);
v___x_3821_ = lean_apply_3(v___y_3808_, v_fst_3815_, v_snd_3817_, v___x_3820_);
v_cases_3782_ = v___x_3821_;
goto _start;
}
default: 
{
lean_object* v_snd_3823_; lean_object* v___x_3824_; 
v_snd_3823_ = lean_ctor_get(v_a_3814_, 1);
lean_inc(v_snd_3823_);
lean_dec(v_a_3814_);
v___x_3824_ = lean_apply_3(v___y_3808_, v_fst_3815_, v_snd_3823_, v___y_3811_);
v_cases_3782_ = v___x_3824_;
goto _start;
}
}
}
else
{
lean_object* v_a_3826_; lean_object* v___x_3828_; uint8_t v_isShared_3829_; uint8_t v_isSharedCheck_3833_; 
lean_dec_ref(v___y_3811_);
lean_dec_ref(v___y_3808_);
lean_dec_ref(v_result_3783_);
v_a_3826_ = lean_ctor_get(v___x_3813_, 0);
v_isSharedCheck_3833_ = !lean_is_exclusive(v___x_3813_);
if (v_isSharedCheck_3833_ == 0)
{
v___x_3828_ = v___x_3813_;
v_isShared_3829_ = v_isSharedCheck_3833_;
goto v_resetjp_3827_;
}
else
{
lean_inc(v_a_3826_);
lean_dec(v___x_3813_);
v___x_3828_ = lean_box(0);
v_isShared_3829_ = v_isSharedCheck_3833_;
goto v_resetjp_3827_;
}
v_resetjp_3827_:
{
lean_object* v___x_3831_; 
if (v_isShared_3829_ == 0)
{
v___x_3831_ = v___x_3828_;
goto v_reusejp_3830_;
}
else
{
lean_object* v_reuseFailAlloc_3832_; 
v_reuseFailAlloc_3832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3832_, 0, v_a_3826_);
v___x_3831_ = v_reuseFailAlloc_3832_;
goto v_reusejp_3830_;
}
v_reusejp_3830_:
{
return v___x_3831_;
}
}
}
}
v___jp_3839_:
{
lean_object* v___x_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; lean_object* v___f_3844_; uint8_t v___x_3845_; 
v___x_3841_ = lean_nat_sub(v___x_3838_, v___x_3794_);
v___x_3842_ = lean_array_get(v___x_3803_, v_todo_3797_, v___x_3841_);
lean_dec(v___x_3841_);
v___x_3843_ = lean_array_pop(v_todo_3797_);
lean_inc(v_score_3798_);
lean_inc_ref(v___x_3843_);
v___f_3844_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___lam__0___boxed), 7, 4);
lean_closure_set(v___f_3844_, 0, v_snd_3837_);
lean_closure_set(v___f_3844_, 1, v___x_3843_);
lean_closure_set(v___f_3844_, 2, v_score_3798_);
lean_closure_set(v___f_3844_, 3, v___x_3794_);
v___x_3845_ = lean_nat_dec_eq(v_fst_3836_, v___x_3791_);
if (v___x_3845_ == 0)
{
lean_object* v___x_3847_; 
if (v_isShared_3802_ == 0)
{
lean_ctor_set(v___x_3801_, 2, v_fst_3836_);
lean_ctor_set(v___x_3801_, 0, v___x_3843_);
v___x_3847_ = v___x_3801_;
goto v_reusejp_3846_;
}
else
{
lean_object* v_reuseFailAlloc_3849_; 
v_reuseFailAlloc_3849_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3849_, 0, v___x_3843_);
lean_ctor_set(v_reuseFailAlloc_3849_, 1, v_score_3798_);
lean_ctor_set(v_reuseFailAlloc_3849_, 2, v_fst_3836_);
v___x_3847_ = v_reuseFailAlloc_3849_;
goto v_reusejp_3846_;
}
v_reusejp_3846_:
{
lean_object* v___x_3848_; 
v___x_3848_ = lean_array_push(v_cases_3804_, v___x_3847_);
v___y_3808_ = v___f_3844_;
v___y_3809_ = v___y_3840_;
v___y_3810_ = v___x_3842_;
v___y_3811_ = v___x_3848_;
goto v___jp_3807_;
}
}
else
{
lean_dec_ref(v___x_3843_);
lean_dec(v_fst_3836_);
lean_del_object(v___x_3801_);
lean_dec(v_score_3798_);
v___y_3808_ = v___f_3844_;
v___y_3809_ = v___y_3840_;
v___y_3810_ = v___x_3842_;
v___y_3811_ = v_cases_3804_;
goto v___jp_3807_;
}
}
}
else
{
lean_object* v_a_3857_; lean_object* v___x_3859_; uint8_t v_isShared_3860_; uint8_t v_isSharedCheck_3864_; 
lean_dec_ref(v_cases_3804_);
lean_del_object(v___x_3801_);
lean_dec(v_score_3798_);
lean_dec_ref(v_todo_3797_);
lean_dec_ref(v_result_3783_);
v_a_3857_ = lean_ctor_get(v___x_3805_, 0);
v_isSharedCheck_3864_ = !lean_is_exclusive(v___x_3805_);
if (v_isSharedCheck_3864_ == 0)
{
v___x_3859_ = v___x_3805_;
v_isShared_3860_ = v_isSharedCheck_3864_;
goto v_resetjp_3858_;
}
else
{
lean_inc(v_a_3857_);
lean_dec(v___x_3805_);
v___x_3859_ = lean_box(0);
v_isShared_3860_ = v_isSharedCheck_3864_;
goto v_resetjp_3858_;
}
v_resetjp_3858_:
{
lean_object* v___x_3862_; 
if (v_isShared_3860_ == 0)
{
v___x_3862_ = v___x_3859_;
goto v_reusejp_3861_;
}
else
{
lean_object* v_reuseFailAlloc_3863_; 
v_reuseFailAlloc_3863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3863_, 0, v_a_3857_);
v___x_3862_ = v_reuseFailAlloc_3863_;
goto v_reusejp_3861_;
}
v_reusejp_3861_:
{
return v___x_3862_;
}
}
}
}
}
else
{
lean_object* v___x_3866_; 
lean_dec_ref(v_cases_3782_);
v___x_3866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3866_, 0, v_result_3783_);
return v___x_3866_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg___boxed(lean_object* v_cases_3867_, lean_object* v_result_3868_, lean_object* v_a_3869_, lean_object* v_a_3870_, lean_object* v_a_3871_, lean_object* v_a_3872_, lean_object* v_a_3873_, lean_object* v_a_3874_){
_start:
{
lean_object* v_res_3875_; 
v_res_3875_ = l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(v_cases_3867_, v_result_3868_, v_a_3869_, v_a_3870_, v_a_3871_, v_a_3872_, v_a_3873_);
lean_dec(v_a_3873_);
lean_dec_ref(v_a_3872_);
lean_dec(v_a_3871_);
lean_dec_ref(v_a_3870_);
lean_dec(v_a_3869_);
return v_res_3875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop(lean_object* v_00_u03b1_3876_, lean_object* v_cases_3877_, lean_object* v_result_3878_, lean_object* v_a_3879_, lean_object* v_a_3880_, lean_object* v_a_3881_, lean_object* v_a_3882_, lean_object* v_a_3883_){
_start:
{
lean_object* v___x_3885_; 
v___x_3885_ = l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(v_cases_3877_, v_result_3878_, v_a_3879_, v_a_3880_, v_a_3881_, v_a_3882_, v_a_3883_);
return v___x_3885_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchLoop___boxed(lean_object* v_00_u03b1_3886_, lean_object* v_cases_3887_, lean_object* v_result_3888_, lean_object* v_a_3889_, lean_object* v_a_3890_, lean_object* v_a_3891_, lean_object* v_a_3892_, lean_object* v_a_3893_, lean_object* v_a_3894_){
_start:
{
lean_object* v_res_3895_; 
v_res_3895_ = l_Lean_Meta_LazyDiscrTree_getMatchLoop(v_00_u03b1_3886_, v_cases_3887_, v_result_3888_, v_a_3889_, v_a_3890_, v_a_3891_, v_a_3892_, v_a_3893_);
lean_dec(v_a_3893_);
lean_dec_ref(v_a_3892_);
lean_dec(v_a_3891_);
lean_dec_ref(v_a_3890_);
lean_dec(v_a_3889_);
return v_res_3895_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult___redArg(lean_object* v_root_3898_, lean_object* v_a_3899_, lean_object* v_a_3900_, lean_object* v_a_3901_, lean_object* v_a_3902_, lean_object* v_a_3903_){
_start:
{
lean_object* v___x_3905_; lean_object* v___x_3906_; 
v___x_3905_ = lean_box(3);
v___x_3906_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_root_3898_, v___x_3905_);
if (!lean_is_scalar(v___x_3906_))
{
lean_object* v_val_3909_; lean_object* v___x_3910_; 
v_val_3909_ = lean_ctor_get(v___x_3906_, 0);
lean_inc(v_val_3909_);
lean_dec_ref_known(v___x_3906_, 1);
v___x_3910_ = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_val_3909_, v_a_3899_, v_a_3900_, v_a_3901_, v_a_3902_, v_a_3903_);
lean_dec(v_val_3909_);
if (lean_ptr_tag(v___x_3910_) == 0)
{
lean_object* v_a_3911_; lean_object* v___x_3913_; uint8_t v_isShared_3914_; uint8_t v_isSharedCheck_3922_; 
v_a_3911_ = lean_ctor_get(v___x_3910_, 0);
v_isSharedCheck_3922_ = !lean_is_exclusive(v___x_3910_);
if (v_isSharedCheck_3922_ == 0)
{
v___x_3913_ = v___x_3910_;
v_isShared_3914_ = v_isSharedCheck_3922_;
goto v_resetjp_3912_;
}
else
{
lean_inc(v_a_3911_);
lean_dec(v___x_3910_);
v___x_3913_ = lean_box(0);
v_isShared_3914_ = v_isSharedCheck_3922_;
goto v_resetjp_3912_;
}
v_resetjp_3912_:
{
lean_object* v_fst_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3920_; 
v_fst_3915_ = lean_ctor_get(v_a_3911_, 0);
lean_inc(v_fst_3915_);
lean_dec(v_a_3911_);
v___x_3916_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___closed__0));
v___x_3917_ = lean_unsigned_to_nat(1u);
v___x_3918_ = l_Lean_Meta_LazyDiscrTree_MatchResult_push___redArg(v___x_3916_, v___x_3917_, v_fst_3915_);
if (v_isShared_3914_ == 0)
{
lean_ctor_set(v___x_3913_, 0, v___x_3918_);
v___x_3920_ = v___x_3913_;
goto v_reusejp_3919_;
}
else
{
lean_object* v_reuseFailAlloc_3921_; 
v_reuseFailAlloc_3921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3921_, 0, v___x_3918_);
v___x_3920_ = v_reuseFailAlloc_3921_;
goto v_reusejp_3919_;
}
v_reusejp_3919_:
{
return v___x_3920_;
}
}
}
else
{
lean_object* v_a_3923_; lean_object* v___x_3925_; uint8_t v_isShared_3926_; uint8_t v_isSharedCheck_3930_; 
v_a_3923_ = lean_ctor_get(v___x_3910_, 0);
v_isSharedCheck_3930_ = !lean_is_exclusive(v___x_3910_);
if (v_isSharedCheck_3930_ == 0)
{
v___x_3925_ = v___x_3910_;
v_isShared_3926_ = v_isSharedCheck_3930_;
goto v_resetjp_3924_;
}
else
{
lean_inc(v_a_3923_);
lean_dec(v___x_3910_);
v___x_3925_ = lean_box(0);
v_isShared_3926_ = v_isSharedCheck_3930_;
goto v_resetjp_3924_;
}
v_resetjp_3924_:
{
lean_object* v___x_3928_; 
if (v_isShared_3926_ == 0)
{
v___x_3928_ = v___x_3925_;
goto v_reusejp_3927_;
}
else
{
lean_object* v_reuseFailAlloc_3929_; 
v_reuseFailAlloc_3929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3929_, 0, v_a_3923_);
v___x_3928_ = v_reuseFailAlloc_3929_;
goto v_reusejp_3927_;
}
v_reusejp_3927_:
{
return v___x_3928_;
}
}
}
}
else
{
lean_object* v___x_3907_; lean_object* v___x_3908_; 
v___x_3907_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___closed__0));
v___x_3908_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3908_, 0, v___x_3907_);
return v___x_3908_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult___redArg___boxed(lean_object* v_root_3931_, lean_object* v_a_3932_, lean_object* v_a_3933_, lean_object* v_a_3934_, lean_object* v_a_3935_, lean_object* v_a_3936_, lean_object* v_a_3937_){
_start:
{
lean_object* v_res_3938_; 
v_res_3938_ = l_Lean_Meta_LazyDiscrTree_getStarResult___redArg(v_root_3931_, v_a_3932_, v_a_3933_, v_a_3934_, v_a_3935_, v_a_3936_);
lean_dec(v_a_3936_);
lean_dec_ref(v_a_3935_);
lean_dec(v_a_3934_);
lean_dec_ref(v_a_3933_);
lean_dec(v_a_3932_);
lean_dec_ref(v_root_3931_);
return v_res_3938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult(lean_object* v_00_u03b1_3939_, lean_object* v_root_3940_, lean_object* v_a_3941_, lean_object* v_a_3942_, lean_object* v_a_3943_, lean_object* v_a_3944_, lean_object* v_a_3945_){
_start:
{
lean_object* v___x_3947_; 
v___x_3947_ = l_Lean_Meta_LazyDiscrTree_getStarResult___redArg(v_root_3940_, v_a_3941_, v_a_3942_, v_a_3943_, v_a_3944_, v_a_3945_);
return v___x_3947_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getStarResult___boxed(lean_object* v_00_u03b1_3948_, lean_object* v_root_3949_, lean_object* v_a_3950_, lean_object* v_a_3951_, lean_object* v_a_3952_, lean_object* v_a_3953_, lean_object* v_a_3954_, lean_object* v_a_3955_){
_start:
{
lean_object* v_res_3956_; 
v_res_3956_ = l_Lean_Meta_LazyDiscrTree_getStarResult(v_00_u03b1_3948_, v_root_3949_, v_a_3950_, v_a_3951_, v_a_3952_, v_a_3953_, v_a_3954_);
lean_dec(v_a_3954_);
lean_dec_ref(v_a_3953_);
lean_dec(v_a_3952_);
lean_dec_ref(v_a_3951_);
lean_dec(v_a_3950_);
lean_dec_ref(v_root_3949_);
return v_res_3956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushRootCase(lean_object* v_r_3957_, lean_object* v_k_3958_, lean_object* v_args_3959_, lean_object* v_cases_3960_){
_start:
{
lean_object* v___x_3961_; 
v___x_3961_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_r_3957_, v_k_3958_);
if (!lean_is_scalar(v___x_3961_))
{
lean_object* v_val_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; 
v_val_3962_ = lean_ctor_get(v___x_3961_, 0);
lean_inc(v_val_3962_);
lean_dec_ref_known(v___x_3961_, 1);
v___x_3963_ = lean_unsigned_to_nat(1u);
v___x_3964_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3964_, 0, v_args_3959_);
lean_ctor_set(v___x_3964_, 1, v___x_3963_);
lean_ctor_set(v___x_3964_, 2, v_val_3962_);
v___x_3965_ = lean_array_push(v_cases_3960_, v___x_3964_);
return v___x_3965_;
}
else
{
lean_dec_ref(v_args_3959_);
return v_cases_3960_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_pushRootCase___boxed(lean_object* v_r_3966_, lean_object* v_k_3967_, lean_object* v_args_3968_, lean_object* v_cases_3969_){
_start:
{
lean_object* v_res_3970_; 
v_res_3970_ = l_Lean_Meta_LazyDiscrTree_pushRootCase(v_r_3966_, v_k_3967_, v_args_3968_, v_cases_3969_);
lean_dec(v_k_3967_);
lean_dec_ref(v_r_3966_);
return v_res_3970_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg(lean_object* v_root_3973_, lean_object* v_e_3974_, lean_object* v_a_3975_, lean_object* v_a_3976_, lean_object* v_a_3977_, lean_object* v_a_3978_, lean_object* v_a_3979_){
_start:
{
lean_object* v___x_3981_; 
v___x_3981_ = l_Lean_Meta_LazyDiscrTree_getStarResult___redArg(v_root_3973_, v_a_3975_, v_a_3976_, v_a_3977_, v_a_3978_, v_a_3979_);
if (lean_ptr_tag(v___x_3981_) == 0)
{
lean_object* v_a_3982_; uint8_t v___x_3983_; lean_object* v___x_3984_; 
v_a_3982_ = lean_ctor_get(v___x_3981_, 0);
lean_inc(v_a_3982_);
lean_dec_ref_known(v___x_3981_, 1);
v___x_3983_ = 1;
v___x_3984_ = l_Lean_Meta_LazyDiscrTree_MatchClone_getKeyArgs(v_e_3974_, v___x_3983_, v___x_3983_, v_a_3976_, v_a_3977_, v_a_3978_, v_a_3979_);
if (lean_ptr_tag(v___x_3984_) == 0)
{
lean_object* v_a_3985_; lean_object* v_fst_3986_; 
v_a_3985_ = lean_ctor_get(v___x_3984_, 0);
lean_inc(v_a_3985_);
lean_dec_ref_known(v___x_3984_, 1);
v_fst_3986_ = lean_ctor_get(v_a_3985_, 0);
lean_inc(v_fst_3986_);
switch(lean_obj_tag(v_fst_3986_))
{
case 3:
{
lean_object* v___x_3987_; lean_object* v___x_3988_; 
lean_dec(v_a_3985_);
v___x_3987_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___closed__0));
v___x_3988_ = l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(v___x_3987_, v_a_3982_, v_a_3975_, v_a_3976_, v_a_3977_, v_a_3978_, v_a_3979_);
return v___x_3988_;
}
case 5:
{
lean_object* v_snd_3989_; lean_object* v___x_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; 
v_snd_3989_ = lean_ctor_get(v_a_3985_, 1);
lean_inc(v_snd_3989_);
lean_dec(v_a_3985_);
v___x_3990_ = lean_box(4);
v___x_3991_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Meta_LazyDiscrTree_MatchClone_elimLooseBVarsByBeta_spec__0_spec__0___lam__1___closed__0));
v___x_3992_ = l_Lean_Meta_LazyDiscrTree_pushRootCase(v_root_3973_, v___x_3990_, v___x_3991_, v___x_3991_);
v___x_3993_ = l_Lean_Meta_LazyDiscrTree_pushRootCase(v_root_3973_, v_fst_3986_, v_snd_3989_, v___x_3992_);
v___x_3994_ = l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(v___x_3993_, v_a_3982_, v_a_3975_, v_a_3976_, v_a_3977_, v_a_3978_, v_a_3979_);
return v___x_3994_;
}
default: 
{
lean_object* v_snd_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; lean_object* v___x_3998_; 
v_snd_3995_ = lean_ctor_get(v_a_3985_, 1);
lean_inc(v_snd_3995_);
lean_dec(v_a_3985_);
v___x_3996_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___closed__0));
v___x_3997_ = l_Lean_Meta_LazyDiscrTree_pushRootCase(v_root_3973_, v_fst_3986_, v_snd_3995_, v___x_3996_);
lean_dec(v_fst_3986_);
v___x_3998_ = l_Lean_Meta_LazyDiscrTree_getMatchLoop___redArg(v___x_3997_, v_a_3982_, v_a_3975_, v_a_3976_, v_a_3977_, v_a_3978_, v_a_3979_);
return v___x_3998_;
}
}
}
else
{
lean_object* v_a_3999_; lean_object* v___x_4001_; uint8_t v_isShared_4002_; uint8_t v_isSharedCheck_4006_; 
lean_dec(v_a_3982_);
v_a_3999_ = lean_ctor_get(v___x_3984_, 0);
v_isSharedCheck_4006_ = !lean_is_exclusive(v___x_3984_);
if (v_isSharedCheck_4006_ == 0)
{
v___x_4001_ = v___x_3984_;
v_isShared_4002_ = v_isSharedCheck_4006_;
goto v_resetjp_4000_;
}
else
{
lean_inc(v_a_3999_);
lean_dec(v___x_3984_);
v___x_4001_ = lean_box(0);
v_isShared_4002_ = v_isSharedCheck_4006_;
goto v_resetjp_4000_;
}
v_resetjp_4000_:
{
lean_object* v___x_4004_; 
if (v_isShared_4002_ == 0)
{
v___x_4004_ = v___x_4001_;
goto v_reusejp_4003_;
}
else
{
lean_object* v_reuseFailAlloc_4005_; 
v_reuseFailAlloc_4005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4005_, 0, v_a_3999_);
v___x_4004_ = v_reuseFailAlloc_4005_;
goto v_reusejp_4003_;
}
v_reusejp_4003_:
{
return v___x_4004_;
}
}
}
}
else
{
lean_dec_ref(v_e_3974_);
return v___x_3981_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg___boxed(lean_object* v_root_4007_, lean_object* v_e_4008_, lean_object* v_a_4009_, lean_object* v_a_4010_, lean_object* v_a_4011_, lean_object* v_a_4012_, lean_object* v_a_4013_, lean_object* v_a_4014_){
_start:
{
lean_object* v_res_4015_; 
v_res_4015_ = l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg(v_root_4007_, v_e_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_, v_a_4013_);
lean_dec(v_a_4013_);
lean_dec_ref(v_a_4012_);
lean_dec(v_a_4011_);
lean_dec_ref(v_a_4010_);
lean_dec(v_a_4009_);
lean_dec_ref(v_root_4007_);
return v_res_4015_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore(lean_object* v_00_u03b1_4016_, lean_object* v_root_4017_, lean_object* v_e_4018_, lean_object* v_a_4019_, lean_object* v_a_4020_, lean_object* v_a_4021_, lean_object* v_a_4022_, lean_object* v_a_4023_){
_start:
{
lean_object* v___x_4025_; 
v___x_4025_ = l_Lean_Meta_LazyDiscrTree_getMatchCore___redArg(v_root_4017_, v_e_4018_, v_a_4019_, v_a_4020_, v_a_4021_, v_a_4022_, v_a_4023_);
return v___x_4025_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatchCore___boxed(lean_object* v_00_u03b1_4026_, lean_object* v_root_4027_, lean_object* v_e_4028_, lean_object* v_a_4029_, lean_object* v_a_4030_, lean_object* v_a_4031_, lean_object* v_a_4032_, lean_object* v_a_4033_, lean_object* v_a_4034_){
_start:
{
lean_object* v_res_4035_; 
v_res_4035_ = l_Lean_Meta_LazyDiscrTree_getMatchCore(v_00_u03b1_4026_, v_root_4027_, v_e_4028_, v_a_4029_, v_a_4030_, v_a_4031_, v_a_4032_, v_a_4033_);
lean_dec(v_a_4033_);
lean_dec_ref(v_a_4032_);
lean_dec(v_a_4031_);
lean_dec_ref(v_a_4030_);
lean_dec(v_a_4029_);
lean_dec_ref(v_root_4027_);
return v_res_4035_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatch___redArg(lean_object* v_d_4036_, lean_object* v_e_4037_, lean_object* v_a_4038_, lean_object* v_a_4039_, lean_object* v_a_4040_, lean_object* v_a_4041_){
_start:
{
lean_object* v___y_4044_; lean_object* v_roots_4061_; lean_object* v___x_4062_; uint8_t v_transparency_4063_; lean_object* v___x_4064_; uint8_t v___x_4065_; uint8_t v___x_4066_; 
v_roots_4061_ = lean_ctor_get(v_d_4036_, 1);
v___x_4062_ = l_Lean_Meta_Context_config(v_a_4038_);
v_transparency_4063_ = lean_ctor_get_uint8(v___x_4062_, 9);
lean_dec_ref(v___x_4062_);
lean_inc_ref(v_roots_4061_);
v___x_4064_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_getMatchCore___boxed), 9, 3);
lean_closure_set(v___x_4064_, 0, lean_box(0));
lean_closure_set(v___x_4064_, 1, v_roots_4061_);
lean_closure_set(v___x_4064_, 2, v_e_4037_);
v___x_4065_ = 2;
v___x_4066_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_4063_, v___x_4065_);
if (v___x_4066_ == 0)
{
lean_object* v_keyedConfig_4067_; uint8_t v_trackZetaDelta_4068_; lean_object* v_zetaDeltaSet_4069_; lean_object* v_lctx_4070_; lean_object* v_localInstances_4071_; lean_object* v_defEqCtx_x3f_4072_; lean_object* v_synthPendingDepth_4073_; lean_object* v_customCanUnfoldPredicate_x3f_4074_; uint8_t v_univApprox_4075_; uint8_t v_inTypeClassResolution_4076_; uint8_t v_cacheInferType_4077_; lean_object* v___x_4078_; lean_object* v___x_4079_; lean_object* v___x_4080_; 
v_keyedConfig_4067_ = lean_ctor_get(v_a_4038_, 0);
v_trackZetaDelta_4068_ = lean_ctor_get_uint8(v_a_4038_, sizeof(void*)*7);
v_zetaDeltaSet_4069_ = lean_ctor_get(v_a_4038_, 1);
v_lctx_4070_ = lean_ctor_get(v_a_4038_, 2);
v_localInstances_4071_ = lean_ctor_get(v_a_4038_, 3);
v_defEqCtx_x3f_4072_ = lean_ctor_get(v_a_4038_, 4);
v_synthPendingDepth_4073_ = lean_ctor_get(v_a_4038_, 5);
v_customCanUnfoldPredicate_x3f_4074_ = lean_ctor_get(v_a_4038_, 6);
v_univApprox_4075_ = lean_ctor_get_uint8(v_a_4038_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_4076_ = lean_ctor_get_uint8(v_a_4038_, sizeof(void*)*7 + 2);
v_cacheInferType_4077_ = lean_ctor_get_uint8(v_a_4038_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_4067_);
v___x_4078_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_4065_, v_keyedConfig_4067_);
lean_inc(v_customCanUnfoldPredicate_x3f_4074_);
lean_inc(v_synthPendingDepth_4073_);
lean_inc(v_defEqCtx_x3f_4072_);
lean_inc_ref(v_localInstances_4071_);
lean_inc_ref(v_lctx_4070_);
lean_inc(v_zetaDeltaSet_4069_);
v___x_4079_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4079_, 0, v___x_4078_);
lean_ctor_set(v___x_4079_, 1, v_zetaDeltaSet_4069_);
lean_ctor_set(v___x_4079_, 2, v_lctx_4070_);
lean_ctor_set(v___x_4079_, 3, v_localInstances_4071_);
lean_ctor_set(v___x_4079_, 4, v_defEqCtx_x3f_4072_);
lean_ctor_set(v___x_4079_, 5, v_synthPendingDepth_4073_);
lean_ctor_set(v___x_4079_, 6, v_customCanUnfoldPredicate_x3f_4074_);
lean_ctor_set_uint8(v___x_4079_, sizeof(void*)*7, v_trackZetaDelta_4068_);
lean_ctor_set_uint8(v___x_4079_, sizeof(void*)*7 + 1, v_univApprox_4075_);
lean_ctor_set_uint8(v___x_4079_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4076_);
lean_ctor_set_uint8(v___x_4079_, sizeof(void*)*7 + 3, v_cacheInferType_4077_);
v___x_4080_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_d_4036_, v___x_4064_, v___x_4079_, v_a_4039_, v_a_4040_, v_a_4041_);
lean_dec_ref_known(v___x_4079_, 7);
v___y_4044_ = v___x_4080_;
goto v___jp_4043_;
}
else
{
lean_object* v___x_4081_; 
v___x_4081_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_d_4036_, v___x_4064_, v_a_4038_, v_a_4039_, v_a_4040_, v_a_4041_);
v___y_4044_ = v___x_4081_;
goto v___jp_4043_;
}
v___jp_4043_:
{
if (lean_ptr_tag(v___y_4044_) == 0)
{
lean_object* v_a_4045_; lean_object* v___x_4047_; uint8_t v_isShared_4048_; uint8_t v_isSharedCheck_4052_; 
v_a_4045_ = lean_ctor_get(v___y_4044_, 0);
v_isSharedCheck_4052_ = !lean_is_exclusive(v___y_4044_);
if (v_isSharedCheck_4052_ == 0)
{
v___x_4047_ = v___y_4044_;
v_isShared_4048_ = v_isSharedCheck_4052_;
goto v_resetjp_4046_;
}
else
{
lean_inc(v_a_4045_);
lean_dec(v___y_4044_);
v___x_4047_ = lean_box(0);
v_isShared_4048_ = v_isSharedCheck_4052_;
goto v_resetjp_4046_;
}
v_resetjp_4046_:
{
lean_object* v___x_4050_; 
if (v_isShared_4048_ == 0)
{
v___x_4050_ = v___x_4047_;
goto v_reusejp_4049_;
}
else
{
lean_object* v_reuseFailAlloc_4051_; 
v_reuseFailAlloc_4051_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4051_, 0, v_a_4045_);
v___x_4050_ = v_reuseFailAlloc_4051_;
goto v_reusejp_4049_;
}
v_reusejp_4049_:
{
return v___x_4050_;
}
}
}
else
{
lean_object* v_a_4053_; lean_object* v___x_4055_; uint8_t v_isShared_4056_; uint8_t v_isSharedCheck_4060_; 
v_a_4053_ = lean_ctor_get(v___y_4044_, 0);
v_isSharedCheck_4060_ = !lean_is_exclusive(v___y_4044_);
if (v_isSharedCheck_4060_ == 0)
{
v___x_4055_ = v___y_4044_;
v_isShared_4056_ = v_isSharedCheck_4060_;
goto v_resetjp_4054_;
}
else
{
lean_inc(v_a_4053_);
lean_dec(v___y_4044_);
v___x_4055_ = lean_box(0);
v_isShared_4056_ = v_isSharedCheck_4060_;
goto v_resetjp_4054_;
}
v_resetjp_4054_:
{
lean_object* v___x_4058_; 
if (v_isShared_4056_ == 0)
{
v___x_4058_ = v___x_4055_;
goto v_reusejp_4057_;
}
else
{
lean_object* v_reuseFailAlloc_4059_; 
v_reuseFailAlloc_4059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4059_, 0, v_a_4053_);
v___x_4058_ = v_reuseFailAlloc_4059_;
goto v_reusejp_4057_;
}
v_reusejp_4057_:
{
return v___x_4058_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatch___redArg___boxed(lean_object* v_d_4082_, lean_object* v_e_4083_, lean_object* v_a_4084_, lean_object* v_a_4085_, lean_object* v_a_4086_, lean_object* v_a_4087_, lean_object* v_a_4088_){
_start:
{
lean_object* v_res_4089_; 
v_res_4089_ = l_Lean_Meta_LazyDiscrTree_getMatch___redArg(v_d_4082_, v_e_4083_, v_a_4084_, v_a_4085_, v_a_4086_, v_a_4087_);
lean_dec(v_a_4087_);
lean_dec_ref(v_a_4086_);
lean_dec(v_a_4085_);
lean_dec_ref(v_a_4084_);
return v_res_4089_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatch(lean_object* v_00_u03b1_4090_, lean_object* v_d_4091_, lean_object* v_e_4092_, lean_object* v_a_4093_, lean_object* v_a_4094_, lean_object* v_a_4095_, lean_object* v_a_4096_){
_start:
{
lean_object* v___x_4098_; 
v___x_4098_ = l_Lean_Meta_LazyDiscrTree_getMatch___redArg(v_d_4091_, v_e_4092_, v_a_4093_, v_a_4094_, v_a_4095_, v_a_4096_);
return v___x_4098_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getMatch___boxed(lean_object* v_00_u03b1_4099_, lean_object* v_d_4100_, lean_object* v_e_4101_, lean_object* v_a_4102_, lean_object* v_a_4103_, lean_object* v_a_4104_, lean_object* v_a_4105_, lean_object* v_a_4106_){
_start:
{
lean_object* v_res_4107_; 
v_res_4107_ = l_Lean_Meta_LazyDiscrTree_getMatch(v_00_u03b1_4099_, v_d_4100_, v_e_4101_, v_a_4102_, v_a_4103_, v_a_4104_, v_a_4105_);
lean_dec(v_a_4105_);
lean_dec_ref(v_a_4104_);
lean_dec(v_a_4103_);
lean_dec_ref(v_a_4102_);
return v_res_4107_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1(void){
_start:
{
lean_object* v___x_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; 
v___x_4110_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__0));
v___x_4111_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_4112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4112_, 0, v___x_4111_);
lean_ctor_set(v___x_4112_, 1, v___x_4110_);
return v___x_4112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg(){
_start:
{
lean_object* v___x_4114_; 
v___x_4114_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1);
return v___x_4114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___boxed(lean_object* v___dummy_4115_){
_start:
{
lean_object* v_res_4116_; 
v_res_4116_ = l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg();
return v_res_4116_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0(void){
_start:
{
lean_object* v___x_4117_; 
v___x_4117_ = l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg();
return v___x_4117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default(lean_object* v_00_u03b1_4118_){
_start:
{
lean_object* v___x_4119_; 
v___x_4119_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0);
return v___x_4119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree___redArg(){
_start:
{
lean_object* v___x_4121_; 
v___x_4121_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0);
return v___x_4121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree___redArg___boxed(lean_object* v___dummy_4122_){
_start:
{
lean_object* v_res_4123_; 
v_res_4123_ = l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree___redArg();
return v_res_4123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree(lean_object* v_a_4124_){
_start:
{
lean_object* v___x_4125_; 
v___x_4125_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___closed__0);
return v___x_4125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt___redArg(lean_object* v_d_4126_, lean_object* v_k_4127_, lean_object* v_f_4128_){
_start:
{
lean_object* v_roots_4129_; lean_object* v_tries_4130_; lean_object* v___x_4131_; 
v_roots_4129_ = lean_ctor_get(v_d_4126_, 0);
v_tries_4130_ = lean_ctor_get(v_d_4126_, 1);
v___x_4131_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__1___redArg(v_roots_4129_, v_k_4127_);
if (!lean_is_scalar(v___x_4131_))
{
lean_object* v_val_4146_; lean_object* v___x_4147_; uint8_t v___x_4148_; 
lean_dec(v_k_4127_);
v_val_4146_ = lean_ctor_get(v___x_4131_, 0);
lean_inc(v_val_4146_);
lean_dec_ref_known(v___x_4131_, 1);
v___x_4147_ = lean_array_get_size(v_tries_4130_);
v___x_4148_ = lean_nat_dec_lt(v_val_4146_, v___x_4147_);
if (v___x_4148_ == 0)
{
lean_dec(v_val_4146_);
lean_dec_ref(v_f_4128_);
return v_d_4126_;
}
else
{
lean_object* v___x_4150_; uint8_t v_isShared_4151_; uint8_t v_isSharedCheck_4161_; 
lean_inc_ref(v_tries_4130_);
lean_inc_ref(v_roots_4129_);
v_isSharedCheck_4161_ = !lean_is_exclusive(v_d_4126_);
if (v_isSharedCheck_4161_ == 0)
{
lean_object* v_unused_4162_; lean_object* v_unused_4163_; 
v_unused_4162_ = lean_ctor_get(v_d_4126_, 1);
lean_dec(v_unused_4162_);
v_unused_4163_ = lean_ctor_get(v_d_4126_, 0);
lean_dec(v_unused_4163_);
v___x_4150_ = v_d_4126_;
v_isShared_4151_ = v_isSharedCheck_4161_;
goto v_resetjp_4149_;
}
else
{
lean_dec(v_d_4126_);
v___x_4150_ = lean_box(0);
v_isShared_4151_ = v_isSharedCheck_4161_;
goto v_resetjp_4149_;
}
v_resetjp_4149_:
{
lean_object* v_xs_4152_; lean_object* v_v_4153_; lean_object* v___x_4154_; lean_object* v_xs_x27_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4159_; 
v_xs_4152_ = lean_ensure_exclusive_array(v_tries_4130_);
v_v_4153_ = lean_array_fget_borrowed(v_xs_4152_, v_val_4146_);
v___x_4154_ = lean_box(0);
v_xs_x27_4155_ = lean_array_fset_exclusive_no_dec(v_xs_4152_, v_val_4146_, v___x_4154_);
v___x_4156_ = lean_apply_1(v_f_4128_, v_v_4153_);
v___x_4157_ = lean_array_fset(v_xs_x27_4155_, v_val_4146_, v___x_4156_);
lean_dec(v_val_4146_);
if (v_isShared_4151_ == 0)
{
lean_ctor_set(v___x_4150_, 1, v___x_4157_);
v___x_4159_ = v___x_4150_;
goto v_reusejp_4158_;
}
else
{
lean_object* v_reuseFailAlloc_4160_; 
v_reuseFailAlloc_4160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4160_, 0, v_roots_4129_);
lean_ctor_set(v_reuseFailAlloc_4160_, 1, v___x_4157_);
v___x_4159_ = v_reuseFailAlloc_4160_;
goto v_reusejp_4158_;
}
v_reusejp_4158_:
{
return v___x_4159_;
}
}
}
}
else
{
lean_object* v___x_4133_; uint8_t v_isShared_4134_; uint8_t v_isSharedCheck_4143_; 
lean_inc_ref(v_tries_4130_);
lean_inc_ref(v_roots_4129_);
v_isSharedCheck_4143_ = !lean_is_exclusive(v_d_4126_);
if (v_isSharedCheck_4143_ == 0)
{
lean_object* v_unused_4144_; lean_object* v_unused_4145_; 
v_unused_4144_ = lean_ctor_get(v_d_4126_, 1);
lean_dec(v_unused_4144_);
v_unused_4145_ = lean_ctor_get(v_d_4126_, 0);
lean_dec(v_unused_4145_);
v___x_4133_ = v_d_4126_;
v_isShared_4134_ = v_isSharedCheck_4143_;
goto v_resetjp_4132_;
}
else
{
lean_dec(v_d_4126_);
v___x_4133_ = lean_box(0);
v_isShared_4134_ = v_isSharedCheck_4143_;
goto v_resetjp_4132_;
}
v_resetjp_4132_:
{
lean_object* v___x_4135_; lean_object* v_roots_4136_; lean_object* v___x_4137_; lean_object* v___x_4138_; lean_object* v___x_4139_; lean_object* v___x_4141_; 
v___x_4135_ = lean_array_get_size(v_tries_4130_);
v_roots_4136_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3___redArg(v_roots_4129_, v_k_4127_, v___x_4135_);
v___x_4137_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__3));
v___x_4138_ = lean_apply_1(v_f_4128_, v___x_4137_);
v___x_4139_ = lean_array_push(v_tries_4130_, v___x_4138_);
if (v_isShared_4134_ == 0)
{
lean_ctor_set(v___x_4133_, 1, v___x_4139_);
lean_ctor_set(v___x_4133_, 0, v_roots_4136_);
v___x_4141_ = v___x_4133_;
goto v_reusejp_4140_;
}
else
{
lean_object* v_reuseFailAlloc_4142_; 
v_reuseFailAlloc_4142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4142_, 0, v_roots_4136_);
lean_ctor_set(v_reuseFailAlloc_4142_, 1, v___x_4139_);
v___x_4141_ = v_reuseFailAlloc_4142_;
goto v_reusejp_4140_;
}
v_reusejp_4140_:
{
return v___x_4141_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt(lean_object* v_00_u03b1_4164_, lean_object* v_d_4165_, lean_object* v_k_4166_, lean_object* v_f_4167_){
_start:
{
lean_object* v___x_4168_; 
v___x_4168_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt___redArg(v_d_4165_, v_k_4166_, v_f_4167_);
return v___x_4168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg___lam__0(lean_object* v_e_4169_, lean_object* v_x_4170_){
_start:
{
lean_object* v___x_4171_; 
v___x_4171_ = lean_array_push(v_x_4170_, v_e_4169_);
return v___x_4171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg(lean_object* v_d_4172_, lean_object* v_k_4173_, lean_object* v_e_4174_){
_start:
{
lean_object* v___f_4175_; lean_object* v___x_4176_; 
v___f_4175_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4175_, 0, v_e_4174_);
v___x_4176_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt___redArg(v_d_4172_, v_k_4173_, v___f_4175_);
return v___x_4176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push(lean_object* v_00_u03b1_4177_, lean_object* v_d_4178_, lean_object* v_k_4179_, lean_object* v_e_4180_){
_start:
{
lean_object* v___x_4181_; 
v___x_4181_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg(v_d_4178_, v_k_4179_, v_e_4180_);
return v___x_4181_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg(size_t v_sz_4182_, size_t v_i_4183_, lean_object* v_bs_4184_){
_start:
{
uint8_t v___x_4185_; 
v___x_4185_ = lean_usize_dec_lt(v_i_4183_, v_sz_4182_);
if (v___x_4185_ == 0)
{
return v_bs_4184_;
}
else
{
lean_object* v_v_4186_; lean_object* v___x_4187_; lean_object* v_bs_x27_4188_; lean_object* v___x_4189_; lean_object* v___x_4190_; lean_object* v___x_4191_; size_t v___x_4192_; size_t v___x_4193_; lean_object* v___x_4194_; 
v_v_4186_ = lean_array_uget(v_bs_4184_, v_i_4183_);
v___x_4187_ = lean_unsigned_to_nat(0u);
v_bs_x27_4188_ = lean_array_uset(v_bs_4184_, v_i_4183_, v___x_4187_);
v___x_4189_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__0));
v___x_4190_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_4191_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4191_, 0, v___x_4189_);
lean_ctor_set(v___x_4191_, 1, v___x_4187_);
lean_ctor_set(v___x_4191_, 2, v___x_4190_);
lean_ctor_set(v___x_4191_, 3, v_v_4186_);
v___x_4192_ = ((size_t)1ULL);
v___x_4193_ = lean_usize_add(v_i_4183_, v___x_4192_);
v___x_4194_ = lean_array_uset(v_bs_x27_4188_, v_i_4183_, v___x_4191_);
v_i_4183_ = v___x_4193_;
v_bs_4184_ = v___x_4194_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg___boxed(lean_object* v_sz_4196_, lean_object* v_i_4197_, lean_object* v_bs_4198_){
_start:
{
size_t v_sz_boxed_4199_; size_t v_i_boxed_4200_; lean_object* v_res_4201_; 
v_sz_boxed_4199_ = lean_unbox_usize(v_sz_4196_);
lean_dec(v_sz_4196_);
v_i_boxed_4200_ = lean_unbox_usize(v_i_4197_);
lean_dec(v_i_4197_);
v_res_4201_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg(v_sz_boxed_4199_, v_i_boxed_4200_, v_bs_4198_);
return v_res_4201_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__1(lean_object* v_x_4202_, lean_object* v_x_4203_){
_start:
{
if (!lean_is_scalar(v_x_4203_))
{
lean_object* v_key_4204_; lean_object* v_value_4205_; lean_object* v_tail_4206_; lean_object* v___x_4207_; lean_object* v___x_4208_; lean_object* v___x_4209_; 
v_key_4204_ = lean_ctor_get(v_x_4203_, 0);
lean_inc(v_key_4204_);
v_value_4205_ = lean_ctor_get(v_x_4203_, 1);
lean_inc(v_value_4205_);
v_tail_4206_ = lean_ctor_get(v_x_4203_, 2);
lean_inc(v_tail_4206_);
lean_dec_ref_known(v_x_4203_, 3);
v___x_4207_ = lean_unsigned_to_nat(1u);
v___x_4208_ = lean_nat_add(v_value_4205_, v___x_4207_);
lean_dec(v_value_4205_);
v___x_4209_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_LazyDiscrTree_evalLazyEntry_spec__3___redArg(v_x_4202_, v_key_4204_, v___x_4208_);
v_x_4202_ = v___x_4209_;
v_x_4203_ = v_tail_4206_;
goto _start;
}
else
{
return v_x_4202_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__2(lean_object* v_as_4211_, size_t v_i_4212_, size_t v_stop_4213_, lean_object* v_b_4214_){
_start:
{
uint8_t v___x_4215_; 
v___x_4215_ = lean_usize_dec_eq(v_i_4212_, v_stop_4213_);
if (v___x_4215_ == 0)
{
lean_object* v___x_4216_; lean_object* v___x_4217_; size_t v___x_4218_; size_t v___x_4219_; 
v___x_4216_ = lean_array_uget_borrowed(v_as_4211_, v_i_4212_);
lean_inc(v___x_4216_);
v___x_4217_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__1(v_b_4214_, v___x_4216_);
v___x_4218_ = ((size_t)1ULL);
v___x_4219_ = lean_usize_add(v_i_4212_, v___x_4218_);
v_i_4212_ = v___x_4219_;
v_b_4214_ = v___x_4217_;
goto _start;
}
else
{
return v_b_4214_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__2___boxed(lean_object* v_as_4221_, lean_object* v_i_4222_, lean_object* v_stop_4223_, lean_object* v_b_4224_){
_start:
{
size_t v_i_boxed_4225_; size_t v_stop_boxed_4226_; lean_object* v_res_4227_; 
v_i_boxed_4225_ = lean_unbox_usize(v_i_4222_);
lean_dec(v_i_4222_);
v_stop_boxed_4226_ = lean_unbox_usize(v_stop_4223_);
lean_dec(v_stop_4223_);
v_res_4227_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__2(v_as_4221_, v_i_boxed_4225_, v_stop_boxed_4226_, v_b_4224_);
lean_dec_ref(v_as_4221_);
return v_res_4227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(lean_object* v_d_4228_){
_start:
{
lean_object* v_roots_4229_; lean_object* v_tries_4230_; lean_object* v___x_4232_; uint8_t v_isShared_4233_; uint8_t v_isSharedCheck_4253_; 
v_roots_4229_ = lean_ctor_get(v_d_4228_, 0);
v_tries_4230_ = lean_ctor_get(v_d_4228_, 1);
v_isSharedCheck_4253_ = !lean_is_exclusive(v_d_4228_);
if (v_isSharedCheck_4253_ == 0)
{
v___x_4232_ = v_d_4228_;
v_isShared_4233_ = v_isSharedCheck_4253_;
goto v_resetjp_4231_;
}
else
{
lean_inc(v_tries_4230_);
lean_inc(v_roots_4229_);
lean_dec(v_d_4228_);
v___x_4232_ = lean_box(0);
v_isShared_4233_ = v_isSharedCheck_4253_;
goto v_resetjp_4231_;
}
v_resetjp_4231_:
{
lean_object* v___y_4235_; lean_object* v_buckets_4246_; lean_object* v___x_4247_; lean_object* v___x_4248_; uint8_t v___x_4249_; 
v_buckets_4246_ = lean_ctor_get(v_roots_4229_, 1);
v___x_4247_ = lean_unsigned_to_nat(0u);
v___x_4248_ = lean_array_get_size(v_buckets_4246_);
v___x_4249_ = lean_nat_dec_lt(v___x_4247_, v___x_4248_);
if (v___x_4249_ == 0)
{
v___y_4235_ = v_roots_4229_;
goto v___jp_4234_;
}
else
{
size_t v___x_4250_; size_t v___x_4251_; lean_object* v___x_4252_; 
lean_inc_ref(v_buckets_4246_);
v___x_4250_ = ((size_t)0ULL);
v___x_4251_ = lean_usize_of_nat(v___x_4248_);
v___x_4252_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__2(v_buckets_4246_, v___x_4250_, v___x_4251_, v_roots_4229_);
lean_dec_ref(v_buckets_4246_);
v___y_4235_ = v___x_4252_;
goto v___jp_4234_;
}
v___jp_4234_:
{
lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4238_; size_t v_sz_4239_; size_t v___x_4240_; lean_object* v___x_4241_; lean_object* v___x_4242_; lean_object* v___x_4244_; 
v___x_4236_ = lean_unsigned_to_nat(1u);
v___x_4237_ = lean_mk_empty_array_with_capacity(v___x_4236_);
lean_dec_ref(v___x_4237_);
v___x_4238_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabited___redArg___closed__0);
v_sz_4239_ = lean_array_size(v_tries_4230_);
v___x_4240_ = ((size_t)0ULL);
v___x_4241_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg(v_sz_4239_, v___x_4240_, v_tries_4230_);
v___x_4242_ = l_Array_append___redArg(v___x_4238_, v___x_4241_);
lean_dec_ref(v___x_4241_);
if (v_isShared_4233_ == 0)
{
lean_ctor_set(v___x_4232_, 1, v___y_4235_);
lean_ctor_set(v___x_4232_, 0, v___x_4242_);
v___x_4244_ = v___x_4232_;
goto v_reusejp_4243_;
}
else
{
lean_object* v_reuseFailAlloc_4245_; 
v_reuseFailAlloc_4245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4245_, 0, v___x_4242_);
lean_ctor_set(v_reuseFailAlloc_4245_, 1, v___y_4235_);
v___x_4244_ = v_reuseFailAlloc_4245_;
goto v_reusejp_4243_;
}
v_reusejp_4243_:
{
return v___x_4244_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy(lean_object* v_00_u03b1_4254_, lean_object* v_d_4255_){
_start:
{
lean_object* v___x_4256_; 
v___x_4256_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(v_d_4255_);
return v___x_4256_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0(lean_object* v_00_u03b1_4257_, size_t v_sz_4258_, size_t v_i_4259_, lean_object* v_bs_4260_){
_start:
{
lean_object* v___x_4261_; 
v___x_4261_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___redArg(v_sz_4258_, v_i_4259_, v_bs_4260_);
return v___x_4261_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0___boxed(lean_object* v_00_u03b1_4262_, lean_object* v_sz_4263_, lean_object* v_i_4264_, lean_object* v_bs_4265_){
_start:
{
size_t v_sz_boxed_4266_; size_t v_i_boxed_4267_; lean_object* v_res_4268_; 
v_sz_boxed_4266_ = lean_unbox_usize(v_sz_4263_);
lean_dec(v_sz_4263_);
v_i_boxed_4267_ = lean_unbox_usize(v_i_4264_);
lean_dec(v_i_4264_);
v_res_4268_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy_spec__0(v_00_u03b1_4262_, v_sz_boxed_4266_, v_i_boxed_4267_, v_bs_4265_);
return v_res_4268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___lam__0(lean_object* v_y_4269_, lean_object* v_x_4270_){
_start:
{
lean_object* v___x_4271_; 
v___x_4271_ = l_Array_append___redArg(v_x_4270_, v_y_4269_);
return v___x_4271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___lam__0___boxed(lean_object* v_y_4272_, lean_object* v_x_4273_){
_start:
{
lean_object* v_res_4274_; 
v_res_4274_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___lam__0(v_y_4272_, v_x_4273_);
lean_dec_ref(v_y_4272_);
return v_res_4274_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4275_; 
v___x_4275_ = l_Array_instInhabited___redArg();
return v___x_4275_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg(lean_object* v_tries_4276_, lean_object* v_snd_4277_, lean_object* v_x_4278_, lean_object* v_x_4279_){
_start:
{
if (!lean_is_scalar(v_x_4279_))
{
lean_object* v_key_4280_; lean_object* v_value_4281_; lean_object* v_tail_4282_; lean_object* v___x_4283_; lean_object* v___x_4284_; lean_object* v___x_4285_; lean_object* v___x_4286_; 
v_key_4280_ = lean_ctor_get(v_x_4279_, 0);
lean_inc(v_key_4280_);
v_value_4281_ = lean_ctor_get(v_x_4279_, 1);
lean_inc(v_value_4281_);
v_tail_4282_ = lean_ctor_get(v_x_4279_, 2);
lean_inc(v_tail_4282_);
lean_dec_ref_known(v_x_4279_, 3);
v___x_4283_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___closed__0, &l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___closed__0_once, _init_l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___closed__0);
v___x_4284_ = lean_array_get_borrowed(v___x_4283_, v_tries_4276_, v_value_4281_);
lean_dec(v_value_4281_);
lean_inc_ref(v_snd_4277_);
lean_inc(v___x_4284_);
v___x_4285_ = lean_apply_1(v_snd_4277_, v___x_4284_);
v___x_4286_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_modifyAt___redArg(v_x_4278_, v_key_4280_, v___x_4285_);
v_x_4278_ = v___x_4286_;
v_x_4279_ = v_tail_4282_;
goto _start;
}
else
{
lean_dec_ref(v_snd_4277_);
return v_x_4278_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg___boxed(lean_object* v_tries_4288_, lean_object* v_snd_4289_, lean_object* v_x_4290_, lean_object* v_x_4291_){
_start:
{
lean_object* v_res_4292_; 
v_res_4292_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg(v_tries_4288_, v_snd_4289_, v_x_4290_, v_x_4291_);
lean_dec_ref(v_tries_4288_);
return v_res_4292_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg(lean_object* v_tries_4293_, lean_object* v_snd_4294_, lean_object* v_as_4295_, size_t v_i_4296_, size_t v_stop_4297_, lean_object* v_b_4298_){
_start:
{
uint8_t v___x_4299_; 
v___x_4299_ = lean_usize_dec_eq(v_i_4296_, v_stop_4297_);
if (v___x_4299_ == 0)
{
lean_object* v___x_4300_; lean_object* v___x_4301_; size_t v___x_4302_; size_t v___x_4303_; 
v___x_4300_ = lean_array_uget_borrowed(v_as_4295_, v_i_4296_);
lean_inc(v___x_4300_);
lean_inc_ref(v_snd_4294_);
v___x_4301_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg(v_tries_4293_, v_snd_4294_, v_b_4298_, v___x_4300_);
v___x_4302_ = ((size_t)1ULL);
v___x_4303_ = lean_usize_add(v_i_4296_, v___x_4302_);
v_i_4296_ = v___x_4303_;
v_b_4298_ = v___x_4301_;
goto _start;
}
else
{
lean_dec_ref(v_snd_4294_);
return v_b_4298_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg___boxed(lean_object* v_tries_4305_, lean_object* v_snd_4306_, lean_object* v_as_4307_, lean_object* v_i_4308_, lean_object* v_stop_4309_, lean_object* v_b_4310_){
_start:
{
size_t v_i_boxed_4311_; size_t v_stop_boxed_4312_; lean_object* v_res_4313_; 
v_i_boxed_4311_ = lean_unbox_usize(v_i_4308_);
lean_dec(v_i_4308_);
v_stop_boxed_4312_ = lean_unbox_usize(v_stop_4309_);
lean_dec(v_stop_4309_);
v_res_4313_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg(v_tries_4305_, v_snd_4306_, v_as_4307_, v_i_boxed_4311_, v_stop_boxed_4312_, v_b_4310_);
lean_dec_ref(v_as_4307_);
lean_dec_ref(v_tries_4305_);
return v_res_4313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg(lean_object* v_x_4316_, lean_object* v_y_4317_){
_start:
{
lean_object* v_fst_4319_; lean_object* v_buckets_4320_; lean_object* v_tries_4321_; lean_object* v_snd_4322_; lean_object* v_roots_4329_; lean_object* v_roots_4330_; lean_object* v_tries_4331_; lean_object* v_size_4332_; lean_object* v_buckets_4333_; lean_object* v_tries_4334_; lean_object* v_size_4335_; lean_object* v_buckets_4336_; uint8_t v___x_4337_; 
v_roots_4329_ = lean_ctor_get(v_y_4317_, 0);
v_roots_4330_ = lean_ctor_get(v_x_4316_, 0);
v_tries_4331_ = lean_ctor_get(v_y_4317_, 1);
v_size_4332_ = lean_ctor_get(v_roots_4329_, 0);
v_buckets_4333_ = lean_ctor_get(v_roots_4329_, 1);
v_tries_4334_ = lean_ctor_get(v_x_4316_, 1);
v_size_4335_ = lean_ctor_get(v_roots_4330_, 0);
v_buckets_4336_ = lean_ctor_get(v_roots_4330_, 1);
v___x_4337_ = lean_nat_dec_le(v_size_4332_, v_size_4335_);
if (v___x_4337_ == 0)
{
lean_object* v___f_4338_; 
lean_inc_ref(v_buckets_4336_);
lean_inc_ref(v_tries_4334_);
lean_dec_ref(v_x_4316_);
v___f_4338_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___closed__0));
v_fst_4319_ = v_y_4317_;
v_buckets_4320_ = v_buckets_4336_;
v_tries_4321_ = v_tries_4334_;
v_snd_4322_ = v___f_4338_;
goto v___jp_4318_;
}
else
{
lean_object* v___f_4339_; 
lean_inc_ref(v_buckets_4333_);
lean_inc_ref(v_tries_4331_);
lean_dec_ref(v_y_4317_);
v___f_4339_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg___closed__1));
v_fst_4319_ = v_x_4316_;
v_buckets_4320_ = v_buckets_4333_;
v_tries_4321_ = v_tries_4331_;
v_snd_4322_ = v___f_4339_;
goto v___jp_4318_;
}
v___jp_4318_:
{
lean_object* v___x_4323_; lean_object* v___x_4324_; uint8_t v___x_4325_; 
v___x_4323_ = lean_unsigned_to_nat(0u);
v___x_4324_ = lean_array_get_size(v_buckets_4320_);
v___x_4325_ = lean_nat_dec_lt(v___x_4323_, v___x_4324_);
if (v___x_4325_ == 0)
{
lean_dec_ref(v_tries_4321_);
lean_dec_ref(v_buckets_4320_);
return v_fst_4319_;
}
else
{
size_t v___x_4326_; size_t v___x_4327_; lean_object* v___x_4328_; 
v___x_4326_ = ((size_t)0ULL);
v___x_4327_ = lean_usize_of_nat(v___x_4324_);
lean_inc_ref(v_snd_4322_);
v___x_4328_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg(v_tries_4321_, v_snd_4322_, v_buckets_4320_, v___x_4326_, v___x_4327_, v_fst_4319_);
lean_dec_ref(v_buckets_4320_);
lean_dec_ref(v_tries_4321_);
return v___x_4328_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append(lean_object* v_00_u03b1_4340_, lean_object* v_x_4341_, lean_object* v_y_4342_){
_start:
{
lean_object* v___x_4343_; 
v___x_4343_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg(v_x_4341_, v_y_4342_);
return v___x_4343_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0(lean_object* v_00_u03b1_4344_, lean_object* v_tries_4345_, lean_object* v_snd_4346_, lean_object* v_x_4347_, lean_object* v_x_4348_){
_start:
{
lean_object* v___x_4349_; 
v___x_4349_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___redArg(v_tries_4345_, v_snd_4346_, v_x_4347_, v_x_4348_);
return v___x_4349_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0___boxed(lean_object* v_00_u03b1_4350_, lean_object* v_tries_4351_, lean_object* v_snd_4352_, lean_object* v_x_4353_, lean_object* v_x_4354_){
_start:
{
lean_object* v_res_4355_; 
v_res_4355_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__0(v_00_u03b1_4350_, v_tries_4351_, v_snd_4352_, v_x_4353_, v_x_4354_);
lean_dec_ref(v_tries_4351_);
return v_res_4355_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1(lean_object* v_00_u03b1_4356_, lean_object* v_tries_4357_, lean_object* v_snd_4358_, lean_object* v_as_4359_, size_t v_i_4360_, size_t v_stop_4361_, lean_object* v_b_4362_){
_start:
{
lean_object* v___x_4363_; 
v___x_4363_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___redArg(v_tries_4357_, v_snd_4358_, v_as_4359_, v_i_4360_, v_stop_4361_, v_b_4362_);
return v___x_4363_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1___boxed(lean_object* v_00_u03b1_4364_, lean_object* v_tries_4365_, lean_object* v_snd_4366_, lean_object* v_as_4367_, lean_object* v_i_4368_, lean_object* v_stop_4369_, lean_object* v_b_4370_){
_start:
{
size_t v_i_boxed_4371_; size_t v_stop_boxed_4372_; lean_object* v_res_4373_; 
v_i_boxed_4371_ = lean_unbox_usize(v_i_4368_);
lean_dec(v_i_4368_);
v_stop_boxed_4372_ = lean_unbox_usize(v_stop_4369_);
lean_dec(v_stop_4369_);
v_res_4373_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_PreDiscrTree_append_spec__1(v_00_u03b1_4364_, v_tries_4365_, v_snd_4366_, v_as_4367_, v_i_boxed_4371_, v_stop_boxed_4372_, v_b_4370_);
lean_dec_ref(v_as_4367_);
lean_dec_ref(v_tries_4365_);
return v_res_4373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg(){
_start:
{
lean_object* v___x_4376_; 
v___x_4376_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg___closed__0));
return v___x_4376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg___boxed(lean_object* v___dummy_4377_){
_start:
{
lean_object* v_res_4378_; 
v_res_4378_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg();
return v_res_4378_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend(lean_object* v_00_u03b1_4379_){
_start:
{
lean_object* v___x_4380_; 
v___x_4380_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_PreDiscrTree_instAppend___redArg___closed__0));
return v___x_4380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(lean_object* v_expr_4381_, lean_object* v_value_4382_, lean_object* v_a_4383_, lean_object* v_a_4384_, lean_object* v_a_4385_, lean_object* v_a_4386_){
_start:
{
lean_object* v_lctx_4388_; lean_object* v_localInstances_4389_; lean_object* v___x_4390_; lean_object* v___x_4391_; 
v_lctx_4388_ = lean_ctor_get(v_a_4383_, 2);
v_localInstances_4389_ = lean_ctor_get(v_a_4383_, 3);
lean_inc_ref(v_localInstances_4389_);
lean_inc_ref(v_lctx_4388_);
v___x_4390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4390_, 0, v_lctx_4388_);
lean_ctor_set(v___x_4390_, 1, v_localInstances_4389_);
v___x_4391_ = l_Lean_Meta_LazyDiscrTree_rootKey(v_expr_4381_, v_a_4383_, v_a_4384_, v_a_4385_, v_a_4386_);
if (lean_ptr_tag(v___x_4391_) == 0)
{
lean_object* v_a_4392_; lean_object* v___x_4394_; uint8_t v_isShared_4395_; uint8_t v_isSharedCheck_4410_; 
v_a_4392_ = lean_ctor_get(v___x_4391_, 0);
v_isSharedCheck_4410_ = !lean_is_exclusive(v___x_4391_);
if (v_isSharedCheck_4410_ == 0)
{
v___x_4394_ = v___x_4391_;
v_isShared_4395_ = v_isSharedCheck_4410_;
goto v_resetjp_4393_;
}
else
{
lean_inc(v_a_4392_);
lean_dec(v___x_4391_);
v___x_4394_ = lean_box(0);
v_isShared_4395_ = v_isSharedCheck_4410_;
goto v_resetjp_4393_;
}
v_resetjp_4393_:
{
lean_object* v_fst_4396_; lean_object* v_snd_4397_; lean_object* v___x_4399_; uint8_t v_isShared_4400_; uint8_t v_isSharedCheck_4409_; 
v_fst_4396_ = lean_ctor_get(v_a_4392_, 0);
v_snd_4397_ = lean_ctor_get(v_a_4392_, 1);
v_isSharedCheck_4409_ = !lean_is_exclusive(v_a_4392_);
if (v_isSharedCheck_4409_ == 0)
{
v___x_4399_ = v_a_4392_;
v_isShared_4400_ = v_isSharedCheck_4409_;
goto v_resetjp_4398_;
}
else
{
lean_inc(v_snd_4397_);
lean_inc(v_fst_4396_);
lean_dec(v_a_4392_);
v___x_4399_ = lean_box(0);
v_isShared_4400_ = v_isSharedCheck_4409_;
goto v_resetjp_4398_;
}
v_resetjp_4398_:
{
lean_object* v___x_4402_; 
if (v_isShared_4400_ == 0)
{
lean_ctor_set(v___x_4399_, 1, v_value_4382_);
lean_ctor_set(v___x_4399_, 0, v___x_4390_);
v___x_4402_ = v___x_4399_;
goto v_reusejp_4401_;
}
else
{
lean_object* v_reuseFailAlloc_4408_; 
v_reuseFailAlloc_4408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4408_, 0, v___x_4390_);
lean_ctor_set(v_reuseFailAlloc_4408_, 1, v_value_4382_);
v___x_4402_ = v_reuseFailAlloc_4408_;
goto v_reusejp_4401_;
}
v_reusejp_4401_:
{
lean_object* v___x_4403_; lean_object* v___x_4404_; lean_object* v___x_4406_; 
v___x_4403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4403_, 0, v_snd_4397_);
lean_ctor_set(v___x_4403_, 1, v___x_4402_);
v___x_4404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4404_, 0, v_fst_4396_);
lean_ctor_set(v___x_4404_, 1, v___x_4403_);
if (v_isShared_4395_ == 0)
{
lean_ctor_set(v___x_4394_, 0, v___x_4404_);
v___x_4406_ = v___x_4394_;
goto v_reusejp_4405_;
}
else
{
lean_object* v_reuseFailAlloc_4407_; 
v_reuseFailAlloc_4407_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4407_, 0, v___x_4404_);
v___x_4406_ = v_reuseFailAlloc_4407_;
goto v_reusejp_4405_;
}
v_reusejp_4405_:
{
return v___x_4406_;
}
}
}
}
}
else
{
lean_object* v_a_4411_; lean_object* v___x_4413_; uint8_t v_isShared_4414_; uint8_t v_isSharedCheck_4418_; 
lean_dec_ref_known(v___x_4390_, 2);
lean_dec(v_value_4382_);
v_a_4411_ = lean_ctor_get(v___x_4391_, 0);
v_isSharedCheck_4418_ = !lean_is_exclusive(v___x_4391_);
if (v_isSharedCheck_4418_ == 0)
{
v___x_4413_ = v___x_4391_;
v_isShared_4414_ = v_isSharedCheck_4418_;
goto v_resetjp_4412_;
}
else
{
lean_inc(v_a_4411_);
lean_dec(v___x_4391_);
v___x_4413_ = lean_box(0);
v_isShared_4414_ = v_isSharedCheck_4418_;
goto v_resetjp_4412_;
}
v_resetjp_4412_:
{
lean_object* v___x_4416_; 
if (v_isShared_4414_ == 0)
{
v___x_4416_ = v___x_4413_;
goto v_reusejp_4415_;
}
else
{
lean_object* v_reuseFailAlloc_4417_; 
v_reuseFailAlloc_4417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4417_, 0, v_a_4411_);
v___x_4416_ = v_reuseFailAlloc_4417_;
goto v_reusejp_4415_;
}
v_reusejp_4415_:
{
return v___x_4416_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg___boxed(lean_object* v_expr_4419_, lean_object* v_value_4420_, lean_object* v_a_4421_, lean_object* v_a_4422_, lean_object* v_a_4423_, lean_object* v_a_4424_, lean_object* v_a_4425_){
_start:
{
lean_object* v_res_4426_; 
v_res_4426_ = l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(v_expr_4419_, v_value_4420_, v_a_4421_, v_a_4422_, v_a_4423_, v_a_4424_);
lean_dec(v_a_4424_);
lean_dec_ref(v_a_4423_);
lean_dec(v_a_4422_);
lean_dec_ref(v_a_4421_);
return v_res_4426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr(lean_object* v_00_u03b1_4427_, lean_object* v_expr_4428_, lean_object* v_value_4429_, lean_object* v_a_4430_, lean_object* v_a_4431_, lean_object* v_a_4432_, lean_object* v_a_4433_){
_start:
{
lean_object* v___x_4435_; 
v___x_4435_ = l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___redArg(v_expr_4428_, v_value_4429_, v_a_4430_, v_a_4431_, v_a_4432_, v_a_4433_);
return v___x_4435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr___boxed(lean_object* v_00_u03b1_4436_, lean_object* v_expr_4437_, lean_object* v_value_4438_, lean_object* v_a_4439_, lean_object* v_a_4440_, lean_object* v_a_4441_, lean_object* v_a_4442_, lean_object* v_a_4443_){
_start:
{
lean_object* v_res_4444_; 
v_res_4444_ = l_Lean_Meta_LazyDiscrTree_InitEntry_fromExpr(v_00_u03b1_4436_, v_expr_4437_, v_value_4438_, v_a_4439_, v_a_4440_, v_a_4441_, v_a_4442_);
lean_dec(v_a_4442_);
lean_dec_ref(v_a_4441_);
lean_dec(v_a_4440_);
lean_dec_ref(v_a_4439_);
return v_res_4444_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg(lean_object* v_e_4445_, lean_object* v_idx_4446_, lean_object* v_value_4447_, lean_object* v_a_4448_, lean_object* v_a_4449_, lean_object* v_a_4450_, lean_object* v_a_4451_){
_start:
{
lean_object* v_entry_4453_; lean_object* v___x_4455_; uint8_t v_isShared_4456_; uint8_t v_isSharedCheck_4499_; 
v_entry_4453_ = lean_ctor_get(v_e_4445_, 1);
v_isSharedCheck_4499_ = !lean_is_exclusive(v_e_4445_);
if (v_isSharedCheck_4499_ == 0)
{
lean_object* v_unused_4500_; 
v_unused_4500_ = lean_ctor_get(v_e_4445_, 0);
lean_dec(v_unused_4500_);
v___x_4455_ = v_e_4445_;
v_isShared_4456_ = v_isSharedCheck_4499_;
goto v_resetjp_4454_;
}
else
{
lean_inc(v_entry_4453_);
lean_dec(v_e_4445_);
v___x_4455_ = lean_box(0);
v_isShared_4456_ = v_isSharedCheck_4499_;
goto v_resetjp_4454_;
}
v_resetjp_4454_:
{
lean_object* v_snd_4457_; lean_object* v_fst_4458_; lean_object* v_fst_4459_; lean_object* v___x_4461_; uint8_t v_isShared_4462_; uint8_t v_isSharedCheck_4497_; 
v_snd_4457_ = lean_ctor_get(v_entry_4453_, 1);
lean_inc(v_snd_4457_);
v_fst_4458_ = lean_ctor_get(v_entry_4453_, 0);
lean_inc(v_fst_4458_);
lean_dec_ref(v_entry_4453_);
v_fst_4459_ = lean_ctor_get(v_snd_4457_, 0);
v_isSharedCheck_4497_ = !lean_is_exclusive(v_snd_4457_);
if (v_isSharedCheck_4497_ == 0)
{
lean_object* v_unused_4498_; 
v_unused_4498_ = lean_ctor_get(v_snd_4457_, 1);
lean_dec(v_unused_4498_);
v___x_4461_ = v_snd_4457_;
v_isShared_4462_ = v_isSharedCheck_4497_;
goto v_resetjp_4460_;
}
else
{
lean_inc(v_fst_4459_);
lean_dec(v_snd_4457_);
v___x_4461_ = lean_box(0);
v_isShared_4462_ = v_isSharedCheck_4497_;
goto v_resetjp_4460_;
}
v_resetjp_4460_:
{
lean_object* v___x_4463_; lean_object* v___x_4464_; lean_object* v___x_4465_; 
v___x_4463_ = l_Lean_instInhabitedExpr;
v___x_4464_ = lean_array_get(v___x_4463_, v_fst_4458_, v_idx_4446_);
lean_dec(v_fst_4458_);
v___x_4465_ = l_Lean_Meta_LazyDiscrTree_rootKey(v___x_4464_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_);
if (lean_ptr_tag(v___x_4465_) == 0)
{
lean_object* v_a_4466_; lean_object* v___x_4468_; uint8_t v_isShared_4469_; uint8_t v_isSharedCheck_4488_; 
v_a_4466_ = lean_ctor_get(v___x_4465_, 0);
v_isSharedCheck_4488_ = !lean_is_exclusive(v___x_4465_);
if (v_isSharedCheck_4488_ == 0)
{
v___x_4468_ = v___x_4465_;
v_isShared_4469_ = v_isSharedCheck_4488_;
goto v_resetjp_4467_;
}
else
{
lean_inc(v_a_4466_);
lean_dec(v___x_4465_);
v___x_4468_ = lean_box(0);
v_isShared_4469_ = v_isSharedCheck_4488_;
goto v_resetjp_4467_;
}
v_resetjp_4467_:
{
lean_object* v_fst_4470_; lean_object* v_snd_4471_; lean_object* v___x_4473_; uint8_t v_isShared_4474_; uint8_t v_isSharedCheck_4487_; 
v_fst_4470_ = lean_ctor_get(v_a_4466_, 0);
v_snd_4471_ = lean_ctor_get(v_a_4466_, 1);
v_isSharedCheck_4487_ = !lean_is_exclusive(v_a_4466_);
if (v_isSharedCheck_4487_ == 0)
{
v___x_4473_ = v_a_4466_;
v_isShared_4474_ = v_isSharedCheck_4487_;
goto v_resetjp_4472_;
}
else
{
lean_inc(v_snd_4471_);
lean_inc(v_fst_4470_);
lean_dec(v_a_4466_);
v___x_4473_ = lean_box(0);
v_isShared_4474_ = v_isSharedCheck_4487_;
goto v_resetjp_4472_;
}
v_resetjp_4472_:
{
lean_object* v___x_4476_; 
if (v_isShared_4474_ == 0)
{
lean_ctor_set(v___x_4473_, 1, v_value_4447_);
lean_ctor_set(v___x_4473_, 0, v_fst_4459_);
v___x_4476_ = v___x_4473_;
goto v_reusejp_4475_;
}
else
{
lean_object* v_reuseFailAlloc_4486_; 
v_reuseFailAlloc_4486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4486_, 0, v_fst_4459_);
lean_ctor_set(v_reuseFailAlloc_4486_, 1, v_value_4447_);
v___x_4476_ = v_reuseFailAlloc_4486_;
goto v_reusejp_4475_;
}
v_reusejp_4475_:
{
lean_object* v___x_4478_; 
if (v_isShared_4462_ == 0)
{
lean_ctor_set(v___x_4461_, 1, v___x_4476_);
lean_ctor_set(v___x_4461_, 0, v_snd_4471_);
v___x_4478_ = v___x_4461_;
goto v_reusejp_4477_;
}
else
{
lean_object* v_reuseFailAlloc_4485_; 
v_reuseFailAlloc_4485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4485_, 0, v_snd_4471_);
lean_ctor_set(v_reuseFailAlloc_4485_, 1, v___x_4476_);
v___x_4478_ = v_reuseFailAlloc_4485_;
goto v_reusejp_4477_;
}
v_reusejp_4477_:
{
lean_object* v___x_4480_; 
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 1, v___x_4478_);
lean_ctor_set(v___x_4455_, 0, v_fst_4470_);
v___x_4480_ = v___x_4455_;
goto v_reusejp_4479_;
}
else
{
lean_object* v_reuseFailAlloc_4484_; 
v_reuseFailAlloc_4484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4484_, 0, v_fst_4470_);
lean_ctor_set(v_reuseFailAlloc_4484_, 1, v___x_4478_);
v___x_4480_ = v_reuseFailAlloc_4484_;
goto v_reusejp_4479_;
}
v_reusejp_4479_:
{
lean_object* v___x_4482_; 
if (v_isShared_4469_ == 0)
{
lean_ctor_set(v___x_4468_, 0, v___x_4480_);
v___x_4482_ = v___x_4468_;
goto v_reusejp_4481_;
}
else
{
lean_object* v_reuseFailAlloc_4483_; 
v_reuseFailAlloc_4483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4483_, 0, v___x_4480_);
v___x_4482_ = v_reuseFailAlloc_4483_;
goto v_reusejp_4481_;
}
v_reusejp_4481_:
{
return v___x_4482_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4489_; lean_object* v___x_4491_; uint8_t v_isShared_4492_; uint8_t v_isSharedCheck_4496_; 
lean_del_object(v___x_4461_);
lean_dec(v_fst_4459_);
lean_del_object(v___x_4455_);
lean_dec(v_value_4447_);
v_a_4489_ = lean_ctor_get(v___x_4465_, 0);
v_isSharedCheck_4496_ = !lean_is_exclusive(v___x_4465_);
if (v_isSharedCheck_4496_ == 0)
{
v___x_4491_ = v___x_4465_;
v_isShared_4492_ = v_isSharedCheck_4496_;
goto v_resetjp_4490_;
}
else
{
lean_inc(v_a_4489_);
lean_dec(v___x_4465_);
v___x_4491_ = lean_box(0);
v_isShared_4492_ = v_isSharedCheck_4496_;
goto v_resetjp_4490_;
}
v_resetjp_4490_:
{
lean_object* v___x_4494_; 
if (v_isShared_4492_ == 0)
{
v___x_4494_ = v___x_4491_;
goto v_reusejp_4493_;
}
else
{
lean_object* v_reuseFailAlloc_4495_; 
v_reuseFailAlloc_4495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4495_, 0, v_a_4489_);
v___x_4494_ = v_reuseFailAlloc_4495_;
goto v_reusejp_4493_;
}
v_reusejp_4493_:
{
return v___x_4494_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg___boxed(lean_object* v_e_4501_, lean_object* v_idx_4502_, lean_object* v_value_4503_, lean_object* v_a_4504_, lean_object* v_a_4505_, lean_object* v_a_4506_, lean_object* v_a_4507_, lean_object* v_a_4508_){
_start:
{
lean_object* v_res_4509_; 
v_res_4509_ = l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg(v_e_4501_, v_idx_4502_, v_value_4503_, v_a_4504_, v_a_4505_, v_a_4506_, v_a_4507_);
lean_dec(v_a_4507_);
lean_dec_ref(v_a_4506_);
lean_dec(v_a_4505_);
lean_dec_ref(v_a_4504_);
lean_dec(v_idx_4502_);
return v_res_4509_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry(lean_object* v_00_u03b1_4510_, lean_object* v_e_4511_, lean_object* v_idx_4512_, lean_object* v_value_4513_, lean_object* v_a_4514_, lean_object* v_a_4515_, lean_object* v_a_4516_, lean_object* v_a_4517_){
_start:
{
lean_object* v___x_4519_; 
v___x_4519_ = l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___redArg(v_e_4511_, v_idx_4512_, v_value_4513_, v_a_4514_, v_a_4515_, v_a_4516_, v_a_4517_);
return v___x_4519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry___boxed(lean_object* v_00_u03b1_4520_, lean_object* v_e_4521_, lean_object* v_idx_4522_, lean_object* v_value_4523_, lean_object* v_a_4524_, lean_object* v_a_4525_, lean_object* v_a_4526_, lean_object* v_a_4527_, lean_object* v_a_4528_){
_start:
{
lean_object* v_res_4529_; 
v_res_4529_ = l_Lean_Meta_LazyDiscrTree_InitEntry_mkSubEntry(v_00_u03b1_4520_, v_e_4521_, v_idx_4522_, v_value_4523_, v_a_4524_, v_a_4525_, v_a_4526_, v_a_4527_);
lean_dec(v_a_4527_);
lean_dec_ref(v_a_4526_);
lean_dec(v_a_4525_);
lean_dec_ref(v_a_4524_);
lean_dec(v_idx_4522_);
return v_res_4529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_ImportData_new(){
_start:
{
lean_object* v___x_4533_; lean_object* v___x_4534_; 
v___x_4533_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_ImportData_new___closed__0));
v___x_4534_ = lean_st_mk_ref(v___x_4533_);
return v___x_4534_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_ImportData_new___boxed(lean_object* v_a_4535_){
_start:
{
lean_object* v_res_4536_; 
v_res_4536_ = l_Lean_Meta_LazyDiscrTree_ImportData_new();
return v_res_4536_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_4537_; 
v___x_4537_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_4537_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_4538_; lean_object* v___x_4539_; 
v___x_4538_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0);
v___x_4539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4539_, 0, v___x_4538_);
return v___x_4539_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg(){
_start:
{
lean_object* v___x_4541_; 
v___x_4541_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__1);
return v___x_4541_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___boxed(lean_object* v___dummy_4542_){
_start:
{
lean_object* v_res_4543_; 
v_res_4543_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg();
return v_res_4543_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0(void){
_start:
{
lean_object* v___x_4544_; 
v___x_4544_ = l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg();
return v___x_4544_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1(lean_object* v_00_u03b2_4545_){
_start:
{
lean_object* v___x_4546_; 
v___x_4546_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0);
return v___x_4546_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4547_; lean_object* v___x_4548_; 
v___x_4547_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0);
v___x_4548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4548_, 0, v___x_4547_);
return v___x_4548_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg(){
_start:
{
lean_object* v___x_4550_; 
v___x_4550_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___closed__0);
return v___x_4550_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg___boxed(lean_object* v___dummy_4551_){
_start:
{
lean_object* v_res_4552_; 
v_res_4552_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg();
return v_res_4552_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0(void){
_start:
{
lean_object* v___x_4553_; lean_object* v___x_4554_; 
v___x_4553_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0);
v___x_4554_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4554_, 0, v___x_4553_);
return v___x_4554_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__1(void){
_start:
{
lean_object* v___x_4555_; lean_object* v___x_4556_; 
v___x_4555_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0);
v___x_4556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4556_, 0, v___x_4555_);
lean_ctor_set(v___x_4556_, 1, v___x_4555_);
return v___x_4556_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2(void){
_start:
{
lean_object* v___x_4557_; 
v___x_4557_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0___redArg();
return v___x_4557_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__3(void){
_start:
{
lean_object* v___x_4558_; lean_object* v___x_4559_; 
v___x_4558_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0);
v___x_4559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4559_, 0, v___x_4558_);
lean_ctor_set(v___x_4559_, 1, v___x_4558_);
return v___x_4559_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__4(void){
_start:
{
lean_object* v___x_4560_; lean_object* v___x_4561_; lean_object* v___x_4562_; 
v___x_4560_ = lean_unsigned_to_nat(0u);
v___x_4561_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0);
v___x_4562_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4562_, 0, v___x_4561_);
lean_ctor_set(v___x_4562_, 1, v___x_4561_);
lean_ctor_set(v___x_4562_, 2, v___x_4560_);
return v___x_4562_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__5(void){
_start:
{
lean_object* v___x_4563_; lean_object* v___x_4564_; 
v___x_4563_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0);
v___x_4564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4564_, 0, v___x_4563_);
lean_ctor_set(v___x_4564_, 1, v___x_4563_);
return v___x_4564_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__6(void){
_start:
{
lean_object* v___x_4565_; lean_object* v___x_4566_; lean_object* v___x_4567_; lean_object* v___x_4568_; lean_object* v___x_4569_; lean_object* v___x_4570_; lean_object* v___x_4571_; 
v___x_4565_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___closed__0);
v___x_4566_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__5, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__5_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__5);
v___x_4567_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__4, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__4_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__4);
v___x_4568_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__3, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__3);
v___x_4569_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__0);
v___x_4570_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2);
v___x_4571_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_4571_, 0, v___x_4570_);
lean_ctor_set(v___x_4571_, 1, v___x_4569_);
lean_ctor_set(v___x_4571_, 2, v___x_4568_);
lean_ctor_set(v___x_4571_, 3, v___x_4569_);
lean_ctor_set(v___x_4571_, 4, v___x_4569_);
lean_ctor_set(v___x_4571_, 5, v___x_4569_);
lean_ctor_set(v___x_4571_, 6, v___x_4567_);
lean_ctor_set(v___x_4571_, 7, v___x_4566_);
lean_ctor_set(v___x_4571_, 8, v___x_4565_);
return v___x_4571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_Cache_empty(lean_object* v_ngen_4572_){
_start:
{
lean_object* v___x_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; 
v___x_4573_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__1, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__1);
v___x_4574_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__6, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__6_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__6);
v___x_4575_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4575_, 0, v_ngen_4572_);
lean_ctor_set(v___x_4575_, 1, v___x_4573_);
lean_ctor_set(v___x_4575_, 2, v___x_4574_);
return v___x_4575_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0_spec__0(lean_object* v_00_u03b2_4576_){
_start:
{
lean_object* v___x_4577_; 
v___x_4577_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2);
return v___x_4577_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0___redArg(){
_start:
{
lean_object* v___x_4579_; 
v___x_4579_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2);
return v___x_4579_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0___redArg___boxed(lean_object* v___dummy_4580_){
_start:
{
lean_object* v_res_4581_; 
v_res_4581_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0___redArg();
return v_res_4581_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__0(lean_object* v_00_u03b2_4582_){
_start:
{
lean_object* v___x_4583_; 
v___x_4583_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2, &l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_Cache_empty___closed__2);
return v___x_4583_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_isAccessiblePrivateName(lean_object* v_env_4584_, lean_object* v_declName_4585_){
_start:
{
uint8_t v___x_4586_; 
v___x_4586_ = l_Lean_isPrivateName(v_declName_4585_);
if (v___x_4586_ == 0)
{
return v___x_4586_;
}
else
{
lean_object* v___x_4587_; 
v___x_4587_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_4584_, v_declName_4585_);
if (!lean_is_scalar(v___x_4587_))
{
lean_object* v_val_4588_; lean_object* v___x_4589_; uint8_t v_isModule_4590_; lean_object* v_modules_4591_; uint8_t v___x_4592_; 
v_val_4588_ = lean_ctor_get(v___x_4587_, 0);
lean_inc(v_val_4588_);
lean_dec_ref_known(v___x_4587_, 1);
v___x_4589_ = l_Lean_Environment_header(v_env_4584_);
v_isModule_4590_ = lean_ctor_get_uint8(v___x_4589_, sizeof(void*)*8 + 4);
v_modules_4591_ = lean_ctor_get(v___x_4589_, 3);
lean_inc_ref(v_modules_4591_);
lean_dec_ref(v___x_4589_);
v___x_4592_ = 0;
if (v_isModule_4590_ == 0)
{
lean_dec_ref(v_modules_4591_);
lean_dec(v_val_4588_);
return v___x_4592_;
}
else
{
lean_object* v___x_4593_; uint8_t v___x_4594_; 
v___x_4593_ = lean_array_get_size(v_modules_4591_);
v___x_4594_ = lean_nat_dec_lt(v_val_4588_, v___x_4593_);
if (v___x_4594_ == 0)
{
lean_dec_ref(v_modules_4591_);
lean_dec(v_val_4588_);
return v___x_4592_;
}
else
{
lean_object* v___x_4595_; lean_object* v_toImport_4596_; uint8_t v_importAll_4597_; 
v___x_4595_ = lean_array_fget(v_modules_4591_, v_val_4588_);
lean_dec(v_val_4588_);
lean_dec_ref(v_modules_4591_);
v_toImport_4596_ = lean_ctor_get(v___x_4595_, 0);
lean_inc_ref(v_toImport_4596_);
lean_dec(v___x_4595_);
v_importAll_4597_ = lean_ctor_get_uint8(v_toImport_4596_, sizeof(void*)*1);
lean_dec_ref(v_toImport_4596_);
return v_importAll_4597_;
}
}
}
else
{
return v___x_4586_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_isAccessiblePrivateName___boxed(lean_object* v_env_4598_, lean_object* v_declName_4599_){
_start:
{
uint8_t v_res_4600_; lean_object* v_r_4601_; 
v_res_4600_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_isAccessiblePrivateName(v_env_4598_, v_declName_4599_);
lean_dec(v_declName_4599_);
lean_dec_ref(v_env_4598_);
v_r_4601_ = lean_box(v_res_4600_);
return v_r_4601_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_LazyDiscrTree_blacklistInsertion(lean_object* v_env_4607_, lean_object* v_declName_4608_){
_start:
{
uint8_t v___x_4609_; 
lean_inc(v_declName_4608_);
v___x_4609_ = l_Lean_Meta_allowCompletion(v_env_4607_, v_declName_4608_);
if (v___x_4609_ == 0)
{
uint8_t v___x_4610_; 
lean_dec(v_declName_4608_);
v___x_4610_ = 1;
return v___x_4610_;
}
else
{
lean_object* v___x_4611_; uint8_t v___x_4612_; 
v___x_4611_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__1));
v___x_4612_ = lean_name_eq(v_declName_4608_, v___x_4611_);
if (v___x_4612_ == 0)
{
uint8_t v___x_4621_; 
lean_inc(v_declName_4608_);
v___x_4621_ = l_Lean_Name_isInternalDetail(v_declName_4608_);
if (v___x_4621_ == 0)
{
goto v___jp_4617_;
}
else
{
uint8_t v___x_4622_; 
v___x_4622_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_isAccessiblePrivateName(v_env_4607_, v_declName_4608_);
if (v___x_4622_ == 0)
{
lean_dec(v_declName_4608_);
return v___x_4621_;
}
else
{
goto v___jp_4617_;
}
}
}
else
{
lean_dec(v_declName_4608_);
return v___x_4612_;
}
v___jp_4613_:
{
if (lean_obj_tag(v_declName_4608_) == 1)
{
lean_object* v_str_4614_; lean_object* v___x_4615_; uint8_t v___x_4616_; 
v_str_4614_ = lean_ctor_get(v_declName_4608_, 1);
lean_inc_ref(v_str_4614_);
lean_dec_ref_known(v_declName_4608_, 2);
v___x_4615_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__2));
v___x_4616_ = lean_string_dec_eq(v_str_4614_, v___x_4615_);
lean_dec_ref(v_str_4614_);
return v___x_4616_;
}
else
{
lean_dec(v_declName_4608_);
return v___x_4612_;
}
}
v___jp_4617_:
{
if (lean_obj_tag(v_declName_4608_) == 1)
{
lean_object* v_str_4618_; lean_object* v___x_4619_; uint8_t v___x_4620_; 
v_str_4618_ = lean_ctor_get(v_declName_4608_, 1);
v___x_4619_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_blacklistInsertion___closed__3));
v___x_4620_ = lean_string_dec_eq(v_str_4618_, v___x_4619_);
if (v___x_4620_ == 0)
{
goto v___jp_4613_;
}
else
{
lean_dec_ref_known(v_declName_4608_, 2);
return v___x_4620_;
}
}
else
{
goto v___jp_4613_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_blacklistInsertion___boxed(lean_object* v_env_4623_, lean_object* v_declName_4624_){
_start:
{
uint8_t v_res_4625_; lean_object* v_r_4626_; 
v_res_4625_ = l_Lean_Meta_LazyDiscrTree_blacklistInsertion(v_env_4623_, v_declName_4624_);
lean_dec_ref(v_env_4623_);
v_r_4626_ = lean_box(v_res_4625_);
return v_r_4626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__0(lean_object* v_opts_4627_, lean_object* v_opt_4628_){
_start:
{
lean_object* v_name_4629_; lean_object* v_defValue_4630_; lean_object* v_map_4631_; lean_object* v___x_4632_; 
v_name_4629_ = lean_ctor_get(v_opt_4628_, 0);
v_defValue_4630_ = lean_ctor_get(v_opt_4628_, 1);
v_map_4631_ = lean_ctor_get(v_opts_4627_, 0);
v___x_4632_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4631_, v_name_4629_);
if (!lean_is_scalar(v___x_4632_))
{
lean_object* v_val_4633_; 
v_val_4633_ = lean_ctor_get(v___x_4632_, 0);
lean_inc(v_val_4633_);
lean_dec_ref_known(v___x_4632_, 1);
if (lean_obj_tag(v_val_4633_) == 3)
{
lean_object* v_v_4634_; 
v_v_4634_ = lean_ctor_get(v_val_4633_, 0);
lean_inc(v_v_4634_);
lean_dec_ref_known(v_val_4633_, 1);
return v_v_4634_;
}
else
{
lean_dec(v_val_4633_);
lean_inc(v_defValue_4630_);
return v_defValue_4630_;
}
}
else
{
lean_inc(v_defValue_4630_);
return v_defValue_4630_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__0___boxed(lean_object* v_opts_4635_, lean_object* v_opt_4636_){
_start:
{
lean_object* v_res_4637_; 
v_res_4637_ = l_Lean_Option_get___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__0(v_opts_4635_, v_opt_4636_);
lean_dec_ref(v_opt_4636_);
lean_dec_ref(v_opts_4635_);
return v_res_4637_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg(lean_object* v_as_4638_, size_t v_i_4639_, size_t v_stop_4640_, lean_object* v_b_4641_){
_start:
{
uint8_t v___x_4642_; 
v___x_4642_ = lean_usize_dec_eq(v_i_4639_, v_stop_4640_);
if (v___x_4642_ == 0)
{
lean_object* v___x_4643_; lean_object* v_key_4644_; lean_object* v_entry_4645_; lean_object* v___x_4646_; size_t v___x_4647_; size_t v___x_4648_; 
v___x_4643_ = lean_array_uget_borrowed(v_as_4638_, v_i_4639_);
v_key_4644_ = lean_ctor_get(v___x_4643_, 0);
v_entry_4645_ = lean_ctor_get(v___x_4643_, 1);
lean_inc_ref(v_entry_4645_);
lean_inc(v_key_4644_);
v___x_4646_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_push___redArg(v_b_4641_, v_key_4644_, v_entry_4645_);
v___x_4647_ = ((size_t)1ULL);
v___x_4648_ = lean_usize_add(v_i_4639_, v___x_4647_);
v_i_4639_ = v___x_4648_;
v_b_4641_ = v___x_4646_;
goto _start;
}
else
{
return v_b_4641_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg___boxed(lean_object* v_as_4650_, lean_object* v_i_4651_, lean_object* v_stop_4652_, lean_object* v_b_4653_){
_start:
{
size_t v_i_boxed_4654_; size_t v_stop_boxed_4655_; lean_object* v_res_4656_; 
v_i_boxed_4654_ = lean_unbox_usize(v_i_4651_);
lean_dec(v_i_4651_);
v_stop_boxed_4655_ = lean_unbox_usize(v_stop_4652_);
lean_dec(v_stop_4652_);
v_res_4656_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg(v_as_4650_, v_i_boxed_4654_, v_stop_boxed_4655_, v_b_4653_);
lean_dec_ref(v_as_4650_);
return v_res_4656_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0(void){
_start:
{
lean_object* v___x_4657_; lean_object* v___x_4658_; 
v___x_4657_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Meta_LazyDiscrTree_Cache_empty_spec__1___redArg___closed__0);
v___x_4658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4658_, 0, v___x_4657_);
return v___x_4658_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1(void){
_start:
{
lean_object* v___x_4659_; lean_object* v___x_4660_; lean_object* v___x_4661_; 
v___x_4659_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_4660_ = lean_unsigned_to_nat(0u);
v___x_4661_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_4661_, 0, v___x_4660_);
lean_ctor_set(v___x_4661_, 1, v___x_4660_);
lean_ctor_set(v___x_4661_, 2, v___x_4660_);
lean_ctor_set(v___x_4661_, 3, v___x_4660_);
lean_ctor_set(v___x_4661_, 4, v___x_4659_);
lean_ctor_set(v___x_4661_, 5, v___x_4659_);
lean_ctor_set(v___x_4661_, 6, v___x_4659_);
lean_ctor_set(v___x_4661_, 7, v___x_4659_);
lean_ctor_set(v___x_4661_, 8, v___x_4659_);
lean_ctor_set(v___x_4661_, 9, v___x_4659_);
lean_ctor_set(v___x_4661_, 10, v___x_4659_);
return v___x_4661_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__2(void){
_start:
{
lean_object* v___x_4662_; lean_object* v___x_4663_; lean_object* v___x_4664_; 
v___x_4662_ = lean_unsigned_to_nat(32u);
v___x_4663_ = lean_mk_empty_array_with_capacity(v___x_4662_);
v___x_4664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4664_, 0, v___x_4663_);
return v___x_4664_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3(void){
_start:
{
size_t v___x_4665_; lean_object* v___x_4666_; lean_object* v___x_4667_; lean_object* v___x_4668_; lean_object* v___x_4669_; lean_object* v___x_4670_; 
v___x_4665_ = ((size_t)5ULL);
v___x_4666_ = lean_unsigned_to_nat(0u);
v___x_4667_ = lean_unsigned_to_nat(32u);
v___x_4668_ = lean_mk_empty_array_with_capacity(v___x_4667_);
v___x_4669_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__2);
v___x_4670_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_4670_, 0, v___x_4669_);
lean_ctor_set(v___x_4670_, 1, v___x_4668_);
lean_ctor_set(v___x_4670_, 2, v___x_4666_);
lean_ctor_set(v___x_4670_, 3, v___x_4666_);
lean_ctor_set_usize(v___x_4670_, 4, v___x_4665_);
return v___x_4670_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__4(void){
_start:
{
lean_object* v___x_4671_; lean_object* v___x_4672_; 
v___x_4671_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_4672_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4672_, 0, v___x_4671_);
lean_ctor_set(v___x_4672_, 1, v___x_4671_);
lean_ctor_set(v___x_4672_, 2, v___x_4671_);
lean_ctor_set(v___x_4672_, 3, v___x_4671_);
lean_ctor_set(v___x_4672_, 4, v___x_4671_);
return v___x_4672_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__5(void){
_start:
{
lean_object* v___x_4673_; lean_object* v___x_4674_; lean_object* v___x_4675_; lean_object* v___x_4676_; 
v___x_4673_ = lean_box(1);
v___x_4674_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3);
v___x_4675_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_4676_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4676_, 0, v___x_4675_);
lean_ctor_set(v___x_4676_, 1, v___x_4674_);
lean_ctor_set(v___x_4676_, 2, v___x_4673_);
return v___x_4676_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__7(void){
_start:
{
lean_object* v___x_4679_; lean_object* v___x_4680_; lean_object* v___x_4681_; 
v___x_4679_ = lean_unsigned_to_nat(1u);
v___x_4680_ = l_Lean_firstFrontendMacroScope;
v___x_4681_ = lean_nat_add(v___x_4680_, v___x_4679_);
return v___x_4681_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__9(void){
_start:
{
lean_object* v___x_4686_; uint64_t v___x_4687_; lean_object* v___x_4688_; 
v___x_4686_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3);
v___x_4687_ = 0ULL;
v___x_4688_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4688_, 0, v___x_4686_);
lean_ctor_set_uint64(v___x_4688_, sizeof(void*)*1, v___x_4687_);
return v___x_4688_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__10(void){
_start:
{
lean_object* v___x_4689_; lean_object* v___x_4690_; lean_object* v___x_4691_; lean_object* v___x_4692_; 
v___x_4689_ = lean_unsigned_to_nat(0u);
v___x_4690_ = l_Lean_Options_empty;
v___x_4691_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__6));
v___x_4692_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_4692_, 0, v___x_4691_);
lean_ctor_set(v___x_4692_, 1, v___x_4690_);
lean_ctor_set(v___x_4692_, 2, v___x_4691_);
lean_ctor_set(v___x_4692_, 3, v___x_4689_);
lean_ctor_set(v___x_4692_, 4, v___x_4689_);
lean_ctor_set(v___x_4692_, 5, v___x_4689_);
lean_ctor_set(v___x_4692_, 6, v___x_4691_);
lean_ctor_set(v___x_4692_, 7, v___x_4691_);
return v___x_4692_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__11(void){
_start:
{
lean_object* v___x_4693_; lean_object* v___x_4694_; lean_object* v___x_4695_; 
v___x_4693_ = l_Lean_NameSet_empty;
v___x_4694_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3);
v___x_4695_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4695_, 0, v___x_4694_);
lean_ctor_set(v___x_4695_, 1, v___x_4694_);
lean_ctor_set(v___x_4695_, 2, v___x_4693_);
return v___x_4695_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__12(void){
_start:
{
lean_object* v___x_4696_; lean_object* v___x_4697_; uint8_t v___x_4698_; lean_object* v___x_4699_; 
v___x_4696_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3);
v___x_4697_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_4698_ = 1;
v___x_4699_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_4699_, 0, v___x_4697_);
lean_ctor_set(v___x_4699_, 1, v___x_4697_);
lean_ctor_set(v___x_4699_, 2, v___x_4696_);
lean_ctor_set_uint8(v___x_4699_, sizeof(void*)*3, v___x_4698_);
return v___x_4699_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__13(void){
_start:
{
lean_object* v___x_4700_; lean_object* v___x_4701_; 
v___x_4700_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_4701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4701_, 0, v___x_4700_);
lean_ctor_set(v___x_4701_, 1, v___x_4700_);
return v___x_4701_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg(lean_object* v_cctx_4702_, lean_object* v_env_4703_, lean_object* v_modName_4704_, lean_object* v_d_4705_, lean_object* v_cacheRef_4706_, lean_object* v_tree_4707_, lean_object* v_act_4708_, lean_object* v_c_4709_){
_start:
{
uint8_t v___x_4711_; 
lean_inc_ref(v_c_4709_);
v___x_4711_ = l_Lean_AsyncConstantInfo_isUnsafe(v_c_4709_);
if (v___x_4711_ == 0)
{
lean_object* v_name_4712_; uint8_t v___x_4713_; 
v_name_4712_ = lean_ctor_get(v_c_4709_, 0);
lean_inc_n(v_name_4712_, 2);
v___x_4713_ = l_Lean_Meta_LazyDiscrTree_blacklistInsertion(v_env_4703_, v_name_4712_);
if (v___x_4713_ == 0)
{
lean_object* v___x_4714_; uint8_t v___x_4715_; lean_object* v___x_4716_; lean_object* v_ngen_4717_; lean_object* v_core_4718_; lean_object* v_meta_4719_; lean_object* v___x_4721_; uint8_t v_isShared_4722_; uint8_t v_isSharedCheck_4845_; 
v___x_4714_ = lean_box(1);
v___x_4715_ = 1;
v___x_4716_ = lean_st_ref_get(v_cacheRef_4706_);
v_ngen_4717_ = lean_ctor_get(v___x_4716_, 0);
v_core_4718_ = lean_ctor_get(v___x_4716_, 1);
v_meta_4719_ = lean_ctor_get(v___x_4716_, 2);
v_isSharedCheck_4845_ = !lean_is_exclusive(v___x_4716_);
if (v_isSharedCheck_4845_ == 0)
{
v___x_4721_ = v___x_4716_;
v_isShared_4722_ = v_isSharedCheck_4845_;
goto v_resetjp_4720_;
}
else
{
lean_inc(v_meta_4719_);
lean_inc(v_core_4718_);
lean_inc(v_ngen_4717_);
lean_dec(v___x_4716_);
v___x_4721_ = lean_box(0);
v_isShared_4722_ = v_isSharedCheck_4845_;
goto v_resetjp_4720_;
}
v_resetjp_4720_:
{
lean_object* v___x_4723_; lean_object* v___x_4724_; lean_object* v___x_4725_; lean_object* v___x_4726_; lean_object* v___x_4727_; lean_object* v___x_4728_; lean_object* v___x_4729_; uint8_t v___x_4730_; uint8_t v___x_4731_; uint8_t v___x_4732_; lean_object* v___x_4733_; lean_object* v___x_4734_; lean_object* v___x_4735_; lean_object* v___x_4736_; lean_object* v___x_4737_; lean_object* v___x_4738_; lean_object* v___x_4739_; lean_object* v___x_4740_; lean_object* v___x_4741_; lean_object* v___x_4742_; lean_object* v___x_4743_; lean_object* v___x_4744_; lean_object* v___x_4745_; lean_object* v___x_4746_; lean_object* v___y_4748_; uint16_t v___y_4749_; lean_object* v_fileName_4750_; lean_object* v_fileMap_4751_; lean_object* v_currNamespace_4752_; lean_object* v_openDecls_4753_; lean_object* v_initHeartbeats_4754_; lean_object* v_maxHeartbeats_4755_; lean_object* v_quotContext_4756_; lean_object* v_currMacroScope_4757_; lean_object* v_cancelTk_x3f_4758_; lean_object* v_inheritedTraceOptions_4759_; lean_object* v_currRecDepth_4760_; lean_object* v_ref_4761_; uint8_t v_suppressElabErrors_4762_; uint8_t v_checkDeprecated_4763_; uint8_t v_isRecordingDeps_4764_; lean_object* v___x_4791_; lean_object* v___x_4792_; lean_object* v_toCold_4793_; lean_object* v_currRecDepth_4794_; lean_object* v_ref_4795_; uint8_t v_suppressElabErrors_4796_; uint8_t v_checkDeprecated_4797_; uint8_t v_isRecordingDeps_4798_; lean_object* v_fileName_4799_; lean_object* v_fileMap_4800_; lean_object* v_options_4801_; lean_object* v_currNamespace_4802_; lean_object* v_openDecls_4803_; lean_object* v_initHeartbeats_4804_; lean_object* v_maxHeartbeats_4805_; lean_object* v_quotContext_4806_; lean_object* v_currMacroScope_4807_; lean_object* v_cancelTk_x3f_4808_; lean_object* v___y_4810_; uint16_t v___y_4811_; uint8_t v___y_4812_; lean_object* v___y_4835_; 
v___x_4723_ = lean_unsigned_to_nat(0u);
v___x_4724_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1);
v___x_4725_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__3);
v___x_4726_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__4, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__4_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__4);
v___x_4727_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4727_, 0, v___x_4724_);
lean_ctor_set(v___x_4727_, 1, v_meta_4719_);
lean_ctor_set(v___x_4727_, 2, v___x_4714_);
lean_ctor_set(v___x_4727_, 3, v___x_4725_);
lean_ctor_set(v___x_4727_, 4, v___x_4726_);
lean_inc_ref(v_ngen_4717_);
v___x_4728_ = l_Lean_Meta_LazyDiscrTree_Cache_empty(v_ngen_4717_);
v___x_4729_ = lean_st_ref_swap(v_cacheRef_4706_, v___x_4728_);
lean_dec(v___x_4729_);
v___x_4730_ = 2;
v___x_4731_ = 0;
v___x_4732_ = 2;
v___x_4733_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_4733_, 0, v___x_4713_);
lean_ctor_set_uint8(v___x_4733_, 1, v___x_4713_);
lean_ctor_set_uint8(v___x_4733_, 2, v___x_4713_);
lean_ctor_set_uint8(v___x_4733_, 3, v___x_4713_);
lean_ctor_set_uint8(v___x_4733_, 4, v___x_4713_);
lean_ctor_set_uint8(v___x_4733_, 5, v___x_4715_);
lean_ctor_set_uint8(v___x_4733_, 6, v___x_4715_);
lean_ctor_set_uint8(v___x_4733_, 7, v___x_4713_);
lean_ctor_set_uint8(v___x_4733_, 8, v___x_4715_);
lean_ctor_set_uint8(v___x_4733_, 9, v___x_4730_);
lean_ctor_set_uint8(v___x_4733_, 10, v___x_4731_);
lean_ctor_set_uint8(v___x_4733_, 11, v___x_4715_);
lean_ctor_set_uint8(v___x_4733_, 12, v___x_4715_);
lean_ctor_set_uint8(v___x_4733_, 13, v___x_4715_);
lean_ctor_set_uint8(v___x_4733_, 14, v___x_4732_);
lean_ctor_set_uint8(v___x_4733_, 15, v___x_4715_);
lean_ctor_set_uint8(v___x_4733_, 16, v___x_4715_);
lean_ctor_set_uint8(v___x_4733_, 17, v___x_4715_);
lean_ctor_set_uint8(v___x_4733_, 18, v___x_4715_);
lean_ctor_set_uint8(v___x_4733_, 19, v___x_4713_);
lean_ctor_set_uint8(v___x_4733_, 20, v___x_4715_);
v___x_4734_ = l_Lean_Meta_Config_toConfigWithKey(v___x_4733_);
v___x_4735_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__5, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__5_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__5);
v___x_4736_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__6));
v___x_4737_ = lean_box(0);
v___x_4738_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4738_, 0, v___x_4734_);
lean_ctor_set(v___x_4738_, 1, v___x_4714_);
lean_ctor_set(v___x_4738_, 2, v___x_4735_);
lean_ctor_set(v___x_4738_, 3, v___x_4736_);
lean_ctor_set(v___x_4738_, 4, v___x_4737_);
lean_ctor_set(v___x_4738_, 5, v___x_4723_);
lean_ctor_set(v___x_4738_, 6, v___x_4737_);
lean_ctor_set_uint8(v___x_4738_, sizeof(void*)*7, v___x_4713_);
lean_ctor_set_uint8(v___x_4738_, sizeof(void*)*7 + 1, v___x_4713_);
lean_ctor_set_uint8(v___x_4738_, sizeof(void*)*7 + 2, v___x_4713_);
lean_ctor_set_uint8(v___x_4738_, sizeof(void*)*7 + 3, v___x_4715_);
v___x_4739_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__7, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__7_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__7);
v___x_4740_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__8));
v___x_4741_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__9, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__9_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__9);
v___x_4742_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__10, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__10_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__10);
v___x_4743_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__11, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__11_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__11);
v___x_4744_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__12, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__12_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__12);
v___x_4745_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_4745_, 0, v_env_4703_);
lean_ctor_set(v___x_4745_, 1, v___x_4739_);
lean_ctor_set(v___x_4745_, 2, v_ngen_4717_);
lean_ctor_set(v___x_4745_, 3, v___x_4740_);
lean_ctor_set(v___x_4745_, 4, v___x_4741_);
lean_ctor_set(v___x_4745_, 5, v_core_4718_);
lean_ctor_set(v___x_4745_, 6, v___x_4742_);
lean_ctor_set(v___x_4745_, 7, v___x_4743_);
lean_ctor_set(v___x_4745_, 8, v___x_4744_);
lean_ctor_set(v___x_4745_, 9, v___x_4736_);
v___x_4746_ = lean_st_mk_ref(v___x_4745_);
v___x_4791_ = l_Lean_inheritedTraceOptions;
v___x_4792_ = lean_st_ref_get(v___x_4791_);
v_toCold_4793_ = lean_ctor_get(v_cctx_4702_, 0);
lean_inc_ref(v_toCold_4793_);
v_currRecDepth_4794_ = lean_ctor_get(v_cctx_4702_, 1);
lean_inc(v_currRecDepth_4794_);
v_ref_4795_ = lean_ctor_get(v_cctx_4702_, 2);
lean_inc(v_ref_4795_);
v_suppressElabErrors_4796_ = lean_ctor_get_uint8(v_cctx_4702_, sizeof(void*)*3 + 2);
v_checkDeprecated_4797_ = lean_ctor_get_uint8(v_cctx_4702_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4798_ = lean_ctor_get_uint8(v_cctx_4702_, sizeof(void*)*3 + 4);
lean_dec_ref(v_cctx_4702_);
v_fileName_4799_ = lean_ctor_get(v_toCold_4793_, 0);
lean_inc_ref(v_fileName_4799_);
v_fileMap_4800_ = lean_ctor_get(v_toCold_4793_, 1);
lean_inc_ref(v_fileMap_4800_);
v_options_4801_ = lean_ctor_get(v_toCold_4793_, 2);
lean_inc_ref(v_options_4801_);
v_currNamespace_4802_ = lean_ctor_get(v_toCold_4793_, 4);
lean_inc(v_currNamespace_4802_);
v_openDecls_4803_ = lean_ctor_get(v_toCold_4793_, 5);
lean_inc(v_openDecls_4803_);
v_initHeartbeats_4804_ = lean_ctor_get(v_toCold_4793_, 6);
lean_inc(v_initHeartbeats_4804_);
v_maxHeartbeats_4805_ = lean_ctor_get(v_toCold_4793_, 7);
lean_inc(v_maxHeartbeats_4805_);
v_quotContext_4806_ = lean_ctor_get(v_toCold_4793_, 8);
lean_inc(v_quotContext_4806_);
v_currMacroScope_4807_ = lean_ctor_get(v_toCold_4793_, 9);
lean_inc(v_currMacroScope_4807_);
v_cancelTk_x3f_4808_ = lean_ctor_get(v_toCold_4793_, 10);
lean_inc(v_cancelTk_x3f_4808_);
lean_dec_ref(v_toCold_4793_);
if (v_isRecordingDeps_4798_ == 0)
{
v___y_4835_ = v_options_4801_;
goto v___jp_4834_;
}
else
{
lean_object* v___x_4844_; 
v___x_4844_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_4801_);
v___y_4835_ = v___x_4844_;
goto v___jp_4834_;
}
v___jp_4747_:
{
lean_object* v___x_4765_; lean_object* v___x_4766_; lean_object* v___x_4767_; lean_object* v___x_4768_; lean_object* v___x_4769_; lean_object* v___x_4770_; 
v___x_4765_ = l_Lean_maxRecDepth;
v___x_4766_ = l_Lean_Option_get___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__0(v___y_4748_, v___x_4765_);
v___x_4767_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_4767_, 0, v_fileName_4750_);
lean_ctor_set(v___x_4767_, 1, v_fileMap_4751_);
lean_ctor_set(v___x_4767_, 2, v___y_4748_);
lean_ctor_set(v___x_4767_, 3, v___x_4766_);
lean_ctor_set(v___x_4767_, 4, v_currNamespace_4752_);
lean_ctor_set(v___x_4767_, 5, v_openDecls_4753_);
lean_ctor_set(v___x_4767_, 6, v_initHeartbeats_4754_);
lean_ctor_set(v___x_4767_, 7, v_maxHeartbeats_4755_);
lean_ctor_set(v___x_4767_, 8, v_quotContext_4756_);
lean_ctor_set(v___x_4767_, 9, v_currMacroScope_4757_);
lean_ctor_set(v___x_4767_, 10, v_cancelTk_x3f_4758_);
lean_ctor_set(v___x_4767_, 11, v_inheritedTraceOptions_4759_);
v___x_4768_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4768_, 0, v___x_4767_);
lean_ctor_set(v___x_4768_, 1, v_currRecDepth_4760_);
lean_ctor_set(v___x_4768_, 2, v_ref_4761_);
lean_ctor_set_uint16(v___x_4768_, sizeof(void*)*3, v___y_4749_);
lean_ctor_set_uint8(v___x_4768_, sizeof(void*)*3 + 2, v_suppressElabErrors_4762_);
lean_ctor_set_uint8(v___x_4768_, sizeof(void*)*3 + 3, v_checkDeprecated_4763_);
lean_ctor_set_uint8(v___x_4768_, sizeof(void*)*3 + 4, v_isRecordingDeps_4764_);
v___x_4769_ = lean_st_mk_ref(v___x_4727_);
lean_inc(v___x_4746_);
lean_inc(v___x_4769_);
lean_inc(v_name_4712_);
v___x_4770_ = lean_apply_7(v_act_4708_, v_name_4712_, v_c_4709_, v___x_4738_, v___x_4769_, v___x_4768_, v___x_4746_, lean_box(0));
if (lean_ptr_tag(v___x_4770_) == 0)
{
lean_object* v_a_4771_; lean_object* v___x_4772_; lean_object* v___x_4773_; lean_object* v_ngen_4774_; lean_object* v_cache_4775_; lean_object* v_cache_4776_; lean_object* v___x_4778_; 
lean_dec(v_name_4712_);
lean_dec(v_modName_4704_);
v_a_4771_ = lean_ctor_get(v___x_4770_, 0);
lean_inc(v_a_4771_);
lean_dec_ref_known(v___x_4770_, 1);
v___x_4772_ = lean_st_ref_get(v___x_4769_);
lean_dec(v___x_4769_);
v___x_4773_ = lean_st_ref_get(v___x_4746_);
lean_dec(v___x_4746_);
v_ngen_4774_ = lean_ctor_get(v___x_4773_, 2);
lean_inc_ref(v_ngen_4774_);
v_cache_4775_ = lean_ctor_get(v___x_4773_, 5);
lean_inc_ref(v_cache_4775_);
lean_dec(v___x_4773_);
v_cache_4776_ = lean_ctor_get(v___x_4772_, 1);
lean_inc_ref(v_cache_4776_);
lean_dec(v___x_4772_);
if (v_isShared_4722_ == 0)
{
lean_ctor_set(v___x_4721_, 2, v_cache_4776_);
lean_ctor_set(v___x_4721_, 1, v_cache_4775_);
lean_ctor_set(v___x_4721_, 0, v_ngen_4774_);
v___x_4778_ = v___x_4721_;
goto v_reusejp_4777_;
}
else
{
lean_object* v_reuseFailAlloc_4785_; 
v_reuseFailAlloc_4785_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4785_, 0, v_ngen_4774_);
lean_ctor_set(v_reuseFailAlloc_4785_, 1, v_cache_4775_);
lean_ctor_set(v_reuseFailAlloc_4785_, 2, v_cache_4776_);
v___x_4778_ = v_reuseFailAlloc_4785_;
goto v_reusejp_4777_;
}
v_reusejp_4777_:
{
lean_object* v___x_4779_; lean_object* v___x_4780_; uint8_t v___x_4781_; 
v___x_4779_ = lean_st_ref_swap(v_cacheRef_4706_, v___x_4778_);
lean_dec(v___x_4779_);
v___x_4780_ = lean_array_get_size(v_a_4771_);
v___x_4781_ = lean_nat_dec_lt(v___x_4723_, v___x_4780_);
if (v___x_4781_ == 0)
{
lean_dec(v_a_4771_);
return v_tree_4707_;
}
else
{
size_t v___x_4782_; size_t v___x_4783_; lean_object* v___x_4784_; 
v___x_4782_ = ((size_t)0ULL);
v___x_4783_ = lean_usize_of_nat(v___x_4780_);
v___x_4784_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg(v_a_4771_, v___x_4782_, v___x_4783_, v_tree_4707_);
lean_dec(v_a_4771_);
return v___x_4784_;
}
}
}
else
{
lean_object* v_a_4786_; lean_object* v___x_4787_; lean_object* v___x_4788_; lean_object* v___x_4789_; lean_object* v___x_4790_; 
lean_dec(v___x_4769_);
lean_dec(v___x_4746_);
lean_del_object(v___x_4721_);
v_a_4786_ = lean_ctor_get(v___x_4770_, 0);
lean_inc(v_a_4786_);
lean_dec_ref_known(v___x_4770_, 1);
v___x_4787_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4787_, 0, v_modName_4704_);
lean_ctor_set(v___x_4787_, 1, v_name_4712_);
lean_ctor_set(v___x_4787_, 2, v_a_4786_);
v___x_4788_ = lean_st_ref_take(v_d_4705_);
v___x_4789_ = lean_array_push(v___x_4788_, v___x_4787_);
v___x_4790_ = lean_st_ref_put(v_d_4705_, v___x_4789_);
return v_tree_4707_;
}
}
v___jp_4809_:
{
lean_object* v___x_4813_; lean_object* v_env_4814_; lean_object* v_nextMacroScope_4815_; lean_object* v_ngen_4816_; lean_object* v_auxDeclNGen_4817_; lean_object* v_traceState_4818_; lean_object* v_recordedDeps_4819_; lean_object* v_messages_4820_; lean_object* v_infoState_4821_; lean_object* v_snapshotTasks_4822_; lean_object* v___x_4824_; uint8_t v_isShared_4825_; uint8_t v_isSharedCheck_4832_; 
v___x_4813_ = lean_st_ref_take(v___x_4746_);
v_env_4814_ = lean_ctor_get(v___x_4813_, 0);
v_nextMacroScope_4815_ = lean_ctor_get(v___x_4813_, 1);
v_ngen_4816_ = lean_ctor_get(v___x_4813_, 2);
v_auxDeclNGen_4817_ = lean_ctor_get(v___x_4813_, 3);
v_traceState_4818_ = lean_ctor_get(v___x_4813_, 4);
v_recordedDeps_4819_ = lean_ctor_get(v___x_4813_, 6);
v_messages_4820_ = lean_ctor_get(v___x_4813_, 7);
v_infoState_4821_ = lean_ctor_get(v___x_4813_, 8);
v_snapshotTasks_4822_ = lean_ctor_get(v___x_4813_, 9);
v_isSharedCheck_4832_ = !lean_is_exclusive(v___x_4813_);
if (v_isSharedCheck_4832_ == 0)
{
lean_object* v_unused_4833_; 
v_unused_4833_ = lean_ctor_get(v___x_4813_, 5);
lean_dec(v_unused_4833_);
v___x_4824_ = v___x_4813_;
v_isShared_4825_ = v_isSharedCheck_4832_;
goto v_resetjp_4823_;
}
else
{
lean_inc(v_snapshotTasks_4822_);
lean_inc(v_infoState_4821_);
lean_inc(v_messages_4820_);
lean_inc(v_recordedDeps_4819_);
lean_inc(v_traceState_4818_);
lean_inc(v_auxDeclNGen_4817_);
lean_inc(v_ngen_4816_);
lean_inc(v_nextMacroScope_4815_);
lean_inc(v_env_4814_);
lean_dec(v___x_4813_);
v___x_4824_ = lean_box(0);
v_isShared_4825_ = v_isSharedCheck_4832_;
goto v_resetjp_4823_;
}
v_resetjp_4823_:
{
lean_object* v___x_4826_; lean_object* v___x_4827_; lean_object* v___x_4829_; 
v___x_4826_ = l_Lean_Kernel_enableDiag(v_env_4814_, v___y_4812_);
v___x_4827_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__13, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__13_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__13);
if (v_isShared_4825_ == 0)
{
lean_ctor_set(v___x_4824_, 5, v___x_4827_);
lean_ctor_set(v___x_4824_, 0, v___x_4826_);
v___x_4829_ = v___x_4824_;
goto v_reusejp_4828_;
}
else
{
lean_object* v_reuseFailAlloc_4831_; 
v_reuseFailAlloc_4831_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4831_, 0, v___x_4826_);
lean_ctor_set(v_reuseFailAlloc_4831_, 1, v_nextMacroScope_4815_);
lean_ctor_set(v_reuseFailAlloc_4831_, 2, v_ngen_4816_);
lean_ctor_set(v_reuseFailAlloc_4831_, 3, v_auxDeclNGen_4817_);
lean_ctor_set(v_reuseFailAlloc_4831_, 4, v_traceState_4818_);
lean_ctor_set(v_reuseFailAlloc_4831_, 5, v___x_4827_);
lean_ctor_set(v_reuseFailAlloc_4831_, 6, v_recordedDeps_4819_);
lean_ctor_set(v_reuseFailAlloc_4831_, 7, v_messages_4820_);
lean_ctor_set(v_reuseFailAlloc_4831_, 8, v_infoState_4821_);
lean_ctor_set(v_reuseFailAlloc_4831_, 9, v_snapshotTasks_4822_);
v___x_4829_ = v_reuseFailAlloc_4831_;
goto v_reusejp_4828_;
}
v_reusejp_4828_:
{
lean_object* v___x_4830_; 
v___x_4830_ = lean_st_ref_put(v___x_4746_, v___x_4829_);
v___y_4748_ = v___y_4810_;
v___y_4749_ = v___y_4811_;
v_fileName_4750_ = v_fileName_4799_;
v_fileMap_4751_ = v_fileMap_4800_;
v_currNamespace_4752_ = v_currNamespace_4802_;
v_openDecls_4753_ = v_openDecls_4803_;
v_initHeartbeats_4754_ = v_initHeartbeats_4804_;
v_maxHeartbeats_4755_ = v_maxHeartbeats_4805_;
v_quotContext_4756_ = v_quotContext_4806_;
v_currMacroScope_4757_ = v_currMacroScope_4807_;
v_cancelTk_x3f_4758_ = v_cancelTk_x3f_4808_;
v_inheritedTraceOptions_4759_ = v___x_4792_;
v_currRecDepth_4760_ = v_currRecDepth_4794_;
v_ref_4761_ = v_ref_4795_;
v_suppressElabErrors_4762_ = v_suppressElabErrors_4796_;
v_checkDeprecated_4763_ = v_checkDeprecated_4797_;
v_isRecordingDeps_4764_ = v_isRecordingDeps_4798_;
goto v___jp_4747_;
}
}
}
v___jp_4834_:
{
uint16_t v___x_4836_; lean_object* v___x_4837_; lean_object* v_env_4838_; uint8_t v___x_4839_; uint16_t v___x_4840_; uint16_t v___x_4841_; uint16_t v___x_4842_; uint8_t v___x_4843_; 
v___x_4836_ = l_Lean_OptionFlags_ofOptions(v___y_4835_);
v___x_4837_ = lean_st_ref_get(v___x_4746_);
v_env_4838_ = lean_ctor_get(v___x_4837_, 0);
lean_inc_ref(v_env_4838_);
lean_dec(v___x_4837_);
v___x_4839_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_4838_);
lean_dec_ref(v_env_4838_);
v___x_4840_ = 512;
v___x_4841_ = lean_uint16_land(v___x_4836_, v___x_4840_);
v___x_4842_ = 0;
v___x_4843_ = lean_uint16_dec_eq(v___x_4841_, v___x_4842_);
if (v___x_4843_ == 0)
{
if (v___x_4839_ == 0)
{
v___y_4810_ = v___y_4835_;
v___y_4811_ = v___x_4836_;
v___y_4812_ = v___x_4715_;
goto v___jp_4809_;
}
else
{
v___y_4748_ = v___y_4835_;
v___y_4749_ = v___x_4836_;
v_fileName_4750_ = v_fileName_4799_;
v_fileMap_4751_ = v_fileMap_4800_;
v_currNamespace_4752_ = v_currNamespace_4802_;
v_openDecls_4753_ = v_openDecls_4803_;
v_initHeartbeats_4754_ = v_initHeartbeats_4804_;
v_maxHeartbeats_4755_ = v_maxHeartbeats_4805_;
v_quotContext_4756_ = v_quotContext_4806_;
v_currMacroScope_4757_ = v_currMacroScope_4807_;
v_cancelTk_x3f_4758_ = v_cancelTk_x3f_4808_;
v_inheritedTraceOptions_4759_ = v___x_4792_;
v_currRecDepth_4760_ = v_currRecDepth_4794_;
v_ref_4761_ = v_ref_4795_;
v_suppressElabErrors_4762_ = v_suppressElabErrors_4796_;
v_checkDeprecated_4763_ = v_checkDeprecated_4797_;
v_isRecordingDeps_4764_ = v_isRecordingDeps_4798_;
goto v___jp_4747_;
}
}
else
{
if (v___x_4839_ == 0)
{
v___y_4748_ = v___y_4835_;
v___y_4749_ = v___x_4836_;
v_fileName_4750_ = v_fileName_4799_;
v_fileMap_4751_ = v_fileMap_4800_;
v_currNamespace_4752_ = v_currNamespace_4802_;
v_openDecls_4753_ = v_openDecls_4803_;
v_initHeartbeats_4754_ = v_initHeartbeats_4804_;
v_maxHeartbeats_4755_ = v_maxHeartbeats_4805_;
v_quotContext_4756_ = v_quotContext_4806_;
v_currMacroScope_4757_ = v_currMacroScope_4807_;
v_cancelTk_x3f_4758_ = v_cancelTk_x3f_4808_;
v_inheritedTraceOptions_4759_ = v___x_4792_;
v_currRecDepth_4760_ = v_currRecDepth_4794_;
v_ref_4761_ = v_ref_4795_;
v_suppressElabErrors_4762_ = v_suppressElabErrors_4796_;
v_checkDeprecated_4763_ = v_checkDeprecated_4797_;
v_isRecordingDeps_4764_ = v_isRecordingDeps_4798_;
goto v___jp_4747_;
}
else
{
v___y_4810_ = v___y_4835_;
v___y_4811_ = v___x_4836_;
v___y_4812_ = v___x_4713_;
goto v___jp_4809_;
}
}
}
}
}
else
{
lean_dec(v_name_4712_);
lean_dec_ref(v_c_4709_);
lean_dec_ref(v_act_4708_);
lean_dec(v_modName_4704_);
lean_dec_ref(v_env_4703_);
lean_dec_ref(v_cctx_4702_);
return v_tree_4707_;
}
}
else
{
lean_dec_ref(v_c_4709_);
lean_dec_ref(v_act_4708_);
lean_dec(v_modName_4704_);
lean_dec_ref(v_env_4703_);
lean_dec_ref(v_cctx_4702_);
return v_tree_4707_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___boxed(lean_object* v_cctx_4846_, lean_object* v_env_4847_, lean_object* v_modName_4848_, lean_object* v_d_4849_, lean_object* v_cacheRef_4850_, lean_object* v_tree_4851_, lean_object* v_act_4852_, lean_object* v_c_4853_, lean_object* v_a_4854_){
_start:
{
lean_object* v_res_4855_; 
v_res_4855_ = l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg(v_cctx_4846_, v_env_4847_, v_modName_4848_, v_d_4849_, v_cacheRef_4850_, v_tree_4851_, v_act_4852_, v_c_4853_);
lean_dec(v_cacheRef_4850_);
lean_dec(v_d_4849_);
return v_res_4855_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData(lean_object* v_00_u03b1_4856_, lean_object* v_cctx_4857_, lean_object* v_env_4858_, lean_object* v_modName_4859_, lean_object* v_d_4860_, lean_object* v_cacheRef_4861_, lean_object* v_tree_4862_, lean_object* v_act_4863_, lean_object* v_c_4864_){
_start:
{
lean_object* v___x_4866_; 
v___x_4866_ = l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg(v_cctx_4857_, v_env_4858_, v_modName_4859_, v_d_4860_, v_cacheRef_4861_, v_tree_4862_, v_act_4863_, v_c_4864_);
return v___x_4866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_addConstImportData___boxed(lean_object* v_00_u03b1_4867_, lean_object* v_cctx_4868_, lean_object* v_env_4869_, lean_object* v_modName_4870_, lean_object* v_d_4871_, lean_object* v_cacheRef_4872_, lean_object* v_tree_4873_, lean_object* v_act_4874_, lean_object* v_c_4875_, lean_object* v_a_4876_){
_start:
{
lean_object* v_res_4877_; 
v_res_4877_ = l_Lean_Meta_LazyDiscrTree_addConstImportData(v_00_u03b1_4867_, v_cctx_4868_, v_env_4869_, v_modName_4870_, v_d_4871_, v_cacheRef_4872_, v_tree_4873_, v_act_4874_, v_c_4875_);
lean_dec(v_cacheRef_4872_);
lean_dec(v_d_4871_);
return v_res_4877_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1(lean_object* v_00_u03b1_4878_, lean_object* v_as_4879_, size_t v_i_4880_, size_t v_stop_4881_, lean_object* v_b_4882_){
_start:
{
lean_object* v___x_4883_; 
v___x_4883_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___redArg(v_as_4879_, v_i_4880_, v_stop_4881_, v_b_4882_);
return v___x_4883_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1___boxed(lean_object* v_00_u03b1_4884_, lean_object* v_as_4885_, lean_object* v_i_4886_, lean_object* v_stop_4887_, lean_object* v_b_4888_){
_start:
{
size_t v_i_boxed_4889_; size_t v_stop_boxed_4890_; lean_object* v_res_4891_; 
v_i_boxed_4889_ = lean_unbox_usize(v_i_4886_);
lean_dec(v_i_4886_);
v_stop_boxed_4890_ = lean_unbox_usize(v_stop_4887_);
lean_dec(v_stop_4887_);
v_res_4891_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_addConstImportData_spec__1(v_00_u03b1_4884_, v_as_4885_, v_i_boxed_4889_, v_stop_boxed_4890_, v_b_4888_);
lean_dec_ref(v_as_4885_);
return v_res_4891_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___closed__0(void){
_start:
{
lean_object* v___x_4892_; lean_object* v___x_4893_; lean_object* v___x_4894_; 
v___x_4892_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__0));
v___x_4893_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1);
v___x_4894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4894_, 0, v___x_4893_);
lean_ctor_set(v___x_4894_, 1, v___x_4892_);
return v___x_4894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg(){
_start:
{
lean_object* v___x_4896_; 
v___x_4896_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___closed__0);
return v___x_4896_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg___boxed(lean_object* v___dummy_4897_){
_start:
{
lean_object* v_res_4898_; 
v_res_4898_ = l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg();
return v_res_4898_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___closed__0(void){
_start:
{
lean_object* v___x_4899_; 
v___x_4899_ = l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___redArg();
return v___x_4899_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults(lean_object* v_00_u03b1_4900_){
_start:
{
lean_object* v___x_4901_; 
v___x_4901_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___closed__0, &l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedInitResults___closed__0);
return v___x_4901_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_append___redArg(lean_object* v_x_4902_, lean_object* v_y_4903_){
_start:
{
lean_object* v_tree_4904_; lean_object* v_errors_4905_; lean_object* v_tree_4906_; lean_object* v_errors_4907_; lean_object* v___x_4909_; uint8_t v_isShared_4910_; uint8_t v_isSharedCheck_4916_; 
v_tree_4904_ = lean_ctor_get(v_x_4902_, 0);
lean_inc_ref(v_tree_4904_);
v_errors_4905_ = lean_ctor_get(v_x_4902_, 1);
lean_inc_ref(v_errors_4905_);
lean_dec_ref(v_x_4902_);
v_tree_4906_ = lean_ctor_get(v_y_4903_, 0);
v_errors_4907_ = lean_ctor_get(v_y_4903_, 1);
v_isSharedCheck_4916_ = !lean_is_exclusive(v_y_4903_);
if (v_isSharedCheck_4916_ == 0)
{
v___x_4909_ = v_y_4903_;
v_isShared_4910_ = v_isSharedCheck_4916_;
goto v_resetjp_4908_;
}
else
{
lean_inc(v_errors_4907_);
lean_inc(v_tree_4906_);
lean_dec(v_y_4903_);
v___x_4909_ = lean_box(0);
v_isShared_4910_ = v_isSharedCheck_4916_;
goto v_resetjp_4908_;
}
v_resetjp_4908_:
{
lean_object* v___x_4911_; lean_object* v___x_4912_; lean_object* v___x_4914_; 
v___x_4911_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_append___redArg(v_tree_4904_, v_tree_4906_);
v___x_4912_ = l_Array_append___redArg(v_errors_4905_, v_errors_4907_);
lean_dec_ref(v_errors_4907_);
if (v_isShared_4910_ == 0)
{
lean_ctor_set(v___x_4909_, 1, v___x_4912_);
lean_ctor_set(v___x_4909_, 0, v___x_4911_);
v___x_4914_ = v___x_4909_;
goto v_reusejp_4913_;
}
else
{
lean_object* v_reuseFailAlloc_4915_; 
v_reuseFailAlloc_4915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4915_, 0, v___x_4911_);
lean_ctor_set(v_reuseFailAlloc_4915_, 1, v___x_4912_);
v___x_4914_ = v_reuseFailAlloc_4915_;
goto v_reusejp_4913_;
}
v_reusejp_4913_:
{
return v___x_4914_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_append(lean_object* v_00_u03b1_4917_, lean_object* v_x_4918_, lean_object* v_y_4919_){
_start:
{
lean_object* v___x_4920_; 
v___x_4920_ = l_Lean_Meta_LazyDiscrTree_InitResults_append___redArg(v_x_4918_, v_y_4919_);
return v___x_4920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg(){
_start:
{
lean_object* v___x_4923_; 
v___x_4923_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg___closed__0));
return v___x_4923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg___boxed(lean_object* v___dummy_4924_){
_start:
{
lean_object* v_res_4925_; 
v_res_4925_ = l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg();
return v_res_4925_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_InitResults_instAppend(lean_object* v_00_u03b1_4926_){
_start:
{
lean_object* v___x_4927_; 
v___x_4927_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg___closed__0));
return v___x_4927_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_toFlat___redArg(lean_object* v_d_4928_, lean_object* v_tree_4929_){
_start:
{
lean_object* v___x_4931_; lean_object* v___x_4932_; lean_object* v___x_4933_; 
v___x_4931_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_ImportData_new___closed__0));
v___x_4932_ = lean_st_ref_swap(v_d_4928_, v___x_4931_);
v___x_4933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4933_, 0, v_tree_4929_);
lean_ctor_set(v___x_4933_, 1, v___x_4932_);
return v___x_4933_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_toFlat___redArg___boxed(lean_object* v_d_4934_, lean_object* v_tree_4935_, lean_object* v_a_4936_){
_start:
{
lean_object* v_res_4937_; 
v_res_4937_ = l_Lean_Meta_LazyDiscrTree_toFlat___redArg(v_d_4934_, v_tree_4935_);
lean_dec(v_d_4934_);
return v_res_4937_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_toFlat(lean_object* v_00_u03b1_4938_, lean_object* v_d_4939_, lean_object* v_tree_4940_){
_start:
{
lean_object* v___x_4942_; 
v___x_4942_ = l_Lean_Meta_LazyDiscrTree_toFlat___redArg(v_d_4939_, v_tree_4940_);
return v___x_4942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_toFlat___boxed(lean_object* v_00_u03b1_4943_, lean_object* v_d_4944_, lean_object* v_tree_4945_, lean_object* v_a_4946_){
_start:
{
lean_object* v_res_4947_; 
v_res_4947_ = l_Lean_Meta_LazyDiscrTree_toFlat(v_00_u03b1_4943_, v_d_4944_, v_tree_4945_);
lean_dec(v_d_4944_);
return v_res_4947_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg(lean_object* v_cctx_4948_, lean_object* v_env_4949_, lean_object* v_act_4950_, lean_object* v_d_4951_, lean_object* v_cacheRef_4952_, lean_object* v_tree_4953_, lean_object* v_mname_4954_, lean_object* v_mdata_4955_, lean_object* v_i_4956_){
_start:
{
lean_object* v_constants_4958_; lean_object* v___x_4959_; uint8_t v___x_4960_; 
v_constants_4958_ = lean_ctor_get(v_mdata_4955_, 2);
v___x_4959_ = lean_array_get_size(v_constants_4958_);
v___x_4960_ = lean_nat_dec_lt(v_i_4956_, v___x_4959_);
if (v___x_4960_ == 0)
{
lean_dec(v_i_4956_);
lean_dec(v_mname_4954_);
lean_dec_ref(v_act_4950_);
lean_dec_ref(v_env_4949_);
lean_dec_ref(v_cctx_4948_);
return v_tree_4953_;
}
else
{
lean_object* v___x_4961_; lean_object* v___x_4962_; lean_object* v___x_4963_; lean_object* v___x_4964_; lean_object* v___x_4965_; 
v___x_4961_ = lean_array_fget_borrowed(v_constants_4958_, v_i_4956_);
lean_inc(v___x_4961_);
v___x_4962_ = l_Lean_AsyncConstantInfo_ofConstantInfo(v___x_4961_);
lean_inc_ref(v_act_4950_);
lean_inc(v_mname_4954_);
lean_inc_ref(v_env_4949_);
lean_inc_ref(v_cctx_4948_);
v___x_4963_ = l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg(v_cctx_4948_, v_env_4949_, v_mname_4954_, v_d_4951_, v_cacheRef_4952_, v_tree_4953_, v_act_4950_, v___x_4962_);
v___x_4964_ = lean_unsigned_to_nat(1u);
v___x_4965_ = lean_nat_add(v_i_4956_, v___x_4964_);
lean_dec(v_i_4956_);
v_tree_4953_ = v___x_4963_;
v_i_4956_ = v___x_4965_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg___boxed(lean_object* v_cctx_4967_, lean_object* v_env_4968_, lean_object* v_act_4969_, lean_object* v_d_4970_, lean_object* v_cacheRef_4971_, lean_object* v_tree_4972_, lean_object* v_mname_4973_, lean_object* v_mdata_4974_, lean_object* v_i_4975_, lean_object* v_a_4976_){
_start:
{
lean_object* v_res_4977_; 
v_res_4977_ = l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg(v_cctx_4967_, v_env_4968_, v_act_4969_, v_d_4970_, v_cacheRef_4971_, v_tree_4972_, v_mname_4973_, v_mdata_4974_, v_i_4975_);
lean_dec_ref(v_mdata_4974_);
lean_dec(v_cacheRef_4971_);
lean_dec(v_d_4970_);
return v_res_4977_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_loadImportedModule(lean_object* v_00_u03b1_4978_, lean_object* v_cctx_4979_, lean_object* v_env_4980_, lean_object* v_act_4981_, lean_object* v_d_4982_, lean_object* v_cacheRef_4983_, lean_object* v_tree_4984_, lean_object* v_mname_4985_, lean_object* v_mdata_4986_, lean_object* v_i_4987_){
_start:
{
lean_object* v___x_4989_; 
v___x_4989_ = l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg(v_cctx_4979_, v_env_4980_, v_act_4981_, v_d_4982_, v_cacheRef_4983_, v_tree_4984_, v_mname_4985_, v_mdata_4986_, v_i_4987_);
return v___x_4989_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_loadImportedModule___boxed(lean_object* v_00_u03b1_4990_, lean_object* v_cctx_4991_, lean_object* v_env_4992_, lean_object* v_act_4993_, lean_object* v_d_4994_, lean_object* v_cacheRef_4995_, lean_object* v_tree_4996_, lean_object* v_mname_4997_, lean_object* v_mdata_4998_, lean_object* v_i_4999_, lean_object* v_a_5000_){
_start:
{
lean_object* v_res_5001_; 
v_res_5001_ = l_Lean_Meta_LazyDiscrTree_loadImportedModule(v_00_u03b1_4990_, v_cctx_4991_, v_env_4992_, v_act_4993_, v_d_4994_, v_cacheRef_4995_, v_tree_4996_, v_mname_4997_, v_mdata_4998_, v_i_4999_);
lean_dec_ref(v_mdata_4998_);
lean_dec(v_cacheRef_4995_);
lean_dec(v_d_4994_);
return v_res_5001_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg(lean_object* v_cctx_5002_, lean_object* v_env_5003_, lean_object* v_act_5004_, lean_object* v_d_5005_, lean_object* v_cacheRef_5006_, lean_object* v_tree_5007_, lean_object* v_start_5008_, lean_object* v_stop_5009_){
_start:
{
uint8_t v___x_5011_; 
v___x_5011_ = lean_nat_dec_lt(v_start_5008_, v_stop_5009_);
if (v___x_5011_ == 0)
{
lean_object* v___x_5012_; 
lean_dec(v_start_5008_);
lean_dec_ref(v_act_5004_);
lean_dec_ref(v_env_5003_);
lean_dec_ref(v_cctx_5002_);
v___x_5012_ = l_Lean_Meta_LazyDiscrTree_toFlat___redArg(v_d_5005_, v_tree_5007_);
return v___x_5012_;
}
else
{
lean_object* v___x_5013_; lean_object* v_moduleNames_5014_; lean_object* v_moduleData_5015_; lean_object* v___x_5016_; lean_object* v___x_5017_; lean_object* v_mname_5018_; lean_object* v_mdata_5019_; lean_object* v___x_5020_; lean_object* v___x_5021_; lean_object* v___x_5022_; lean_object* v___x_5023_; 
v___x_5013_ = l_Lean_Environment_header(v_env_5003_);
v_moduleNames_5014_ = lean_ctor_get(v___x_5013_, 4);
lean_inc_ref(v_moduleNames_5014_);
v_moduleData_5015_ = lean_ctor_get(v___x_5013_, 7);
lean_inc_ref(v_moduleData_5015_);
lean_dec_ref(v___x_5013_);
v___x_5016_ = lean_box(0);
v___x_5017_ = l_Lean_instInhabitedModuleData_default;
v_mname_5018_ = lean_array_get(v___x_5016_, v_moduleNames_5014_, v_start_5008_);
lean_dec_ref(v_moduleNames_5014_);
v_mdata_5019_ = lean_array_get(v___x_5017_, v_moduleData_5015_, v_start_5008_);
lean_dec_ref(v_moduleData_5015_);
v___x_5020_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_act_5004_);
lean_inc_ref(v_env_5003_);
lean_inc_ref(v_cctx_5002_);
v___x_5021_ = l_Lean_Meta_LazyDiscrTree_loadImportedModule___redArg(v_cctx_5002_, v_env_5003_, v_act_5004_, v_d_5005_, v_cacheRef_5006_, v_tree_5007_, v_mname_5018_, v_mdata_5019_, v___x_5020_);
lean_dec(v_mdata_5019_);
v___x_5022_ = lean_unsigned_to_nat(1u);
v___x_5023_ = lean_nat_add(v_start_5008_, v___x_5022_);
lean_dec(v_start_5008_);
v_tree_5007_ = v___x_5021_;
v_start_5008_ = v___x_5023_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg___boxed(lean_object* v_cctx_5025_, lean_object* v_env_5026_, lean_object* v_act_5027_, lean_object* v_d_5028_, lean_object* v_cacheRef_5029_, lean_object* v_tree_5030_, lean_object* v_start_5031_, lean_object* v_stop_5032_, lean_object* v_a_5033_){
_start:
{
lean_object* v_res_5034_; 
v_res_5034_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg(v_cctx_5025_, v_env_5026_, v_act_5027_, v_d_5028_, v_cacheRef_5029_, v_tree_5030_, v_start_5031_, v_stop_5032_);
lean_dec(v_stop_5032_);
lean_dec(v_cacheRef_5029_);
lean_dec(v_d_5028_);
return v_res_5034_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go(lean_object* v_00_u03b1_5035_, lean_object* v_cctx_5036_, lean_object* v_env_5037_, lean_object* v_act_5038_, lean_object* v_d_5039_, lean_object* v_cacheRef_5040_, lean_object* v_tree_5041_, lean_object* v_start_5042_, lean_object* v_stop_5043_){
_start:
{
lean_object* v___x_5045_; 
v___x_5045_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg(v_cctx_5036_, v_env_5037_, v_act_5038_, v_d_5039_, v_cacheRef_5040_, v_tree_5041_, v_start_5042_, v_stop_5043_);
return v___x_5045_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___boxed(lean_object* v_00_u03b1_5046_, lean_object* v_cctx_5047_, lean_object* v_env_5048_, lean_object* v_act_5049_, lean_object* v_d_5050_, lean_object* v_cacheRef_5051_, lean_object* v_tree_5052_, lean_object* v_start_5053_, lean_object* v_stop_5054_, lean_object* v_a_5055_){
_start:
{
lean_object* v_res_5056_; 
v_res_5056_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go(v_00_u03b1_5046_, v_cctx_5047_, v_env_5048_, v_act_5049_, v_d_5050_, v_cacheRef_5051_, v_tree_5052_, v_start_5053_, v_stop_5054_);
lean_dec(v_stop_5054_);
lean_dec(v_cacheRef_5051_);
lean_dec(v_d_5050_);
return v_res_5056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___redArg(lean_object* v_cctx_5057_, lean_object* v_ngen_5058_, lean_object* v_env_5059_, lean_object* v_act_5060_, lean_object* v_start_5061_, lean_object* v_stop_5062_){
_start:
{
lean_object* v___x_5064_; lean_object* v___x_5065_; lean_object* v___x_5066_; lean_object* v___x_5067_; lean_object* v___x_5068_; 
v___x_5064_ = l_Lean_Meta_LazyDiscrTree_Cache_empty(v_ngen_5058_);
v___x_5065_ = lean_st_mk_ref(v___x_5064_);
v___x_5066_ = l_Lean_Meta_LazyDiscrTree_ImportData_new();
v___x_5067_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1);
v___x_5068_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq_go___redArg(v_cctx_5057_, v_env_5059_, v_act_5060_, v___x_5066_, v___x_5065_, v___x_5067_, v_start_5061_, v_stop_5062_);
lean_dec(v___x_5065_);
lean_dec(v___x_5066_);
return v___x_5068_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___redArg___boxed(lean_object* v_cctx_5069_, lean_object* v_ngen_5070_, lean_object* v_env_5071_, lean_object* v_act_5072_, lean_object* v_start_5073_, lean_object* v_stop_5074_, lean_object* v_a_5075_){
_start:
{
lean_object* v_res_5076_; 
v_res_5076_ = l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___redArg(v_cctx_5069_, v_ngen_5070_, v_env_5071_, v_act_5072_, v_start_5073_, v_stop_5074_);
lean_dec(v_stop_5074_);
return v_res_5076_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq(lean_object* v_00_u03b1_5077_, lean_object* v_cctx_5078_, lean_object* v_ngen_5079_, lean_object* v_env_5080_, lean_object* v_act_5081_, lean_object* v_start_5082_, lean_object* v_stop_5083_){
_start:
{
lean_object* v___x_5085_; 
v___x_5085_ = l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___redArg(v_cctx_5078_, v_ngen_5079_, v_env_5080_, v_act_5081_, v_start_5082_, v_stop_5083_);
return v___x_5085_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___boxed(lean_object* v_00_u03b1_5086_, lean_object* v_cctx_5087_, lean_object* v_ngen_5088_, lean_object* v_env_5089_, lean_object* v_act_5090_, lean_object* v_start_5091_, lean_object* v_stop_5092_, lean_object* v_a_5093_){
_start:
{
lean_object* v_res_5094_; 
v_res_5094_ = l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq(v_00_u03b1_5086_, v_cctx_5087_, v_ngen_5088_, v_env_5089_, v_act_5090_, v_start_5091_, v_stop_5092_);
lean_dec(v_stop_5092_);
return v_res_5094_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___redArg___lam__0(lean_object* v_inst_5095_, lean_object* v_x1_5096_, lean_object* v_x2_5097_){
_start:
{
lean_object* v___x_5098_; lean_object* v___x_5099_; 
v___x_5098_ = lean_task_get_own(v_x2_5097_);
v___x_5099_ = lean_apply_2(v_inst_5095_, v_x1_5096_, v___x_5098_);
return v___x_5099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___redArg(lean_object* v_inst_5100_, lean_object* v_z_5101_, lean_object* v_tasks_5102_){
_start:
{
lean_object* v___x_5103_; lean_object* v___x_5104_; lean_object* v___x_5105_; uint8_t v___x_5106_; 
v___x_5103_ = lean_unsigned_to_nat(0u);
v___x_5104_ = lean_array_get_size(v_tasks_5102_);
v___x_5105_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___redArg___lam__1___closed__9));
v___x_5106_ = lean_nat_dec_lt(v___x_5103_, v___x_5104_);
if (v___x_5106_ == 0)
{
lean_dec_ref(v_tasks_5102_);
lean_dec(v_inst_5100_);
return v_z_5101_;
}
else
{
lean_object* v___f_5107_; size_t v___x_5108_; size_t v___x_5109_; lean_object* v___x_5110_; 
v___f_5107_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_combineGet___redArg___lam__0), 3, 1);
lean_closure_set(v___f_5107_, 0, v_inst_5100_);
v___x_5108_ = ((size_t)0ULL);
v___x_5109_ = lean_usize_of_nat(v___x_5104_);
v___x_5110_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_5105_, v___f_5107_, v_tasks_5102_, v___x_5108_, v___x_5109_, v_z_5101_);
return v___x_5110_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet(lean_object* v_00_u03b1_5111_, lean_object* v_inst_5112_, lean_object* v_z_5113_, lean_object* v_tasks_5114_){
_start:
{
lean_object* v___x_5115_; 
v___x_5115_ = l_Lean_Meta_LazyDiscrTree_combineGet___redArg(v_inst_5112_, v_z_5113_, v_tasks_5114_);
return v___x_5115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg___lam__0(lean_object* v_toPure_5116_, lean_object* v___x_5117_, lean_object* v_____r_5118_){
_start:
{
lean_object* v___x_5119_; 
v___x_5119_ = lean_apply_2(v_toPure_5116_, lean_box(0), v___x_5117_);
return v___x_5119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg___lam__1(lean_object* v_toPure_5120_, lean_object* v_setNGen_5121_, lean_object* v_toBind_5122_, lean_object* v_ngen_5123_){
_start:
{
lean_object* v_namePrefix_5124_; lean_object* v_idx_5125_; lean_object* v___x_5127_; uint8_t v_isShared_5128_; uint8_t v_isSharedCheck_5139_; 
v_namePrefix_5124_ = lean_ctor_get(v_ngen_5123_, 0);
v_idx_5125_ = lean_ctor_get(v_ngen_5123_, 1);
v_isSharedCheck_5139_ = !lean_is_exclusive(v_ngen_5123_);
if (v_isSharedCheck_5139_ == 0)
{
v___x_5127_ = v_ngen_5123_;
v_isShared_5128_ = v_isSharedCheck_5139_;
goto v_resetjp_5126_;
}
else
{
lean_inc(v_idx_5125_);
lean_inc(v_namePrefix_5124_);
lean_dec(v_ngen_5123_);
v___x_5127_ = lean_box(0);
v_isShared_5128_ = v_isSharedCheck_5139_;
goto v_resetjp_5126_;
}
v_resetjp_5126_:
{
lean_object* v___x_5129_; lean_object* v___x_5130_; lean_object* v___x_5132_; 
lean_inc(v_idx_5125_);
lean_inc(v_namePrefix_5124_);
v___x_5129_ = l_Lean_Name_num___override(v_namePrefix_5124_, v_idx_5125_);
v___x_5130_ = lean_unsigned_to_nat(1u);
if (v_isShared_5128_ == 0)
{
lean_ctor_set(v___x_5127_, 1, v___x_5130_);
lean_ctor_set(v___x_5127_, 0, v___x_5129_);
v___x_5132_ = v___x_5127_;
goto v_reusejp_5131_;
}
else
{
lean_object* v_reuseFailAlloc_5138_; 
v_reuseFailAlloc_5138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5138_, 0, v___x_5129_);
lean_ctor_set(v_reuseFailAlloc_5138_, 1, v___x_5130_);
v___x_5132_ = v_reuseFailAlloc_5138_;
goto v_reusejp_5131_;
}
v_reusejp_5131_:
{
lean_object* v___f_5133_; lean_object* v___x_5134_; lean_object* v___x_5135_; lean_object* v___x_5136_; lean_object* v___x_5137_; 
v___f_5133_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg___lam__0), 3, 2);
lean_closure_set(v___f_5133_, 0, v_toPure_5120_);
lean_closure_set(v___f_5133_, 1, v___x_5132_);
v___x_5134_ = lean_nat_add(v_idx_5125_, v___x_5130_);
lean_dec(v_idx_5125_);
v___x_5135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5135_, 0, v_namePrefix_5124_);
lean_ctor_set(v___x_5135_, 1, v___x_5134_);
v___x_5136_ = lean_apply_1(v_setNGen_5121_, v___x_5135_);
v___x_5137_ = lean_apply_4(v_toBind_5122_, lean_box(0), lean_box(0), v___x_5136_, v___f_5133_);
return v___x_5137_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg(lean_object* v_inst_5140_, lean_object* v_inst_5141_){
_start:
{
lean_object* v_toApplicative_5142_; lean_object* v_toBind_5143_; lean_object* v_getNGen_5144_; lean_object* v_setNGen_5145_; lean_object* v_toPure_5146_; lean_object* v___f_5147_; lean_object* v___x_5148_; 
v_toApplicative_5142_ = lean_ctor_get(v_inst_5140_, 0);
lean_inc_ref(v_toApplicative_5142_);
v_toBind_5143_ = lean_ctor_get(v_inst_5140_, 1);
lean_inc_n(v_toBind_5143_, 2);
lean_dec_ref(v_inst_5140_);
v_getNGen_5144_ = lean_ctor_get(v_inst_5141_, 0);
lean_inc(v_getNGen_5144_);
v_setNGen_5145_ = lean_ctor_get(v_inst_5141_, 1);
lean_inc(v_setNGen_5145_);
lean_dec_ref(v_inst_5141_);
v_toPure_5146_ = lean_ctor_get(v_toApplicative_5142_, 1);
lean_inc(v_toPure_5146_);
lean_dec_ref(v_toApplicative_5142_);
v___f_5147_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg___lam__1), 4, 3);
lean_closure_set(v___f_5147_, 0, v_toPure_5146_);
lean_closure_set(v___f_5147_, 1, v_setNGen_5145_);
lean_closure_set(v___f_5147_, 2, v_toBind_5143_);
v___x_5148_ = lean_apply_4(v_toBind_5143_, lean_box(0), lean_box(0), v_getNGen_5144_, v___f_5147_);
return v___x_5148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen(lean_object* v_M_5149_, lean_object* v_inst_5150_, lean_object* v_inst_5151_){
_start:
{
lean_object* v___x_5152_; 
v___x_5152_ = l_Lean_Meta_LazyDiscrTree_getChildNgen___redArg(v_inst_5150_, v_inst_5151_);
return v___x_5152_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg(lean_object* v_cctx_5153_, lean_object* v_env_5154_, lean_object* v_modName_5155_, lean_object* v_d_5156_, lean_object* v_val_5157_, lean_object* v_act_5158_, lean_object* v_as_5159_, size_t v_sz_5160_, size_t v_i_5161_, lean_object* v_b_5162_){
_start:
{
uint8_t v___x_5164_; 
v___x_5164_ = lean_usize_dec_lt(v_i_5161_, v_sz_5160_);
if (v___x_5164_ == 0)
{
lean_dec_ref(v_act_5158_);
lean_dec(v_modName_5155_);
lean_dec_ref(v_env_5154_);
lean_dec_ref(v_cctx_5153_);
return v_b_5162_;
}
else
{
lean_object* v_a_5165_; lean_object* v___x_5166_; size_t v___x_5167_; size_t v___x_5168_; 
v_a_5165_ = lean_array_uget_borrowed(v_as_5159_, v_i_5161_);
lean_inc(v_a_5165_);
lean_inc_ref(v_act_5158_);
lean_inc(v_modName_5155_);
lean_inc_ref(v_env_5154_);
lean_inc_ref(v_cctx_5153_);
v___x_5166_ = l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg(v_cctx_5153_, v_env_5154_, v_modName_5155_, v_d_5156_, v_val_5157_, v_b_5162_, v_act_5158_, v_a_5165_);
v___x_5167_ = ((size_t)1ULL);
v___x_5168_ = lean_usize_add(v_i_5161_, v___x_5167_);
v_i_5161_ = v___x_5168_;
v_b_5162_ = v___x_5166_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg___boxed(lean_object* v_cctx_5170_, lean_object* v_env_5171_, lean_object* v_modName_5172_, lean_object* v_d_5173_, lean_object* v_val_5174_, lean_object* v_act_5175_, lean_object* v_as_5176_, lean_object* v_sz_5177_, lean_object* v_i_5178_, lean_object* v_b_5179_, lean_object* v___y_5180_){
_start:
{
size_t v_sz_boxed_5181_; size_t v_i_boxed_5182_; lean_object* v_res_5183_; 
v_sz_boxed_5181_ = lean_unbox_usize(v_sz_5177_);
lean_dec(v_sz_5177_);
v_i_boxed_5182_ = lean_unbox_usize(v_i_5178_);
lean_dec(v_i_5178_);
v_res_5183_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg(v_cctx_5170_, v_env_5171_, v_modName_5172_, v_d_5173_, v_val_5174_, v_act_5175_, v_as_5176_, v_sz_boxed_5181_, v_i_boxed_5182_, v_b_5179_);
lean_dec_ref(v_as_5176_);
lean_dec(v_val_5174_);
lean_dec(v_d_5173_);
return v_res_5183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg(lean_object* v_cctx_5184_, lean_object* v_ngen_5185_, lean_object* v_env_5186_, lean_object* v_d_5187_, lean_object* v_act_5188_){
_start:
{
lean_object* v___x_5190_; lean_object* v_mainModule_5191_; lean_object* v___x_5192_; lean_object* v___x_5193_; lean_object* v___x_5194_; uint8_t v___x_5195_; lean_object* v___x_5196_; size_t v_sz_5197_; size_t v___x_5198_; lean_object* v___x_5199_; 
v___x_5190_ = l_Lean_Environment_header(v_env_5186_);
v_mainModule_5191_ = lean_ctor_get(v___x_5190_, 0);
lean_inc(v_mainModule_5191_);
lean_dec_ref(v___x_5190_);
v___x_5192_ = l_Lean_Meta_LazyDiscrTree_Cache_empty(v_ngen_5185_);
v___x_5193_ = lean_st_mk_ref(v___x_5192_);
v___x_5194_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedPreDiscrTree_default___redArg___closed__1);
v___x_5195_ = 1;
v___x_5196_ = l_Lean_Environment_getLocalConstantInfos(v_env_5186_, v___x_5195_);
v_sz_5197_ = lean_array_size(v___x_5196_);
v___x_5198_ = ((size_t)0ULL);
v___x_5199_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg(v_cctx_5184_, v_env_5186_, v_mainModule_5191_, v_d_5187_, v___x_5193_, v_act_5188_, v___x_5196_, v_sz_5197_, v___x_5198_, v___x_5194_);
lean_dec_ref(v___x_5196_);
lean_dec(v___x_5193_);
return v___x_5199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg___boxed(lean_object* v_cctx_5200_, lean_object* v_ngen_5201_, lean_object* v_env_5202_, lean_object* v_d_5203_, lean_object* v_act_5204_, lean_object* v_a_5205_){
_start:
{
lean_object* v_res_5206_; 
v_res_5206_ = l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg(v_cctx_5200_, v_ngen_5201_, v_env_5202_, v_d_5203_, v_act_5204_);
lean_dec(v_d_5203_);
return v_res_5206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree(lean_object* v_00_u03b1_5207_, lean_object* v_cctx_5208_, lean_object* v_ngen_5209_, lean_object* v_env_5210_, lean_object* v_d_5211_, lean_object* v_act_5212_){
_start:
{
lean_object* v___x_5214_; 
v___x_5214_ = l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg(v_cctx_5208_, v_ngen_5209_, v_env_5210_, v_d_5211_, v_act_5212_);
return v___x_5214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___boxed(lean_object* v_00_u03b1_5215_, lean_object* v_cctx_5216_, lean_object* v_ngen_5217_, lean_object* v_env_5218_, lean_object* v_d_5219_, lean_object* v_act_5220_, lean_object* v_a_5221_){
_start:
{
lean_object* v_res_5222_; 
v_res_5222_ = l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree(v_00_u03b1_5215_, v_cctx_5216_, v_ngen_5217_, v_env_5218_, v_d_5219_, v_act_5220_);
lean_dec(v_d_5219_);
return v_res_5222_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0(lean_object* v_00_u03b1_5223_, lean_object* v_cctx_5224_, lean_object* v_env_5225_, lean_object* v_modName_5226_, lean_object* v_d_5227_, lean_object* v_val_5228_, lean_object* v_act_5229_, lean_object* v_as_5230_, size_t v_sz_5231_, size_t v_i_5232_, lean_object* v_b_5233_){
_start:
{
lean_object* v___x_5235_; 
v___x_5235_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___redArg(v_cctx_5224_, v_env_5225_, v_modName_5226_, v_d_5227_, v_val_5228_, v_act_5229_, v_as_5230_, v_sz_5231_, v_i_5232_, v_b_5233_);
return v___x_5235_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0___boxed(lean_object* v_00_u03b1_5236_, lean_object* v_cctx_5237_, lean_object* v_env_5238_, lean_object* v_modName_5239_, lean_object* v_d_5240_, lean_object* v_val_5241_, lean_object* v_act_5242_, lean_object* v_as_5243_, lean_object* v_sz_5244_, lean_object* v_i_5245_, lean_object* v_b_5246_, lean_object* v___y_5247_){
_start:
{
size_t v_sz_boxed_5248_; size_t v_i_boxed_5249_; lean_object* v_res_5250_; 
v_sz_boxed_5248_ = lean_unbox_usize(v_sz_5244_);
lean_dec(v_sz_5244_);
v_i_boxed_5249_ = lean_unbox_usize(v_i_5245_);
lean_dec(v_i_5245_);
v_res_5250_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree_spec__0(v_00_u03b1_5236_, v_cctx_5237_, v_env_5238_, v_modName_5239_, v_d_5240_, v_val_5241_, v_act_5242_, v_as_5243_, v_sz_boxed_5248_, v_i_boxed_5249_, v_b_5246_);
lean_dec_ref(v_as_5243_);
lean_dec(v_val_5241_);
lean_dec(v_d_5240_);
return v_res_5250_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(lean_object* v_x_5251_, lean_object* v_x_5252_, lean_object* v___y_5253_, lean_object* v___y_5254_, lean_object* v___y_5255_, lean_object* v___y_5256_){
_start:
{
if (!lean_is_scalar(v_x_5252_))
{
lean_object* v_head_5259_; lean_object* v_tail_5260_; lean_object* v___x_5261_; 
v_head_5259_ = lean_ctor_get(v_x_5252_, 0);
lean_inc(v_head_5259_);
v_tail_5260_ = lean_ctor_get(v_x_5252_, 1);
lean_inc(v_tail_5260_);
lean_dec_ref_known(v_x_5252_, 2);
v___x_5261_ = l_Lean_Meta_LazyDiscrTree_dropKey___redArg(v_x_5251_, v_head_5259_, v___y_5253_, v___y_5254_, v___y_5255_, v___y_5256_);
if (lean_ptr_tag(v___x_5261_) == 0)
{
lean_object* v_a_5262_; 
v_a_5262_ = lean_ctor_get(v___x_5261_, 0);
lean_inc(v_a_5262_);
lean_dec_ref_known(v___x_5261_, 1);
v_x_5251_ = v_a_5262_;
v_x_5252_ = v_tail_5260_;
goto _start;
}
else
{
lean_dec(v_tail_5260_);
return v___x_5261_;
}
}
else
{
lean_object* v___x_5258_; 
v___x_5258_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5258_, 0, v_x_5251_);
return v___x_5258_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg___boxed(lean_object* v_x_5264_, lean_object* v_x_5265_, lean_object* v___y_5266_, lean_object* v___y_5267_, lean_object* v___y_5268_, lean_object* v___y_5269_, lean_object* v___y_5270_){
_start:
{
lean_object* v_res_5271_; 
v_res_5271_ = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v_x_5264_, v_x_5265_, v___y_5266_, v___y_5267_, v___y_5268_, v___y_5269_);
lean_dec(v___y_5269_);
lean_dec_ref(v___y_5268_);
lean_dec(v___y_5267_);
lean_dec_ref(v___y_5266_);
return v_res_5271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeys___redArg(lean_object* v_t_5272_, lean_object* v_keys_5273_, lean_object* v_a_5274_, lean_object* v_a_5275_, lean_object* v_a_5276_, lean_object* v_a_5277_){
_start:
{
lean_object* v___x_5279_; 
v___x_5279_ = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v_t_5272_, v_keys_5273_, v_a_5274_, v_a_5275_, v_a_5276_, v_a_5277_);
return v___x_5279_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeys___redArg___boxed(lean_object* v_t_5280_, lean_object* v_keys_5281_, lean_object* v_a_5282_, lean_object* v_a_5283_, lean_object* v_a_5284_, lean_object* v_a_5285_, lean_object* v_a_5286_){
_start:
{
lean_object* v_res_5287_; 
v_res_5287_ = l_Lean_Meta_LazyDiscrTree_dropKeys___redArg(v_t_5280_, v_keys_5281_, v_a_5282_, v_a_5283_, v_a_5284_, v_a_5285_);
lean_dec(v_a_5285_);
lean_dec_ref(v_a_5284_);
lean_dec(v_a_5283_);
lean_dec_ref(v_a_5282_);
return v_res_5287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeys(lean_object* v_00_u03b1_5288_, lean_object* v_t_5289_, lean_object* v_keys_5290_, lean_object* v_a_5291_, lean_object* v_a_5292_, lean_object* v_a_5293_, lean_object* v_a_5294_){
_start:
{
lean_object* v___x_5296_; 
v___x_5296_ = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v_t_5289_, v_keys_5290_, v_a_5291_, v_a_5292_, v_a_5293_, v_a_5294_);
return v___x_5296_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_dropKeys___boxed(lean_object* v_00_u03b1_5297_, lean_object* v_t_5298_, lean_object* v_keys_5299_, lean_object* v_a_5300_, lean_object* v_a_5301_, lean_object* v_a_5302_, lean_object* v_a_5303_, lean_object* v_a_5304_){
_start:
{
lean_object* v_res_5305_; 
v_res_5305_ = l_Lean_Meta_LazyDiscrTree_dropKeys(v_00_u03b1_5297_, v_t_5298_, v_keys_5299_, v_a_5300_, v_a_5301_, v_a_5302_, v_a_5303_);
lean_dec(v_a_5303_);
lean_dec_ref(v_a_5302_);
lean_dec(v_a_5301_);
lean_dec_ref(v_a_5300_);
return v_res_5305_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0(lean_object* v_00_u03b1_5306_, lean_object* v_x_5307_, lean_object* v_x_5308_, lean_object* v___y_5309_, lean_object* v___y_5310_, lean_object* v___y_5311_, lean_object* v___y_5312_){
_start:
{
lean_object* v___x_5314_; 
v___x_5314_ = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v_x_5307_, v_x_5308_, v___y_5309_, v___y_5310_, v___y_5311_, v___y_5312_);
return v___x_5314_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___boxed(lean_object* v_00_u03b1_5315_, lean_object* v_x_5316_, lean_object* v_x_5317_, lean_object* v___y_5318_, lean_object* v___y_5319_, lean_object* v___y_5320_, lean_object* v___y_5321_, lean_object* v___y_5322_){
_start:
{
lean_object* v_res_5323_; 
v_res_5323_ = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0(v_00_u03b1_5315_, v_x_5316_, v_x_5317_, v___y_5318_, v___y_5319_, v___y_5320_, v___y_5321_);
lean_dec(v___y_5321_);
lean_dec_ref(v___y_5320_);
lean_dec(v___y_5319_);
lean_dec_ref(v___y_5318_);
return v_res_5323_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg(lean_object* v_as_5324_, size_t v_sz_5325_, size_t v_i_5326_, lean_object* v_b_5327_, lean_object* v___y_5328_, lean_object* v___y_5329_, lean_object* v___y_5330_, lean_object* v___y_5331_, lean_object* v___y_5332_){
_start:
{
uint8_t v___x_5334_; 
v___x_5334_ = lean_usize_dec_lt(v_i_5326_, v_sz_5325_);
if (v___x_5334_ == 0)
{
lean_object* v___x_5335_; 
v___x_5335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5335_, 0, v_b_5327_);
return v___x_5335_;
}
else
{
lean_object* v_a_5336_; lean_object* v___x_5337_; 
v_a_5336_ = lean_array_uget_borrowed(v_as_5324_, v_i_5326_);
v___x_5337_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg(v_a_5336_, v_b_5327_, v___y_5328_, v___y_5329_, v___y_5330_, v___y_5331_, v___y_5332_);
if (lean_ptr_tag(v___x_5337_) == 0)
{
lean_object* v_a_5338_; lean_object* v___x_5340_; uint8_t v_isShared_5341_; uint8_t v_isSharedCheck_5350_; 
v_a_5338_ = lean_ctor_get(v___x_5337_, 0);
v_isSharedCheck_5350_ = !lean_is_exclusive(v___x_5337_);
if (v_isSharedCheck_5350_ == 0)
{
v___x_5340_ = v___x_5337_;
v_isShared_5341_ = v_isSharedCheck_5350_;
goto v_resetjp_5339_;
}
else
{
lean_inc(v_a_5338_);
lean_dec(v___x_5337_);
v___x_5340_ = lean_box(0);
v_isShared_5341_ = v_isSharedCheck_5350_;
goto v_resetjp_5339_;
}
v_resetjp_5339_:
{
if (lean_obj_tag(v_a_5338_) == 0)
{
lean_object* v_a_5342_; lean_object* v___x_5344_; 
v_a_5342_ = lean_ctor_get(v_a_5338_, 0);
lean_inc(v_a_5342_);
lean_dec_ref_known(v_a_5338_, 1);
if (v_isShared_5341_ == 0)
{
lean_ctor_set(v___x_5340_, 0, v_a_5342_);
v___x_5344_ = v___x_5340_;
goto v_reusejp_5343_;
}
else
{
lean_object* v_reuseFailAlloc_5345_; 
v_reuseFailAlloc_5345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5345_, 0, v_a_5342_);
v___x_5344_ = v_reuseFailAlloc_5345_;
goto v_reusejp_5343_;
}
v_reusejp_5343_:
{
return v___x_5344_;
}
}
else
{
lean_object* v_a_5346_; size_t v___x_5347_; size_t v___x_5348_; 
lean_del_object(v___x_5340_);
v_a_5346_ = lean_ctor_get(v_a_5338_, 0);
lean_inc(v_a_5346_);
lean_dec_ref_known(v_a_5338_, 1);
v___x_5347_ = ((size_t)1ULL);
v___x_5348_ = lean_usize_add(v_i_5326_, v___x_5347_);
v_i_5326_ = v___x_5348_;
v_b_5327_ = v_a_5346_;
goto _start;
}
}
}
else
{
lean_object* v_a_5351_; lean_object* v___x_5353_; uint8_t v_isShared_5354_; uint8_t v_isSharedCheck_5358_; 
v_a_5351_ = lean_ctor_get(v___x_5337_, 0);
v_isSharedCheck_5358_ = !lean_is_exclusive(v___x_5337_);
if (v_isSharedCheck_5358_ == 0)
{
v___x_5353_ = v___x_5337_;
v_isShared_5354_ = v_isSharedCheck_5358_;
goto v_resetjp_5352_;
}
else
{
lean_inc(v_a_5351_);
lean_dec(v___x_5337_);
v___x_5353_ = lean_box(0);
v_isShared_5354_ = v_isSharedCheck_5358_;
goto v_resetjp_5352_;
}
v_resetjp_5352_:
{
lean_object* v___x_5356_; 
if (v_isShared_5354_ == 0)
{
v___x_5356_ = v___x_5353_;
goto v_reusejp_5355_;
}
else
{
lean_object* v_reuseFailAlloc_5357_; 
v_reuseFailAlloc_5357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5357_, 0, v_a_5351_);
v___x_5356_ = v_reuseFailAlloc_5357_;
goto v_reusejp_5355_;
}
v_reusejp_5355_:
{
return v___x_5356_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(lean_object* v_next_5359_, lean_object* v_a_5360_, lean_object* v_a_5361_, lean_object* v_a_5362_, lean_object* v_a_5363_, lean_object* v_a_5364_){
_start:
{
lean_object* v___x_5366_; uint8_t v___x_5367_; 
v___x_5366_ = lean_unsigned_to_nat(0u);
v___x_5367_ = lean_nat_dec_eq(v_next_5359_, v___x_5366_);
if (v___x_5367_ == 0)
{
lean_object* v___x_5368_; 
v___x_5368_ = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_next_5359_, v_a_5360_, v_a_5361_, v_a_5362_, v_a_5363_, v_a_5364_);
if (lean_ptr_tag(v___x_5368_) == 0)
{
lean_object* v_a_5369_; lean_object* v_snd_5370_; lean_object* v_fst_5371_; lean_object* v_fst_5372_; lean_object* v_snd_5373_; lean_object* v___x_5374_; 
v_a_5369_ = lean_ctor_get(v___x_5368_, 0);
lean_inc(v_a_5369_);
lean_dec_ref_known(v___x_5368_, 1);
v_snd_5370_ = lean_ctor_get(v_a_5369_, 1);
lean_inc(v_snd_5370_);
v_fst_5371_ = lean_ctor_get(v_a_5369_, 0);
lean_inc(v_fst_5371_);
lean_dec(v_a_5369_);
v_fst_5372_ = lean_ctor_get(v_snd_5370_, 0);
lean_inc(v_fst_5372_);
v_snd_5373_ = lean_ctor_get(v_snd_5370_, 1);
lean_inc(v_snd_5373_);
lean_dec(v_snd_5370_);
v___x_5374_ = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(v_fst_5372_, v_a_5360_, v_a_5361_, v_a_5362_, v_a_5363_, v_a_5364_);
if (lean_ptr_tag(v___x_5374_) == 0)
{
lean_object* v_a_5375_; lean_object* v_buckets_5376_; lean_object* v___x_5377_; size_t v_sz_5378_; size_t v___x_5379_; lean_object* v___x_5380_; 
v_a_5375_ = lean_ctor_get(v___x_5374_, 0);
lean_inc(v_a_5375_);
lean_dec_ref_known(v___x_5374_, 1);
v_buckets_5376_ = lean_ctor_get(v_snd_5373_, 1);
v___x_5377_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v_sz_5378_ = lean_array_size(v_buckets_5376_);
v___x_5379_ = ((size_t)0ULL);
v___x_5380_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg(v_buckets_5376_, v_sz_5378_, v___x_5379_, v___x_5377_, v_a_5360_, v_a_5361_, v_a_5362_, v_a_5363_, v_a_5364_);
if (lean_ptr_tag(v___x_5380_) == 0)
{
lean_object* v_a_5381_; lean_object* v___x_5383_; uint8_t v_isShared_5384_; uint8_t v_isSharedCheck_5394_; 
v_a_5381_ = lean_ctor_get(v___x_5380_, 0);
v_isSharedCheck_5394_ = !lean_is_exclusive(v___x_5380_);
if (v_isSharedCheck_5394_ == 0)
{
v___x_5383_ = v___x_5380_;
v_isShared_5384_ = v_isSharedCheck_5394_;
goto v_resetjp_5382_;
}
else
{
lean_inc(v_a_5381_);
lean_dec(v___x_5380_);
v___x_5383_ = lean_box(0);
v_isShared_5384_ = v_isSharedCheck_5394_;
goto v_resetjp_5382_;
}
v_resetjp_5382_:
{
lean_object* v___x_5385_; lean_object* v___x_5386_; lean_object* v___x_5387_; lean_object* v___x_5388_; lean_object* v___x_5389_; lean_object* v___x_5390_; lean_object* v___x_5392_; 
v___x_5385_ = lean_st_ref_take(v_a_5360_);
v___x_5386_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5386_, 0, v___x_5377_);
lean_ctor_set(v___x_5386_, 1, v_fst_5372_);
lean_ctor_set(v___x_5386_, 2, v_snd_5373_);
lean_ctor_set(v___x_5386_, 3, v___x_5377_);
v___x_5387_ = lean_array_set(v___x_5385_, v_next_5359_, v___x_5386_);
v___x_5388_ = lean_st_ref_put(v_a_5360_, v___x_5387_);
v___x_5389_ = l_Array_append___redArg(v_fst_5371_, v_a_5375_);
lean_dec(v_a_5375_);
v___x_5390_ = l_Array_append___redArg(v___x_5389_, v_a_5381_);
lean_dec(v_a_5381_);
if (v_isShared_5384_ == 0)
{
lean_ctor_set(v___x_5383_, 0, v___x_5390_);
v___x_5392_ = v___x_5383_;
goto v_reusejp_5391_;
}
else
{
lean_object* v_reuseFailAlloc_5393_; 
v_reuseFailAlloc_5393_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5393_, 0, v___x_5390_);
v___x_5392_ = v_reuseFailAlloc_5393_;
goto v_reusejp_5391_;
}
v_reusejp_5391_:
{
return v___x_5392_;
}
}
}
else
{
lean_dec(v_a_5375_);
lean_dec(v_snd_5373_);
lean_dec(v_fst_5372_);
lean_dec(v_fst_5371_);
return v___x_5380_;
}
}
else
{
lean_dec(v_snd_5373_);
lean_dec(v_fst_5372_);
lean_dec(v_fst_5371_);
return v___x_5374_;
}
}
else
{
lean_object* v_a_5395_; lean_object* v___x_5397_; uint8_t v_isShared_5398_; uint8_t v_isSharedCheck_5402_; 
v_a_5395_ = lean_ctor_get(v___x_5368_, 0);
v_isSharedCheck_5402_ = !lean_is_exclusive(v___x_5368_);
if (v_isSharedCheck_5402_ == 0)
{
v___x_5397_ = v___x_5368_;
v_isShared_5398_ = v_isSharedCheck_5402_;
goto v_resetjp_5396_;
}
else
{
lean_inc(v_a_5395_);
lean_dec(v___x_5368_);
v___x_5397_ = lean_box(0);
v_isShared_5398_ = v_isSharedCheck_5402_;
goto v_resetjp_5396_;
}
v_resetjp_5396_:
{
lean_object* v___x_5400_; 
if (v_isShared_5398_ == 0)
{
v___x_5400_ = v___x_5397_;
goto v_reusejp_5399_;
}
else
{
lean_object* v_reuseFailAlloc_5401_; 
v_reuseFailAlloc_5401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5401_, 0, v_a_5395_);
v___x_5400_ = v_reuseFailAlloc_5401_;
goto v_reusejp_5399_;
}
v_reusejp_5399_:
{
return v___x_5400_;
}
}
}
}
else
{
lean_object* v___x_5403_; lean_object* v___x_5404_; 
v___x_5403_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_5404_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5404_, 0, v___x_5403_);
return v___x_5404_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg(lean_object* v_a_5405_, lean_object* v_a_5406_, lean_object* v___y_5407_, lean_object* v___y_5408_, lean_object* v___y_5409_, lean_object* v___y_5410_, lean_object* v___y_5411_){
_start:
{
if (!lean_is_scalar(v_a_5405_))
{
lean_object* v_value_5415_; lean_object* v_tail_5416_; lean_object* v___x_5417_; 
v_value_5415_ = lean_ctor_get(v_a_5405_, 1);
v_tail_5416_ = lean_ctor_get(v_a_5405_, 2);
v___x_5417_ = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(v_value_5415_, v___y_5407_, v___y_5408_, v___y_5409_, v___y_5410_, v___y_5411_);
if (lean_ptr_tag(v___x_5417_) == 0)
{
lean_object* v_a_5418_; lean_object* v___x_5419_; 
v_a_5418_ = lean_ctor_get(v___x_5417_, 0);
lean_inc(v_a_5418_);
lean_dec_ref_known(v___x_5417_, 1);
v___x_5419_ = l_Array_append___redArg(v_a_5406_, v_a_5418_);
lean_dec(v_a_5418_);
v_a_5405_ = v_tail_5416_;
v_a_5406_ = v___x_5419_;
goto _start;
}
else
{
lean_object* v_a_5421_; lean_object* v___x_5423_; uint8_t v_isShared_5424_; uint8_t v_isSharedCheck_5428_; 
lean_dec_ref(v_a_5406_);
v_a_5421_ = lean_ctor_get(v___x_5417_, 0);
v_isSharedCheck_5428_ = !lean_is_exclusive(v___x_5417_);
if (v_isSharedCheck_5428_ == 0)
{
v___x_5423_ = v___x_5417_;
v_isShared_5424_ = v_isSharedCheck_5428_;
goto v_resetjp_5422_;
}
else
{
lean_inc(v_a_5421_);
lean_dec(v___x_5417_);
v___x_5423_ = lean_box(0);
v_isShared_5424_ = v_isSharedCheck_5428_;
goto v_resetjp_5422_;
}
v_resetjp_5422_:
{
lean_object* v___x_5426_; 
if (v_isShared_5424_ == 0)
{
v___x_5426_ = v___x_5423_;
goto v_reusejp_5425_;
}
else
{
lean_object* v_reuseFailAlloc_5427_; 
v_reuseFailAlloc_5427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5427_, 0, v_a_5421_);
v___x_5426_ = v_reuseFailAlloc_5427_;
goto v_reusejp_5425_;
}
v_reusejp_5425_:
{
return v___x_5426_;
}
}
}
}
else
{
lean_object* v___x_5413_; lean_object* v___x_5414_; 
v___x_5413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5413_, 0, v_a_5406_);
v___x_5414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5414_, 0, v___x_5413_);
return v___x_5414_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg___boxed(lean_object* v_a_5429_, lean_object* v_a_5430_, lean_object* v___y_5431_, lean_object* v___y_5432_, lean_object* v___y_5433_, lean_object* v___y_5434_, lean_object* v___y_5435_, lean_object* v___y_5436_){
_start:
{
lean_object* v_res_5437_; 
v_res_5437_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg(v_a_5429_, v_a_5430_, v___y_5431_, v___y_5432_, v___y_5433_, v___y_5434_, v___y_5435_);
lean_dec(v___y_5435_);
lean_dec_ref(v___y_5434_);
lean_dec(v___y_5433_);
lean_dec_ref(v___y_5432_);
lean_dec(v___y_5431_);
lean_dec(v_a_5429_);
return v_res_5437_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg___boxed(lean_object* v_as_5438_, lean_object* v_sz_5439_, lean_object* v_i_5440_, lean_object* v_b_5441_, lean_object* v___y_5442_, lean_object* v___y_5443_, lean_object* v___y_5444_, lean_object* v___y_5445_, lean_object* v___y_5446_, lean_object* v___y_5447_){
_start:
{
size_t v_sz_boxed_5448_; size_t v_i_boxed_5449_; lean_object* v_res_5450_; 
v_sz_boxed_5448_ = lean_unbox_usize(v_sz_5439_);
lean_dec(v_sz_5439_);
v_i_boxed_5449_ = lean_unbox_usize(v_i_5440_);
lean_dec(v_i_5440_);
v_res_5450_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg(v_as_5438_, v_sz_boxed_5448_, v_i_boxed_5449_, v_b_5441_, v___y_5442_, v___y_5443_, v___y_5444_, v___y_5445_, v___y_5446_);
lean_dec(v___y_5446_);
lean_dec_ref(v___y_5445_);
lean_dec(v___y_5444_);
lean_dec_ref(v___y_5443_);
lean_dec(v___y_5442_);
lean_dec_ref(v_as_5438_);
return v_res_5450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg___boxed(lean_object* v_next_5451_, lean_object* v_a_5452_, lean_object* v_a_5453_, lean_object* v_a_5454_, lean_object* v_a_5455_, lean_object* v_a_5456_, lean_object* v_a_5457_){
_start:
{
lean_object* v_res_5458_; 
v_res_5458_ = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(v_next_5451_, v_a_5452_, v_a_5453_, v_a_5454_, v_a_5455_, v_a_5456_);
lean_dec(v_a_5456_);
lean_dec_ref(v_a_5455_);
lean_dec(v_a_5454_);
lean_dec_ref(v_a_5453_);
lean_dec(v_a_5452_);
lean_dec(v_next_5451_);
return v_res_5458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_collectSubtreeAux(lean_object* v_00_u03b1_5459_, lean_object* v_next_5460_, lean_object* v_a_5461_, lean_object* v_a_5462_, lean_object* v_a_5463_, lean_object* v_a_5464_, lean_object* v_a_5465_){
_start:
{
lean_object* v___x_5467_; 
v___x_5467_ = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(v_next_5460_, v_a_5461_, v_a_5462_, v_a_5463_, v_a_5464_, v_a_5465_);
return v___x_5467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___boxed(lean_object* v_00_u03b1_5468_, lean_object* v_next_5469_, lean_object* v_a_5470_, lean_object* v_a_5471_, lean_object* v_a_5472_, lean_object* v_a_5473_, lean_object* v_a_5474_, lean_object* v_a_5475_){
_start:
{
lean_object* v_res_5476_; 
v_res_5476_ = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux(v_00_u03b1_5468_, v_next_5469_, v_a_5470_, v_a_5471_, v_a_5472_, v_a_5473_, v_a_5474_);
lean_dec(v_a_5474_);
lean_dec_ref(v_a_5473_);
lean_dec(v_a_5472_);
lean_dec_ref(v_a_5471_);
lean_dec(v_a_5470_);
lean_dec(v_next_5469_);
return v_res_5476_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0(lean_object* v_00_u03b1_5477_, lean_object* v_a_5478_, lean_object* v_a_5479_, lean_object* v___y_5480_, lean_object* v___y_5481_, lean_object* v___y_5482_, lean_object* v___y_5483_, lean_object* v___y_5484_){
_start:
{
lean_object* v___x_5486_; 
v___x_5486_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___redArg(v_a_5478_, v_a_5479_, v___y_5480_, v___y_5481_, v___y_5482_, v___y_5483_, v___y_5484_);
return v___x_5486_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0___boxed(lean_object* v_00_u03b1_5487_, lean_object* v_a_5488_, lean_object* v_a_5489_, lean_object* v___y_5490_, lean_object* v___y_5491_, lean_object* v___y_5492_, lean_object* v___y_5493_, lean_object* v___y_5494_, lean_object* v___y_5495_){
_start:
{
lean_object* v_res_5496_; 
v_res_5496_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__0(v_00_u03b1_5487_, v_a_5488_, v_a_5489_, v___y_5490_, v___y_5491_, v___y_5492_, v___y_5493_, v___y_5494_);
lean_dec(v___y_5494_);
lean_dec_ref(v___y_5493_);
lean_dec(v___y_5492_);
lean_dec_ref(v___y_5491_);
lean_dec(v___y_5490_);
lean_dec(v_a_5488_);
return v_res_5496_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1(lean_object* v_00_u03b1_5497_, lean_object* v_as_5498_, size_t v_sz_5499_, size_t v_i_5500_, lean_object* v_b_5501_, lean_object* v___y_5502_, lean_object* v___y_5503_, lean_object* v___y_5504_, lean_object* v___y_5505_, lean_object* v___y_5506_){
_start:
{
lean_object* v___x_5508_; 
v___x_5508_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___redArg(v_as_5498_, v_sz_5499_, v_i_5500_, v_b_5501_, v___y_5502_, v___y_5503_, v___y_5504_, v___y_5505_, v___y_5506_);
return v___x_5508_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1___boxed(lean_object* v_00_u03b1_5509_, lean_object* v_as_5510_, lean_object* v_sz_5511_, lean_object* v_i_5512_, lean_object* v_b_5513_, lean_object* v___y_5514_, lean_object* v___y_5515_, lean_object* v___y_5516_, lean_object* v___y_5517_, lean_object* v___y_5518_, lean_object* v___y_5519_){
_start:
{
size_t v_sz_boxed_5520_; size_t v_i_boxed_5521_; lean_object* v_res_5522_; 
v_sz_boxed_5520_ = lean_unbox_usize(v_sz_5511_);
lean_dec(v_sz_5511_);
v_i_boxed_5521_ = lean_unbox_usize(v_i_5512_);
lean_dec(v_i_5512_);
v_res_5522_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_LazyDiscrTree_collectSubtreeAux_spec__1(v_00_u03b1_5509_, v_as_5510_, v_sz_boxed_5520_, v_i_boxed_5521_, v_b_5513_, v___y_5514_, v___y_5515_, v___y_5516_, v___y_5517_, v___y_5518_);
lean_dec(v___y_5518_);
lean_dec_ref(v___y_5517_);
lean_dec(v___y_5516_);
lean_dec_ref(v___y_5515_);
lean_dec(v___y_5514_);
lean_dec_ref(v_as_5510_);
return v_res_5522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeyAux___redArg(lean_object* v_next_5523_, lean_object* v_rest_5524_, lean_object* v_a_5525_, lean_object* v_a_5526_, lean_object* v_a_5527_, lean_object* v_a_5528_, lean_object* v_a_5529_){
_start:
{
lean_object* v___x_5531_; uint8_t v___x_5532_; 
v___x_5531_ = lean_unsigned_to_nat(0u);
v___x_5532_ = lean_nat_dec_eq(v_next_5523_, v___x_5531_);
if (v___x_5532_ == 0)
{
lean_object* v___x_5533_; 
v___x_5533_ = l_Lean_Meta_LazyDiscrTree_evalNode___redArg(v_next_5523_, v_a_5525_, v_a_5526_, v_a_5527_, v_a_5528_, v_a_5529_);
if (lean_ptr_tag(v___x_5533_) == 0)
{
lean_object* v_a_5534_; lean_object* v_snd_5535_; 
v_a_5534_ = lean_ctor_get(v___x_5533_, 0);
lean_inc(v_a_5534_);
lean_dec_ref_known(v___x_5533_, 1);
v_snd_5535_ = lean_ctor_get(v_a_5534_, 1);
lean_inc(v_snd_5535_);
lean_dec(v_a_5534_);
if (!lean_is_scalar(v_rest_5524_))
{
lean_object* v_fst_5537_; lean_object* v_snd_5538_; lean_object* v_head_5539_; lean_object* v_tail_5540_; lean_object* v___x_5541_; uint8_t v___x_5542_; 
lean_dec(v_next_5523_);
v_fst_5537_ = lean_ctor_get(v_snd_5535_, 0);
lean_inc(v_fst_5537_);
v_snd_5538_ = lean_ctor_get(v_snd_5535_, 1);
lean_inc(v_snd_5538_);
lean_dec(v_snd_5535_);
v_head_5539_ = lean_ctor_get(v_rest_5524_, 0);
v_tail_5540_ = lean_ctor_get(v_rest_5524_, 1);
v___x_5541_ = lean_box(3);
v___x_5542_ = l_Lean_Meta_LazyDiscrTree_instBEqKey_beq(v_head_5539_, v___x_5541_);
if (v___x_5542_ == 0)
{
lean_object* v___x_5543_; 
lean_dec(v_fst_5537_);
v___x_5543_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_snd_5538_, v_head_5539_, v___x_5531_);
lean_dec(v_snd_5538_);
v_next_5523_ = v___x_5543_;
v_rest_5524_ = v_tail_5540_;
goto _start;
}
else
{
lean_dec(v_snd_5538_);
v_next_5523_ = v_fst_5537_;
v_rest_5524_ = v_tail_5540_;
goto _start;
}
}
else
{
lean_object* v___x_5536_; 
lean_dec(v_snd_5535_);
v___x_5536_ = l_Lean_Meta_LazyDiscrTree_collectSubtreeAux___redArg(v_next_5523_, v_a_5525_, v_a_5526_, v_a_5527_, v_a_5528_, v_a_5529_);
lean_dec(v_next_5523_);
return v___x_5536_;
}
}
else
{
lean_object* v_a_5546_; lean_object* v___x_5548_; uint8_t v_isShared_5549_; uint8_t v_isSharedCheck_5553_; 
lean_dec(v_next_5523_);
v_a_5546_ = lean_ctor_get(v___x_5533_, 0);
v_isSharedCheck_5553_ = !lean_is_exclusive(v___x_5533_);
if (v_isSharedCheck_5553_ == 0)
{
v___x_5548_ = v___x_5533_;
v_isShared_5549_ = v_isSharedCheck_5553_;
goto v_resetjp_5547_;
}
else
{
lean_inc(v_a_5546_);
lean_dec(v___x_5533_);
v___x_5548_ = lean_box(0);
v_isShared_5549_ = v_isSharedCheck_5553_;
goto v_resetjp_5547_;
}
v_resetjp_5547_:
{
lean_object* v___x_5551_; 
if (v_isShared_5549_ == 0)
{
v___x_5551_ = v___x_5548_;
goto v_reusejp_5550_;
}
else
{
lean_object* v_reuseFailAlloc_5552_; 
v_reuseFailAlloc_5552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5552_, 0, v_a_5546_);
v___x_5551_ = v_reuseFailAlloc_5552_;
goto v_reusejp_5550_;
}
v_reusejp_5550_:
{
return v___x_5551_;
}
}
}
}
else
{
lean_object* v___x_5554_; lean_object* v___x_5555_; 
lean_dec(v_next_5523_);
v___x_5554_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_5555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5555_, 0, v___x_5554_);
return v___x_5555_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeyAux___redArg___boxed(lean_object* v_next_5556_, lean_object* v_rest_5557_, lean_object* v_a_5558_, lean_object* v_a_5559_, lean_object* v_a_5560_, lean_object* v_a_5561_, lean_object* v_a_5562_, lean_object* v_a_5563_){
_start:
{
lean_object* v_res_5564_; 
v_res_5564_ = l_Lean_Meta_LazyDiscrTree_extractKeyAux___redArg(v_next_5556_, v_rest_5557_, v_a_5558_, v_a_5559_, v_a_5560_, v_a_5561_, v_a_5562_);
lean_dec(v_a_5562_);
lean_dec_ref(v_a_5561_);
lean_dec(v_a_5560_);
lean_dec_ref(v_a_5559_);
lean_dec(v_a_5558_);
lean_dec(v_rest_5557_);
return v_res_5564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeyAux(lean_object* v_00_u03b1_5565_, lean_object* v_next_5566_, lean_object* v_rest_5567_, lean_object* v_a_5568_, lean_object* v_a_5569_, lean_object* v_a_5570_, lean_object* v_a_5571_, lean_object* v_a_5572_){
_start:
{
lean_object* v___x_5574_; 
v___x_5574_ = l_Lean_Meta_LazyDiscrTree_extractKeyAux___redArg(v_next_5566_, v_rest_5567_, v_a_5568_, v_a_5569_, v_a_5570_, v_a_5571_, v_a_5572_);
return v___x_5574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeyAux___boxed(lean_object* v_00_u03b1_5575_, lean_object* v_next_5576_, lean_object* v_rest_5577_, lean_object* v_a_5578_, lean_object* v_a_5579_, lean_object* v_a_5580_, lean_object* v_a_5581_, lean_object* v_a_5582_, lean_object* v_a_5583_){
_start:
{
lean_object* v_res_5584_; 
v_res_5584_ = l_Lean_Meta_LazyDiscrTree_extractKeyAux(v_00_u03b1_5575_, v_next_5576_, v_rest_5577_, v_a_5578_, v_a_5579_, v_a_5580_, v_a_5581_, v_a_5582_);
lean_dec(v_a_5582_);
lean_dec_ref(v_a_5581_);
lean_dec(v_a_5580_);
lean_dec_ref(v_a_5579_);
lean_dec(v_a_5578_);
lean_dec(v_rest_5577_);
return v_res_5584_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKey___redArg(lean_object* v_t_5585_, lean_object* v_path_5586_, lean_object* v_a_5587_, lean_object* v_a_5588_, lean_object* v_a_5589_, lean_object* v_a_5590_){
_start:
{
if (!lean_is_scalar(v_path_5586_))
{
lean_object* v_head_5595_; lean_object* v_tail_5596_; lean_object* v_roots_5597_; lean_object* v___x_5598_; lean_object* v_idx_5599_; lean_object* v___x_5600_; lean_object* v___x_5601_; 
v_head_5595_ = lean_ctor_get(v_path_5586_, 0);
lean_inc(v_head_5595_);
v_tail_5596_ = lean_ctor_get(v_path_5586_, 1);
lean_inc(v_tail_5596_);
lean_dec_ref_known(v_path_5586_, 2);
v_roots_5597_ = lean_ctor_get(v_t_5585_, 1);
v___x_5598_ = lean_unsigned_to_nat(0u);
v_idx_5599_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Meta_LazyDiscrTree_dropKeyAux_spec__0___redArg(v_roots_5597_, v_head_5595_, v___x_5598_);
lean_dec(v_head_5595_);
v___x_5600_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_extractKeyAux___boxed), 9, 3);
lean_closure_set(v___x_5600_, 0, lean_box(0));
lean_closure_set(v___x_5600_, 1, v_idx_5599_);
lean_closure_set(v___x_5600_, 2, v_tail_5596_);
v___x_5601_ = l_Lean_Meta_LazyDiscrTree_runMatch___redArg(v_t_5585_, v___x_5600_, v_a_5587_, v_a_5588_, v_a_5589_, v_a_5590_);
return v___x_5601_;
}
else
{
lean_object* v___x_5592_; lean_object* v___x_5593_; lean_object* v___x_5594_; 
v___x_5592_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_5593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5593_, 0, v___x_5592_);
lean_ctor_set(v___x_5593_, 1, v_t_5585_);
v___x_5594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5594_, 0, v___x_5593_);
return v___x_5594_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKey___redArg___boxed(lean_object* v_t_5602_, lean_object* v_path_5603_, lean_object* v_a_5604_, lean_object* v_a_5605_, lean_object* v_a_5606_, lean_object* v_a_5607_, lean_object* v_a_5608_){
_start:
{
lean_object* v_res_5609_; 
v_res_5609_ = l_Lean_Meta_LazyDiscrTree_extractKey___redArg(v_t_5602_, v_path_5603_, v_a_5604_, v_a_5605_, v_a_5606_, v_a_5607_);
lean_dec(v_a_5607_);
lean_dec_ref(v_a_5606_);
lean_dec(v_a_5605_);
lean_dec_ref(v_a_5604_);
return v_res_5609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKey(lean_object* v_00_u03b1_5610_, lean_object* v_t_5611_, lean_object* v_path_5612_, lean_object* v_a_5613_, lean_object* v_a_5614_, lean_object* v_a_5615_, lean_object* v_a_5616_){
_start:
{
lean_object* v___x_5618_; 
v___x_5618_ = l_Lean_Meta_LazyDiscrTree_extractKey___redArg(v_t_5611_, v_path_5612_, v_a_5613_, v_a_5614_, v_a_5615_, v_a_5616_);
return v___x_5618_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKey___boxed(lean_object* v_00_u03b1_5619_, lean_object* v_t_5620_, lean_object* v_path_5621_, lean_object* v_a_5622_, lean_object* v_a_5623_, lean_object* v_a_5624_, lean_object* v_a_5625_, lean_object* v_a_5626_){
_start:
{
lean_object* v_res_5627_; 
v_res_5627_ = l_Lean_Meta_LazyDiscrTree_extractKey(v_00_u03b1_5619_, v_t_5620_, v_path_5621_, v_a_5622_, v_a_5623_, v_a_5624_, v_a_5625_);
lean_dec(v_a_5625_);
lean_dec_ref(v_a_5624_);
lean_dec(v_a_5623_);
lean_dec_ref(v_a_5622_);
return v_res_5627_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg(lean_object* v_as_x27_5628_, lean_object* v_b_5629_, lean_object* v___y_5630_, lean_object* v___y_5631_, lean_object* v___y_5632_, lean_object* v___y_5633_){
_start:
{
if (!lean_is_scalar(v_as_x27_5628_))
{
lean_object* v_head_5636_; lean_object* v_tail_5637_; lean_object* v_fst_5638_; lean_object* v_snd_5639_; lean_object* v___x_5640_; 
v_head_5636_ = lean_ctor_get(v_as_x27_5628_, 0);
v_tail_5637_ = lean_ctor_get(v_as_x27_5628_, 1);
v_fst_5638_ = lean_ctor_get(v_b_5629_, 0);
lean_inc(v_fst_5638_);
v_snd_5639_ = lean_ctor_get(v_b_5629_, 1);
lean_inc(v_snd_5639_);
lean_dec_ref(v_b_5629_);
lean_inc(v_head_5636_);
v___x_5640_ = l_Lean_Meta_LazyDiscrTree_extractKey___redArg(v_snd_5639_, v_head_5636_, v___y_5630_, v___y_5631_, v___y_5632_, v___y_5633_);
if (lean_ptr_tag(v___x_5640_) == 0)
{
lean_object* v_a_5641_; lean_object* v_fst_5642_; lean_object* v_snd_5643_; lean_object* v___x_5645_; uint8_t v_isShared_5646_; uint8_t v_isSharedCheck_5652_; 
v_a_5641_ = lean_ctor_get(v___x_5640_, 0);
lean_inc(v_a_5641_);
lean_dec_ref_known(v___x_5640_, 1);
v_fst_5642_ = lean_ctor_get(v_a_5641_, 0);
v_snd_5643_ = lean_ctor_get(v_a_5641_, 1);
v_isSharedCheck_5652_ = !lean_is_exclusive(v_a_5641_);
if (v_isSharedCheck_5652_ == 0)
{
v___x_5645_ = v_a_5641_;
v_isShared_5646_ = v_isSharedCheck_5652_;
goto v_resetjp_5644_;
}
else
{
lean_inc(v_snd_5643_);
lean_inc(v_fst_5642_);
lean_dec(v_a_5641_);
v___x_5645_ = lean_box(0);
v_isShared_5646_ = v_isSharedCheck_5652_;
goto v_resetjp_5644_;
}
v_resetjp_5644_:
{
lean_object* v___x_5647_; lean_object* v___x_5649_; 
v___x_5647_ = l_Array_append___redArg(v_fst_5638_, v_fst_5642_);
lean_dec(v_fst_5642_);
if (v_isShared_5646_ == 0)
{
lean_ctor_set(v___x_5645_, 0, v___x_5647_);
v___x_5649_ = v___x_5645_;
goto v_reusejp_5648_;
}
else
{
lean_object* v_reuseFailAlloc_5651_; 
v_reuseFailAlloc_5651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5651_, 0, v___x_5647_);
lean_ctor_set(v_reuseFailAlloc_5651_, 1, v_snd_5643_);
v___x_5649_ = v_reuseFailAlloc_5651_;
goto v_reusejp_5648_;
}
v_reusejp_5648_:
{
v_as_x27_5628_ = v_tail_5637_;
v_b_5629_ = v___x_5649_;
goto _start;
}
}
}
else
{
lean_dec(v_fst_5638_);
return v___x_5640_;
}
}
else
{
lean_object* v___x_5635_; 
v___x_5635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5635_, 0, v_b_5629_);
return v___x_5635_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg___boxed(lean_object* v_as_x27_5653_, lean_object* v_b_5654_, lean_object* v___y_5655_, lean_object* v___y_5656_, lean_object* v___y_5657_, lean_object* v___y_5658_, lean_object* v___y_5659_){
_start:
{
lean_object* v_res_5660_; 
v_res_5660_ = l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg(v_as_x27_5653_, v_b_5654_, v___y_5655_, v___y_5656_, v___y_5657_, v___y_5658_);
lean_dec(v___y_5658_);
lean_dec_ref(v___y_5657_);
lean_dec(v___y_5656_);
lean_dec_ref(v___y_5655_);
lean_dec(v_as_x27_5653_);
return v_res_5660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(lean_object* v_t_5661_, lean_object* v_keys_5662_, lean_object* v_a_5663_, lean_object* v_a_5664_, lean_object* v_a_5665_, lean_object* v_a_5666_){
_start:
{
lean_object* v_allExtracted_5668_; lean_object* v___x_5669_; lean_object* v___x_5670_; 
v_allExtracted_5668_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___x_5669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5669_, 0, v_allExtracted_5668_);
lean_ctor_set(v___x_5669_, 1, v_t_5661_);
v___x_5670_ = l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg(v_keys_5662_, v___x_5669_, v_a_5663_, v_a_5664_, v_a_5665_, v_a_5666_);
if (lean_ptr_tag(v___x_5670_) == 0)
{
lean_object* v_a_5671_; lean_object* v___x_5673_; uint8_t v_isShared_5674_; uint8_t v_isSharedCheck_5687_; 
v_a_5671_ = lean_ctor_get(v___x_5670_, 0);
v_isSharedCheck_5687_ = !lean_is_exclusive(v___x_5670_);
if (v_isSharedCheck_5687_ == 0)
{
v___x_5673_ = v___x_5670_;
v_isShared_5674_ = v_isSharedCheck_5687_;
goto v_resetjp_5672_;
}
else
{
lean_inc(v_a_5671_);
lean_dec(v___x_5670_);
v___x_5673_ = lean_box(0);
v_isShared_5674_ = v_isSharedCheck_5687_;
goto v_resetjp_5672_;
}
v_resetjp_5672_:
{
lean_object* v_fst_5675_; lean_object* v_snd_5676_; lean_object* v___x_5678_; uint8_t v_isShared_5679_; uint8_t v_isSharedCheck_5686_; 
v_fst_5675_ = lean_ctor_get(v_a_5671_, 0);
v_snd_5676_ = lean_ctor_get(v_a_5671_, 1);
v_isSharedCheck_5686_ = !lean_is_exclusive(v_a_5671_);
if (v_isSharedCheck_5686_ == 0)
{
v___x_5678_ = v_a_5671_;
v_isShared_5679_ = v_isSharedCheck_5686_;
goto v_resetjp_5677_;
}
else
{
lean_inc(v_snd_5676_);
lean_inc(v_fst_5675_);
lean_dec(v_a_5671_);
v___x_5678_ = lean_box(0);
v_isShared_5679_ = v_isSharedCheck_5686_;
goto v_resetjp_5677_;
}
v_resetjp_5677_:
{
lean_object* v___x_5681_; 
if (v_isShared_5679_ == 0)
{
v___x_5681_ = v___x_5678_;
goto v_reusejp_5680_;
}
else
{
lean_object* v_reuseFailAlloc_5685_; 
v_reuseFailAlloc_5685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5685_, 0, v_fst_5675_);
lean_ctor_set(v_reuseFailAlloc_5685_, 1, v_snd_5676_);
v___x_5681_ = v_reuseFailAlloc_5685_;
goto v_reusejp_5680_;
}
v_reusejp_5680_:
{
lean_object* v___x_5683_; 
if (v_isShared_5674_ == 0)
{
lean_ctor_set(v___x_5673_, 0, v___x_5681_);
v___x_5683_ = v___x_5673_;
goto v_reusejp_5682_;
}
else
{
lean_object* v_reuseFailAlloc_5684_; 
v_reuseFailAlloc_5684_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5684_, 0, v___x_5681_);
v___x_5683_ = v_reuseFailAlloc_5684_;
goto v_reusejp_5682_;
}
v_reusejp_5682_:
{
return v___x_5683_;
}
}
}
}
}
else
{
return v___x_5670_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeys___redArg___boxed(lean_object* v_t_5688_, lean_object* v_keys_5689_, lean_object* v_a_5690_, lean_object* v_a_5691_, lean_object* v_a_5692_, lean_object* v_a_5693_, lean_object* v_a_5694_){
_start:
{
lean_object* v_res_5695_; 
v_res_5695_ = l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(v_t_5688_, v_keys_5689_, v_a_5690_, v_a_5691_, v_a_5692_, v_a_5693_);
lean_dec(v_a_5693_);
lean_dec_ref(v_a_5692_);
lean_dec(v_a_5691_);
lean_dec_ref(v_a_5690_);
lean_dec(v_keys_5689_);
return v_res_5695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeys(lean_object* v_00_u03b1_5696_, lean_object* v_t_5697_, lean_object* v_keys_5698_, lean_object* v_a_5699_, lean_object* v_a_5700_, lean_object* v_a_5701_, lean_object* v_a_5702_){
_start:
{
lean_object* v___x_5704_; 
v___x_5704_ = l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(v_t_5697_, v_keys_5698_, v_a_5699_, v_a_5700_, v_a_5701_, v_a_5702_);
return v___x_5704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_extractKeys___boxed(lean_object* v_00_u03b1_5705_, lean_object* v_t_5706_, lean_object* v_keys_5707_, lean_object* v_a_5708_, lean_object* v_a_5709_, lean_object* v_a_5710_, lean_object* v_a_5711_, lean_object* v_a_5712_){
_start:
{
lean_object* v_res_5713_; 
v_res_5713_ = l_Lean_Meta_LazyDiscrTree_extractKeys(v_00_u03b1_5705_, v_t_5706_, v_keys_5707_, v_a_5708_, v_a_5709_, v_a_5710_, v_a_5711_);
lean_dec(v_a_5711_);
lean_dec_ref(v_a_5710_);
lean_dec(v_a_5709_);
lean_dec_ref(v_a_5708_);
lean_dec(v_keys_5707_);
return v_res_5713_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0(lean_object* v_00_u03b1_5714_, lean_object* v_as_5715_, lean_object* v_as_x27_5716_, lean_object* v_b_5717_, lean_object* v_a_5718_, lean_object* v___y_5719_, lean_object* v___y_5720_, lean_object* v___y_5721_, lean_object* v___y_5722_){
_start:
{
lean_object* v___x_5724_; 
v___x_5724_ = l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___redArg(v_as_x27_5716_, v_b_5717_, v___y_5719_, v___y_5720_, v___y_5721_, v___y_5722_);
return v___x_5724_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0___boxed(lean_object* v_00_u03b1_5725_, lean_object* v_as_5726_, lean_object* v_as_x27_5727_, lean_object* v_b_5728_, lean_object* v_a_5729_, lean_object* v___y_5730_, lean_object* v___y_5731_, lean_object* v___y_5732_, lean_object* v___y_5733_, lean_object* v___y_5734_){
_start:
{
lean_object* v_res_5735_; 
v_res_5735_ = l_List_forIn_x27_loop___at___00Lean_Meta_LazyDiscrTree_extractKeys_spec__0(v_00_u03b1_5725_, v_as_5726_, v_as_x27_5727_, v_b_5728_, v_a_5729_, v___y_5730_, v___y_5731_, v___y_5732_, v___y_5733_);
lean_dec(v___y_5733_);
lean_dec_ref(v___y_5732_);
lean_dec(v___y_5731_);
lean_dec_ref(v___y_5730_);
lean_dec(v_as_x27_5727_);
lean_dec(v_as_5726_);
return v_res_5735_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1(void){
_start:
{
lean_object* v___x_5737_; lean_object* v___x_5738_; 
v___x_5737_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__0));
v___x_5738_ = l_Lean_stringToMessageData(v___x_5737_);
return v___x_5738_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3(void){
_start:
{
lean_object* v___x_5740_; lean_object* v___x_5741_; 
v___x_5740_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__2));
v___x_5741_ = l_Lean_stringToMessageData(v___x_5740_);
return v___x_5741_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5(void){
_start:
{
lean_object* v___x_5743_; lean_object* v___x_5744_; 
v___x_5743_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__4));
v___x_5744_ = l_Lean_stringToMessageData(v___x_5743_);
return v___x_5744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg(lean_object* v_inst_5745_, lean_object* v_inst_5746_, lean_object* v_inst_5747_, lean_object* v_inst_5748_, lean_object* v_f_5749_){
_start:
{
lean_object* v_module_5750_; lean_object* v_const_5751_; lean_object* v_exception_5752_; lean_object* v___x_5753_; lean_object* v___x_5754_; lean_object* v___x_5755_; lean_object* v___x_5756_; lean_object* v___x_5757_; lean_object* v___x_5758_; lean_object* v___x_5759_; lean_object* v___x_5760_; lean_object* v___x_5761_; lean_object* v___x_5762_; lean_object* v___x_5763_; lean_object* v___x_5764_; 
v_module_5750_ = lean_ctor_get(v_f_5749_, 0);
lean_inc(v_module_5750_);
v_const_5751_ = lean_ctor_get(v_f_5749_, 1);
lean_inc(v_const_5751_);
v_exception_5752_ = lean_ctor_get(v_f_5749_, 2);
lean_inc_ref(v_exception_5752_);
lean_dec_ref(v_f_5749_);
v___x_5753_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1);
v___x_5754_ = l_Lean_MessageData_ofName(v_const_5751_);
v___x_5755_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5755_, 0, v___x_5753_);
lean_ctor_set(v___x_5755_, 1, v___x_5754_);
v___x_5756_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3);
v___x_5757_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5757_, 0, v___x_5755_);
lean_ctor_set(v___x_5757_, 1, v___x_5756_);
v___x_5758_ = l_Lean_MessageData_ofName(v_module_5750_);
v___x_5759_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5759_, 0, v___x_5757_);
lean_ctor_set(v___x_5759_, 1, v___x_5758_);
v___x_5760_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5);
v___x_5761_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5761_, 0, v___x_5759_);
lean_ctor_set(v___x_5761_, 1, v___x_5760_);
v___x_5762_ = l_Lean_Exception_toMessageData(v_exception_5752_);
lean_dec_ref(v_exception_5752_);
v___x_5763_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5763_, 0, v___x_5761_);
lean_ctor_set(v___x_5763_, 1, v___x_5762_);
v___x_5764_ = l_Lean_logError___redArg(v_inst_5745_, v_inst_5746_, v_inst_5747_, v_inst_5748_, v___x_5763_);
return v___x_5764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure(lean_object* v_m_5765_, lean_object* v_inst_5766_, lean_object* v_inst_5767_, lean_object* v_inst_5768_, lean_object* v_inst_5769_, lean_object* v_f_5770_){
_start:
{
lean_object* v___x_5771_; 
v___x_5771_ = l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg(v_inst_5766_, v_inst_5767_, v_inst_5768_, v_inst_5769_, v_f_5770_);
return v___x_5771_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg___lam__0(lean_object* v_tasks_5772_, lean_object* v_toPure_5773_, lean_object* v_t_5774_){
_start:
{
lean_object* v___x_5775_; lean_object* v___x_5776_; 
v___x_5775_ = lean_array_push(v_tasks_5772_, v_t_5774_);
v___x_5776_ = lean_apply_2(v_toPure_5773_, lean_box(0), v___x_5775_);
return v___x_5776_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg(lean_object* v_inst_5777_, lean_object* v_inst_5778_, lean_object* v_cctx_5779_, lean_object* v_env_5780_, lean_object* v_act_5781_, lean_object* v_constantsPerTask_5782_, lean_object* v_n_5783_, lean_object* v_ngen_5784_, lean_object* v_tasks_5785_, lean_object* v_start_5786_, lean_object* v_cnt_5787_, lean_object* v_idx_5788_){
_start:
{
lean_object* v___x_5789_; lean_object* v_toApplicative_5790_; lean_object* v_moduleData_5791_; lean_object* v_toBind_5792_; lean_object* v_toPure_5793_; lean_object* v___x_5794_; uint8_t v___x_5795_; 
v___x_5789_ = l_Lean_Environment_header(v_env_5780_);
v_toApplicative_5790_ = lean_ctor_get(v_inst_5777_, 0);
v_moduleData_5791_ = lean_ctor_get(v___x_5789_, 7);
lean_inc_ref(v_moduleData_5791_);
lean_dec_ref(v___x_5789_);
v_toBind_5792_ = lean_ctor_get(v_inst_5777_, 1);
v_toPure_5793_ = lean_ctor_get(v_toApplicative_5790_, 1);
v___x_5794_ = lean_array_get_size(v_moduleData_5791_);
v___x_5795_ = lean_nat_dec_lt(v_idx_5788_, v___x_5794_);
if (v___x_5795_ == 0)
{
uint8_t v___x_5796_; 
lean_inc(v_toPure_5793_);
lean_inc(v_toBind_5792_);
lean_dec_ref(v_moduleData_5791_);
lean_dec(v_idx_5788_);
lean_dec(v_cnt_5787_);
lean_dec(v_constantsPerTask_5782_);
lean_dec_ref(v_inst_5777_);
v___x_5796_ = lean_nat_dec_lt(v_start_5786_, v_n_5783_);
if (v___x_5796_ == 0)
{
lean_object* v___x_5797_; 
lean_dec(v_toBind_5792_);
lean_dec(v_start_5786_);
lean_dec_ref(v_ngen_5784_);
lean_dec(v_n_5783_);
lean_dec_ref(v_act_5781_);
lean_dec_ref(v_env_5780_);
lean_dec_ref(v_cctx_5779_);
lean_dec(v_inst_5778_);
v___x_5797_ = lean_apply_2(v_toPure_5793_, lean_box(0), v_tasks_5785_);
return v___x_5797_;
}
else
{
lean_object* v_namePrefix_5798_; lean_object* v_idx_5799_; lean_object* v___x_5801_; uint8_t v_isShared_5802_; uint8_t v_isSharedCheck_5814_; 
v_namePrefix_5798_ = lean_ctor_get(v_ngen_5784_, 0);
v_idx_5799_ = lean_ctor_get(v_ngen_5784_, 1);
v_isSharedCheck_5814_ = !lean_is_exclusive(v_ngen_5784_);
if (v_isSharedCheck_5814_ == 0)
{
v___x_5801_ = v_ngen_5784_;
v_isShared_5802_ = v_isSharedCheck_5814_;
goto v_resetjp_5800_;
}
else
{
lean_inc(v_idx_5799_);
lean_inc(v_namePrefix_5798_);
lean_dec(v_ngen_5784_);
v___x_5801_ = lean_box(0);
v_isShared_5802_ = v_isSharedCheck_5814_;
goto v_resetjp_5800_;
}
v_resetjp_5800_:
{
lean_object* v___f_5803_; lean_object* v___x_5804_; lean_object* v___x_5805_; lean_object* v___x_5807_; 
v___f_5803_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg___lam__0), 3, 2);
lean_closure_set(v___f_5803_, 0, v_tasks_5785_);
lean_closure_set(v___f_5803_, 1, v_toPure_5793_);
v___x_5804_ = l_Lean_Name_num___override(v_namePrefix_5798_, v_idx_5799_);
v___x_5805_ = lean_unsigned_to_nat(1u);
if (v_isShared_5802_ == 0)
{
lean_ctor_set(v___x_5801_, 1, v___x_5805_);
lean_ctor_set(v___x_5801_, 0, v___x_5804_);
v___x_5807_ = v___x_5801_;
goto v_reusejp_5806_;
}
else
{
lean_object* v_reuseFailAlloc_5813_; 
v_reuseFailAlloc_5813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5813_, 0, v___x_5804_);
lean_ctor_set(v_reuseFailAlloc_5813_, 1, v___x_5805_);
v___x_5807_ = v_reuseFailAlloc_5813_;
goto v_reusejp_5806_;
}
v_reusejp_5806_:
{
lean_object* v___x_5808_; lean_object* v___x_5809_; lean_object* v___x_5810_; lean_object* v___x_5811_; lean_object* v___x_5812_; 
v___x_5808_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___boxed), 8, 7);
lean_closure_set(v___x_5808_, 0, lean_box(0));
lean_closure_set(v___x_5808_, 1, v_cctx_5779_);
lean_closure_set(v___x_5808_, 2, v___x_5807_);
lean_closure_set(v___x_5808_, 3, v_env_5780_);
lean_closure_set(v___x_5808_, 4, v_act_5781_);
lean_closure_set(v___x_5808_, 5, v_start_5786_);
lean_closure_set(v___x_5808_, 6, v_n_5783_);
v___x_5809_ = lean_unsigned_to_nat(0u);
v___x_5810_ = lean_alloc_closure((void*)(l_BaseIO_asTask___boxed), 4, 3);
lean_closure_set(v___x_5810_, 0, lean_box(0));
lean_closure_set(v___x_5810_, 1, v___x_5808_);
lean_closure_set(v___x_5810_, 2, v___x_5809_);
v___x_5811_ = lean_apply_2(v_inst_5778_, lean_box(0), v___x_5810_);
v___x_5812_ = lean_apply_4(v_toBind_5792_, lean_box(0), lean_box(0), v___x_5811_, v___f_5803_);
return v___x_5812_;
}
}
}
}
else
{
lean_object* v_mdata_5815_; lean_object* v_constants_5816_; lean_object* v___x_5817_; lean_object* v_cnt_5818_; uint8_t v___x_5819_; 
v_mdata_5815_ = lean_array_fget(v_moduleData_5791_, v_idx_5788_);
lean_dec_ref(v_moduleData_5791_);
v_constants_5816_ = lean_ctor_get(v_mdata_5815_, 2);
lean_inc_ref(v_constants_5816_);
lean_dec(v_mdata_5815_);
v___x_5817_ = lean_array_get_size(v_constants_5816_);
lean_dec_ref(v_constants_5816_);
v_cnt_5818_ = lean_nat_add(v_cnt_5787_, v___x_5817_);
lean_dec(v_cnt_5787_);
v___x_5819_ = lean_nat_dec_lt(v_constantsPerTask_5782_, v_cnt_5818_);
if (v___x_5819_ == 0)
{
lean_object* v___x_5820_; lean_object* v___x_5821_; 
v___x_5820_ = lean_unsigned_to_nat(1u);
v___x_5821_ = lean_nat_add(v_idx_5788_, v___x_5820_);
lean_dec(v_idx_5788_);
v_cnt_5787_ = v_cnt_5818_;
v_idx_5788_ = v___x_5821_;
goto _start;
}
else
{
lean_object* v_namePrefix_5823_; lean_object* v_idx_5824_; lean_object* v___x_5826_; uint8_t v_isShared_5827_; uint8_t v_isSharedCheck_5842_; 
lean_inc(v_toBind_5792_);
lean_dec(v_cnt_5818_);
v_namePrefix_5823_ = lean_ctor_get(v_ngen_5784_, 0);
v_idx_5824_ = lean_ctor_get(v_ngen_5784_, 1);
v_isSharedCheck_5842_ = !lean_is_exclusive(v_ngen_5784_);
if (v_isSharedCheck_5842_ == 0)
{
v___x_5826_ = v_ngen_5784_;
v_isShared_5827_ = v_isSharedCheck_5842_;
goto v_resetjp_5825_;
}
else
{
lean_inc(v_idx_5824_);
lean_inc(v_namePrefix_5823_);
lean_dec(v_ngen_5784_);
v___x_5826_ = lean_box(0);
v_isShared_5827_ = v_isSharedCheck_5842_;
goto v_resetjp_5825_;
}
v_resetjp_5825_:
{
lean_object* v___x_5828_; lean_object* v___x_5829_; lean_object* v___x_5831_; 
lean_inc(v_idx_5824_);
lean_inc(v_namePrefix_5823_);
v___x_5828_ = l_Lean_Name_num___override(v_namePrefix_5823_, v_idx_5824_);
v___x_5829_ = lean_unsigned_to_nat(1u);
if (v_isShared_5827_ == 0)
{
lean_ctor_set(v___x_5826_, 1, v___x_5829_);
lean_ctor_set(v___x_5826_, 0, v___x_5828_);
v___x_5831_ = v___x_5826_;
goto v_reusejp_5830_;
}
else
{
lean_object* v_reuseFailAlloc_5841_; 
v_reuseFailAlloc_5841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5841_, 0, v___x_5828_);
lean_ctor_set(v_reuseFailAlloc_5841_, 1, v___x_5829_);
v___x_5831_ = v_reuseFailAlloc_5841_;
goto v_reusejp_5830_;
}
v_reusejp_5830_:
{
lean_object* v___x_5832_; lean_object* v___x_5833_; lean_object* v___x_5834_; lean_object* v___f_5835_; lean_object* v___x_5836_; lean_object* v___x_5837_; lean_object* v___x_5838_; lean_object* v___x_5839_; lean_object* v___x_5840_; 
v___x_5832_ = lean_nat_add(v_idx_5824_, v___x_5829_);
lean_dec(v_idx_5824_);
v___x_5833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5833_, 0, v_namePrefix_5823_);
lean_ctor_set(v___x_5833_, 1, v___x_5832_);
v___x_5834_ = lean_nat_add(v_idx_5788_, v___x_5829_);
lean_dec(v_idx_5788_);
lean_inc(v___x_5834_);
lean_inc_ref(v_act_5781_);
lean_inc_ref(v_env_5780_);
lean_inc_ref(v_cctx_5779_);
lean_inc(v_inst_5778_);
v___f_5835_ = lean_alloc_closure((void*)(l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg___lam__1), 11, 10);
lean_closure_set(v___f_5835_, 0, v_tasks_5785_);
lean_closure_set(v___f_5835_, 1, v_inst_5777_);
lean_closure_set(v___f_5835_, 2, v_inst_5778_);
lean_closure_set(v___f_5835_, 3, v_cctx_5779_);
lean_closure_set(v___f_5835_, 4, v_env_5780_);
lean_closure_set(v___f_5835_, 5, v_act_5781_);
lean_closure_set(v___f_5835_, 6, v_constantsPerTask_5782_);
lean_closure_set(v___f_5835_, 7, v_n_5783_);
lean_closure_set(v___f_5835_, 8, v___x_5833_);
lean_closure_set(v___f_5835_, 9, v___x_5834_);
v___x_5836_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___boxed), 8, 7);
lean_closure_set(v___x_5836_, 0, lean_box(0));
lean_closure_set(v___x_5836_, 1, v_cctx_5779_);
lean_closure_set(v___x_5836_, 2, v___x_5831_);
lean_closure_set(v___x_5836_, 3, v_env_5780_);
lean_closure_set(v___x_5836_, 4, v_act_5781_);
lean_closure_set(v___x_5836_, 5, v_start_5786_);
lean_closure_set(v___x_5836_, 6, v___x_5834_);
v___x_5837_ = lean_unsigned_to_nat(0u);
v___x_5838_ = lean_alloc_closure((void*)(l_BaseIO_asTask___boxed), 4, 3);
lean_closure_set(v___x_5838_, 0, lean_box(0));
lean_closure_set(v___x_5838_, 1, v___x_5836_);
lean_closure_set(v___x_5838_, 2, v___x_5837_);
v___x_5839_ = lean_apply_2(v_inst_5778_, lean_box(0), v___x_5838_);
v___x_5840_ = lean_apply_4(v_toBind_5792_, lean_box(0), lean_box(0), v___x_5839_, v___f_5835_);
return v___x_5840_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg___lam__1(lean_object* v_tasks_5843_, lean_object* v_inst_5844_, lean_object* v_inst_5845_, lean_object* v_cctx_5846_, lean_object* v_env_5847_, lean_object* v_act_5848_, lean_object* v_constantsPerTask_5849_, lean_object* v_n_5850_, lean_object* v___x_5851_, lean_object* v___x_5852_, lean_object* v_t_5853_){
_start:
{
lean_object* v___x_5854_; lean_object* v___x_5855_; lean_object* v___x_5856_; 
v___x_5854_ = lean_array_push(v_tasks_5843_, v_t_5853_);
v___x_5855_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_5852_);
v___x_5856_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg(v_inst_5844_, v_inst_5845_, v_cctx_5846_, v_env_5847_, v_act_5848_, v_constantsPerTask_5849_, v_n_5850_, v___x_5851_, v___x_5854_, v___x_5852_, v___x_5855_, v___x_5852_);
return v___x_5856_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go(lean_object* v_m_5857_, lean_object* v_00_u03b1_5858_, lean_object* v_inst_5859_, lean_object* v_inst_5860_, lean_object* v_cctx_5861_, lean_object* v_env_5862_, lean_object* v_act_5863_, lean_object* v_constantsPerTask_5864_, lean_object* v_n_5865_, lean_object* v_ngen_5866_, lean_object* v_tasks_5867_, lean_object* v_start_5868_, lean_object* v_cnt_5869_, lean_object* v_idx_5870_){
_start:
{
lean_object* v___x_5871_; 
v___x_5871_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg(v_inst_5859_, v_inst_5860_, v_cctx_5861_, v_env_5862_, v_act_5863_, v_constantsPerTask_5864_, v_n_5865_, v_ngen_5866_, v_tasks_5867_, v_start_5868_, v_cnt_5869_, v_idx_5870_);
return v___x_5871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__0(lean_object* v_inst_5872_, lean_object* v_inst_5873_, lean_object* v_inst_5874_, lean_object* v_inst_5875_, lean_object* v_x_5876_, lean_object* v___y_5877_){
_start:
{
lean_object* v___x_5878_; 
v___x_5878_ = l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg(v_inst_5872_, v_inst_5873_, v_inst_5874_, v_inst_5875_, v___y_5877_);
return v___x_5878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__1(lean_object* v_tree_5879_, lean_object* v_toPure_5880_, lean_object* v_____r_5881_){
_start:
{
lean_object* v___x_5882_; lean_object* v___x_5883_; 
v___x_5882_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(v_tree_5879_);
v___x_5883_ = lean_apply_2(v_toPure_5880_, lean_box(0), v___x_5882_);
return v___x_5883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__2(lean_object* v___x_5884_, lean_object* v___x_5885_, lean_object* v_toPure_5886_, lean_object* v_toBind_5887_, lean_object* v_inst_5888_, lean_object* v___f_5889_, lean_object* v_tasks_5890_){
_start:
{
lean_object* v___x_5891_; lean_object* v___x_5892_; lean_object* v___x_5893_; lean_object* v___x_5894_; lean_object* v___x_5895_; lean_object* v_r_5896_; lean_object* v_tree_5897_; lean_object* v_errors_5898_; lean_object* v___f_5899_; lean_object* v___x_5900_; lean_object* v___x_5901_; uint8_t v___x_5902_; 
v___x_5891_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__1);
lean_inc(v___x_5884_);
v___x_5892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5892_, 0, v___x_5884_);
lean_ctor_set(v___x_5892_, 1, v___x_5891_);
v___x_5893_ = lean_mk_empty_array_with_capacity(v___x_5884_);
lean_inc_ref(v___x_5893_);
v___x_5894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5894_, 0, v___x_5892_);
lean_ctor_set(v___x_5894_, 1, v___x_5893_);
v___x_5895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5895_, 0, v___x_5894_);
lean_ctor_set(v___x_5895_, 1, v___x_5893_);
v_r_5896_ = l_Lean_Meta_LazyDiscrTree_combineGet___redArg(v___x_5885_, v___x_5895_, v_tasks_5890_);
v_tree_5897_ = lean_ctor_get(v_r_5896_, 0);
lean_inc_ref(v_tree_5897_);
v_errors_5898_ = lean_ctor_get(v_r_5896_, 1);
lean_inc_ref(v_errors_5898_);
lean_dec(v_r_5896_);
lean_inc(v_toPure_5886_);
v___f_5899_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__1), 3, 2);
lean_closure_set(v___f_5899_, 0, v_tree_5897_);
lean_closure_set(v___f_5899_, 1, v_toPure_5886_);
v___x_5900_ = lean_array_get_size(v_errors_5898_);
v___x_5901_ = lean_box(0);
v___x_5902_ = lean_nat_dec_lt(v___x_5884_, v___x_5900_);
lean_dec(v___x_5884_);
if (v___x_5902_ == 0)
{
lean_object* v___x_5903_; lean_object* v___x_5904_; 
lean_dec_ref(v_errors_5898_);
lean_dec(v___f_5889_);
lean_dec_ref(v_inst_5888_);
v___x_5903_ = lean_apply_2(v_toPure_5886_, lean_box(0), v___x_5901_);
v___x_5904_ = lean_apply_4(v_toBind_5887_, lean_box(0), lean_box(0), v___x_5903_, v___f_5899_);
return v___x_5904_;
}
else
{
size_t v___x_5905_; size_t v___x_5906_; lean_object* v___x_5907_; lean_object* v___x_5908_; 
lean_dec(v_toPure_5886_);
v___x_5905_ = ((size_t)0ULL);
v___x_5906_ = lean_usize_of_nat(v___x_5900_);
v___x_5907_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_5888_, v___f_5889_, v_errors_5898_, v___x_5905_, v___x_5906_, v___x_5901_);
v___x_5908_ = lean_apply_4(v_toBind_5887_, lean_box(0), lean_box(0), v___x_5907_, v___f_5899_);
return v___x_5908_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg(lean_object* v_inst_5911_, lean_object* v_inst_5912_, lean_object* v_inst_5913_, lean_object* v_inst_5914_, lean_object* v_inst_5915_, lean_object* v_cctx_5916_, lean_object* v_ngen_5917_, lean_object* v_env_5918_, lean_object* v_act_5919_, lean_object* v_constantsPerTask_5920_){
_start:
{
lean_object* v___x_5921_; lean_object* v_moduleData_5922_; lean_object* v_toApplicative_5923_; lean_object* v_toBind_5924_; lean_object* v_n_5925_; lean_object* v___x_5926_; lean_object* v___x_5927_; lean_object* v___x_5928_; lean_object* v_toPure_5929_; lean_object* v___f_5930_; lean_object* v___x_5931_; lean_object* v___f_5932_; lean_object* v___x_5933_; 
v___x_5921_ = l_Lean_Environment_header(v_env_5918_);
v_moduleData_5922_ = lean_ctor_get(v___x_5921_, 7);
lean_inc_ref(v_moduleData_5922_);
lean_dec_ref(v___x_5921_);
v_toApplicative_5923_ = lean_ctor_get(v_inst_5911_, 0);
v_toBind_5924_ = lean_ctor_get(v_inst_5911_, 1);
lean_inc_n(v_toBind_5924_, 2);
v_n_5925_ = lean_array_get_size(v_moduleData_5922_);
lean_dec_ref(v_moduleData_5922_);
v___x_5926_ = lean_unsigned_to_nat(0u);
v___x_5927_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___closed__0));
lean_inc_ref_n(v_inst_5911_, 2);
v___x_5928_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___redArg(v_inst_5911_, v_inst_5915_, v_cctx_5916_, v_env_5918_, v_act_5919_, v_constantsPerTask_5920_, v_n_5925_, v_ngen_5917_, v___x_5927_, v___x_5926_, v___x_5926_, v___x_5926_);
v_toPure_5929_ = lean_ctor_get(v_toApplicative_5923_, 1);
lean_inc(v_toPure_5929_);
v___f_5930_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__0), 6, 4);
lean_closure_set(v___f_5930_, 0, v_inst_5911_);
lean_closure_set(v___f_5930_, 1, v_inst_5912_);
lean_closure_set(v___f_5930_, 2, v_inst_5913_);
lean_closure_set(v___f_5930_, 3, v_inst_5914_);
v___x_5931_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_InitResults_instAppend___redArg___closed__0));
v___f_5932_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___lam__2), 7, 6);
lean_closure_set(v___f_5932_, 0, v___x_5926_);
lean_closure_set(v___f_5932_, 1, v___x_5931_);
lean_closure_set(v___f_5932_, 2, v_toPure_5929_);
lean_closure_set(v___f_5932_, 3, v_toBind_5924_);
lean_closure_set(v___f_5932_, 4, v_inst_5911_);
lean_closure_set(v___f_5932_, 5, v___f_5930_);
v___x_5933_ = lean_apply_4(v_toBind_5924_, lean_box(0), lean_box(0), v___x_5928_, v___f_5932_);
return v___x_5933_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree(lean_object* v_m_5934_, lean_object* v_00_u03b1_5935_, lean_object* v_inst_5936_, lean_object* v_inst_5937_, lean_object* v_inst_5938_, lean_object* v_inst_5939_, lean_object* v_inst_5940_, lean_object* v_cctx_5941_, lean_object* v_ngen_5942_, lean_object* v_env_5943_, lean_object* v_act_5944_, lean_object* v_constantsPerTask_5945_){
_start:
{
lean_object* v___x_5946_; 
v___x_5946_ = l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg(v_inst_5936_, v_inst_5937_, v_inst_5938_, v_inst_5939_, v_inst_5940_, v_cctx_5941_, v_ngen_5942_, v_env_5943_, v_act_5944_, v_constantsPerTask_5945_);
return v___x_5946_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__0(void){
_start:
{
lean_object* v___x_5947_; lean_object* v___x_5948_; lean_object* v___x_5949_; 
v___x_5947_ = lean_box(0);
v___x_5948_ = lean_unsigned_to_nat(16u);
v___x_5949_ = lean_mk_array(v___x_5948_, v___x_5947_);
return v___x_5949_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__1(void){
_start:
{
lean_object* v___x_5950_; lean_object* v___x_5951_; lean_object* v___x_5952_; 
v___x_5950_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__0, &l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__0);
v___x_5951_ = lean_unsigned_to_nat(0u);
v___x_5952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5952_, 0, v___x_5951_);
lean_ctor_set(v___x_5952_, 1, v___x_5950_);
return v___x_5952_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createTreeCtx(lean_object* v_ctx_5953_){
_start:
{
lean_object* v_toCold_5954_; lean_object* v_ref_5955_; lean_object* v___x_5957_; uint8_t v_isShared_5958_; uint8_t v_isSharedCheck_5990_; 
v_toCold_5954_ = lean_ctor_get(v_ctx_5953_, 0);
v_ref_5955_ = lean_ctor_get(v_ctx_5953_, 2);
v_isSharedCheck_5990_ = !lean_is_exclusive(v_ctx_5953_);
if (v_isSharedCheck_5990_ == 0)
{
lean_object* v_unused_5991_; 
v_unused_5991_ = lean_ctor_get(v_ctx_5953_, 1);
lean_dec(v_unused_5991_);
v___x_5957_ = v_ctx_5953_;
v_isShared_5958_ = v_isSharedCheck_5990_;
goto v_resetjp_5956_;
}
else
{
lean_inc(v_ref_5955_);
lean_inc(v_toCold_5954_);
lean_dec(v_ctx_5953_);
v___x_5957_ = lean_box(0);
v_isShared_5958_ = v_isSharedCheck_5990_;
goto v_resetjp_5956_;
}
v_resetjp_5956_:
{
lean_object* v_fileName_5959_; lean_object* v_fileMap_5960_; lean_object* v_options_5961_; lean_object* v_maxRecDepth_5962_; lean_object* v___x_5964_; uint8_t v_isShared_5965_; uint8_t v_isSharedCheck_5981_; 
v_fileName_5959_ = lean_ctor_get(v_toCold_5954_, 0);
v_fileMap_5960_ = lean_ctor_get(v_toCold_5954_, 1);
v_options_5961_ = lean_ctor_get(v_toCold_5954_, 2);
v_maxRecDepth_5962_ = lean_ctor_get(v_toCold_5954_, 3);
v_isSharedCheck_5981_ = !lean_is_exclusive(v_toCold_5954_);
if (v_isSharedCheck_5981_ == 0)
{
lean_object* v_unused_5982_; lean_object* v_unused_5983_; lean_object* v_unused_5984_; lean_object* v_unused_5985_; lean_object* v_unused_5986_; lean_object* v_unused_5987_; lean_object* v_unused_5988_; lean_object* v_unused_5989_; 
v_unused_5982_ = lean_ctor_get(v_toCold_5954_, 11);
lean_dec(v_unused_5982_);
v_unused_5983_ = lean_ctor_get(v_toCold_5954_, 10);
lean_dec(v_unused_5983_);
v_unused_5984_ = lean_ctor_get(v_toCold_5954_, 9);
lean_dec(v_unused_5984_);
v_unused_5985_ = lean_ctor_get(v_toCold_5954_, 8);
lean_dec(v_unused_5985_);
v_unused_5986_ = lean_ctor_get(v_toCold_5954_, 7);
lean_dec(v_unused_5986_);
v_unused_5987_ = lean_ctor_get(v_toCold_5954_, 6);
lean_dec(v_unused_5987_);
v_unused_5988_ = lean_ctor_get(v_toCold_5954_, 5);
lean_dec(v_unused_5988_);
v_unused_5989_ = lean_ctor_get(v_toCold_5954_, 4);
lean_dec(v_unused_5989_);
v___x_5964_ = v_toCold_5954_;
v_isShared_5965_ = v_isSharedCheck_5981_;
goto v_resetjp_5963_;
}
else
{
lean_inc(v_maxRecDepth_5962_);
lean_inc(v_options_5961_);
lean_inc(v_fileMap_5960_);
lean_inc(v_fileName_5959_);
lean_dec(v_toCold_5954_);
v___x_5964_ = lean_box(0);
v_isShared_5965_ = v_isSharedCheck_5981_;
goto v_resetjp_5963_;
}
v_resetjp_5963_:
{
lean_object* v___x_5966_; lean_object* v___x_5967_; lean_object* v___x_5968_; lean_object* v___x_5969_; lean_object* v___x_5970_; lean_object* v___x_5971_; lean_object* v___x_5973_; 
v___x_5966_ = lean_box(0);
v___x_5967_ = lean_box(0);
v___x_5968_ = lean_unsigned_to_nat(0u);
v___x_5969_ = l_Lean_firstFrontendMacroScope;
v___x_5970_ = lean_box(0);
v___x_5971_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__1, &l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_createTreeCtx___closed__1);
lean_inc_ref(v_options_5961_);
if (v_isShared_5965_ == 0)
{
lean_ctor_set(v___x_5964_, 11, v___x_5971_);
lean_ctor_set(v___x_5964_, 10, v___x_5970_);
lean_ctor_set(v___x_5964_, 9, v___x_5969_);
lean_ctor_set(v___x_5964_, 8, v___x_5966_);
lean_ctor_set(v___x_5964_, 7, v___x_5968_);
lean_ctor_set(v___x_5964_, 6, v___x_5968_);
lean_ctor_set(v___x_5964_, 5, v___x_5967_);
lean_ctor_set(v___x_5964_, 4, v___x_5966_);
v___x_5973_ = v___x_5964_;
goto v_reusejp_5972_;
}
else
{
lean_object* v_reuseFailAlloc_5980_; 
v_reuseFailAlloc_5980_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_5980_, 0, v_fileName_5959_);
lean_ctor_set(v_reuseFailAlloc_5980_, 1, v_fileMap_5960_);
lean_ctor_set(v_reuseFailAlloc_5980_, 2, v_options_5961_);
lean_ctor_set(v_reuseFailAlloc_5980_, 3, v_maxRecDepth_5962_);
lean_ctor_set(v_reuseFailAlloc_5980_, 4, v___x_5966_);
lean_ctor_set(v_reuseFailAlloc_5980_, 5, v___x_5967_);
lean_ctor_set(v_reuseFailAlloc_5980_, 6, v___x_5968_);
lean_ctor_set(v_reuseFailAlloc_5980_, 7, v___x_5968_);
lean_ctor_set(v_reuseFailAlloc_5980_, 8, v___x_5966_);
lean_ctor_set(v_reuseFailAlloc_5980_, 9, v___x_5969_);
lean_ctor_set(v_reuseFailAlloc_5980_, 10, v___x_5970_);
lean_ctor_set(v_reuseFailAlloc_5980_, 11, v___x_5971_);
v___x_5973_ = v_reuseFailAlloc_5980_;
goto v_reusejp_5972_;
}
v_reusejp_5972_:
{
uint16_t v___x_5974_; uint8_t v___x_5975_; uint8_t v___x_5976_; lean_object* v___x_5978_; 
v___x_5974_ = l_Lean_OptionFlags_ofOptions(v_options_5961_);
lean_dec_ref(v_options_5961_);
v___x_5975_ = 0;
v___x_5976_ = 0;
if (v_isShared_5958_ == 0)
{
lean_ctor_set(v___x_5957_, 1, v___x_5968_);
lean_ctor_set(v___x_5957_, 0, v___x_5973_);
v___x_5978_ = v___x_5957_;
goto v_reusejp_5977_;
}
else
{
lean_object* v_reuseFailAlloc_5979_; 
v_reuseFailAlloc_5979_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_5979_, 0, v___x_5973_);
lean_ctor_set(v_reuseFailAlloc_5979_, 1, v___x_5968_);
lean_ctor_set(v_reuseFailAlloc_5979_, 2, v_ref_5955_);
v___x_5978_ = v_reuseFailAlloc_5979_;
goto v_reusejp_5977_;
}
v_reusejp_5977_:
{
lean_ctor_set_uint16(v___x_5978_, sizeof(void*)*3, v___x_5974_);
lean_ctor_set_uint8(v___x_5978_, sizeof(void*)*3 + 2, v___x_5975_);
lean_ctor_set_uint8(v___x_5978_, sizeof(void*)*3 + 3, v___x_5976_);
lean_ctor_set_uint8(v___x_5978_, sizeof(void*)*3 + 4, v___x_5975_);
return v___x_5978_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(lean_object* v_category_5992_, lean_object* v_opts_5993_, lean_object* v_act_5994_, lean_object* v_decl_5995_, lean_object* v___y_5996_, lean_object* v___y_5997_, lean_object* v___y_5998_, lean_object* v___y_5999_){
_start:
{
lean_object* v___x_6001_; lean_object* v___x_6002_; 
lean_inc(v___y_5999_);
lean_inc_ref(v___y_5998_);
lean_inc(v___y_5997_);
lean_inc_ref(v___y_5996_);
v___x_6001_ = lean_apply_4(v_act_5994_, v___y_5996_, v___y_5997_, v___y_5998_, v___y_5999_);
v___x_6002_ = l_Lean_profileitIOUnsafe___redArg(v_category_5992_, v_opts_5993_, v___x_6001_, v_decl_5995_);
return v___x_6002_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg___boxed(lean_object* v_category_6003_, lean_object* v_opts_6004_, lean_object* v_act_6005_, lean_object* v_decl_6006_, lean_object* v___y_6007_, lean_object* v___y_6008_, lean_object* v___y_6009_, lean_object* v___y_6010_, lean_object* v___y_6011_){
_start:
{
lean_object* v_res_6012_; 
v_res_6012_ = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(v_category_6003_, v_opts_6004_, v_act_6005_, v_decl_6006_, v___y_6007_, v___y_6008_, v___y_6009_, v___y_6010_);
lean_dec(v___y_6010_);
lean_dec_ref(v___y_6009_);
lean_dec(v___y_6008_);
lean_dec_ref(v___y_6007_);
lean_dec_ref(v_opts_6004_);
lean_dec_ref(v_category_6003_);
return v_res_6012_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1(lean_object* v_00_u03b1_6013_, lean_object* v_category_6014_, lean_object* v_opts_6015_, lean_object* v_act_6016_, lean_object* v_decl_6017_, lean_object* v___y_6018_, lean_object* v___y_6019_, lean_object* v___y_6020_, lean_object* v___y_6021_){
_start:
{
lean_object* v___x_6023_; 
v___x_6023_ = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(v_category_6014_, v_opts_6015_, v_act_6016_, v_decl_6017_, v___y_6018_, v___y_6019_, v___y_6020_, v___y_6021_);
return v___x_6023_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___boxed(lean_object* v_00_u03b1_6024_, lean_object* v_category_6025_, lean_object* v_opts_6026_, lean_object* v_act_6027_, lean_object* v_decl_6028_, lean_object* v___y_6029_, lean_object* v___y_6030_, lean_object* v___y_6031_, lean_object* v___y_6032_, lean_object* v___y_6033_){
_start:
{
lean_object* v_res_6034_; 
v_res_6034_ = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1(v_00_u03b1_6024_, v_category_6025_, v_opts_6026_, v_act_6027_, v_decl_6028_, v___y_6029_, v___y_6030_, v___y_6031_, v___y_6032_);
lean_dec(v___y_6032_);
lean_dec_ref(v___y_6031_);
lean_dec(v___y_6030_);
lean_dec_ref(v___y_6029_);
lean_dec_ref(v_opts_6026_);
lean_dec_ref(v_category_6025_);
return v_res_6034_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg(lean_object* v_cctx_6035_, lean_object* v_env_6036_, lean_object* v_act_6037_, lean_object* v_constantsPerTask_6038_, lean_object* v_n_6039_, lean_object* v_ngen_6040_, lean_object* v_tasks_6041_, lean_object* v_start_6042_, lean_object* v_cnt_6043_, lean_object* v_idx_6044_){
_start:
{
lean_object* v___x_6046_; lean_object* v_moduleData_6047_; lean_object* v___x_6048_; uint8_t v___x_6049_; 
v___x_6046_ = l_Lean_Environment_header(v_env_6036_);
v_moduleData_6047_ = lean_ctor_get(v___x_6046_, 7);
lean_inc_ref(v_moduleData_6047_);
lean_dec_ref(v___x_6046_);
v___x_6048_ = lean_array_get_size(v_moduleData_6047_);
v___x_6049_ = lean_nat_dec_lt(v_idx_6044_, v___x_6048_);
if (v___x_6049_ == 0)
{
uint8_t v___x_6050_; 
lean_dec_ref(v_moduleData_6047_);
lean_dec(v_idx_6044_);
lean_dec(v_cnt_6043_);
v___x_6050_ = lean_nat_dec_lt(v_start_6042_, v_n_6039_);
if (v___x_6050_ == 0)
{
lean_object* v___x_6051_; 
lean_dec(v_start_6042_);
lean_dec_ref(v_ngen_6040_);
lean_dec(v_n_6039_);
lean_dec_ref(v_act_6037_);
lean_dec_ref(v_env_6036_);
lean_dec_ref(v_cctx_6035_);
v___x_6051_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6051_, 0, v_tasks_6041_);
return v___x_6051_;
}
else
{
lean_object* v_namePrefix_6052_; lean_object* v_idx_6053_; lean_object* v___x_6055_; uint8_t v_isShared_6056_; uint8_t v_isSharedCheck_6067_; 
v_namePrefix_6052_ = lean_ctor_get(v_ngen_6040_, 0);
v_idx_6053_ = lean_ctor_get(v_ngen_6040_, 1);
v_isSharedCheck_6067_ = !lean_is_exclusive(v_ngen_6040_);
if (v_isSharedCheck_6067_ == 0)
{
v___x_6055_ = v_ngen_6040_;
v_isShared_6056_ = v_isSharedCheck_6067_;
goto v_resetjp_6054_;
}
else
{
lean_inc(v_idx_6053_);
lean_inc(v_namePrefix_6052_);
lean_dec(v_ngen_6040_);
v___x_6055_ = lean_box(0);
v_isShared_6056_ = v_isSharedCheck_6067_;
goto v_resetjp_6054_;
}
v_resetjp_6054_:
{
lean_object* v___x_6057_; lean_object* v___x_6058_; lean_object* v___x_6060_; 
v___x_6057_ = l_Lean_Name_num___override(v_namePrefix_6052_, v_idx_6053_);
v___x_6058_ = lean_unsigned_to_nat(1u);
if (v_isShared_6056_ == 0)
{
lean_ctor_set(v___x_6055_, 1, v___x_6058_);
lean_ctor_set(v___x_6055_, 0, v___x_6057_);
v___x_6060_ = v___x_6055_;
goto v_reusejp_6059_;
}
else
{
lean_object* v_reuseFailAlloc_6066_; 
v_reuseFailAlloc_6066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6066_, 0, v___x_6057_);
lean_ctor_set(v_reuseFailAlloc_6066_, 1, v___x_6058_);
v___x_6060_ = v_reuseFailAlloc_6066_;
goto v_reusejp_6059_;
}
v_reusejp_6059_:
{
lean_object* v___x_6061_; lean_object* v___x_6062_; lean_object* v___x_6063_; lean_object* v___x_6064_; lean_object* v___x_6065_; 
v___x_6061_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___boxed), 8, 7);
lean_closure_set(v___x_6061_, 0, lean_box(0));
lean_closure_set(v___x_6061_, 1, v_cctx_6035_);
lean_closure_set(v___x_6061_, 2, v___x_6060_);
lean_closure_set(v___x_6061_, 3, v_env_6036_);
lean_closure_set(v___x_6061_, 4, v_act_6037_);
lean_closure_set(v___x_6061_, 5, v_start_6042_);
lean_closure_set(v___x_6061_, 6, v_n_6039_);
v___x_6062_ = lean_unsigned_to_nat(0u);
v___x_6063_ = lean_io_as_task(v___x_6061_, v___x_6062_);
v___x_6064_ = lean_array_push(v_tasks_6041_, v___x_6063_);
v___x_6065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6065_, 0, v___x_6064_);
return v___x_6065_;
}
}
}
}
else
{
lean_object* v_mdata_6068_; lean_object* v_constants_6069_; lean_object* v___x_6070_; lean_object* v_cnt_6071_; uint8_t v___x_6072_; 
v_mdata_6068_ = lean_array_fget(v_moduleData_6047_, v_idx_6044_);
lean_dec_ref(v_moduleData_6047_);
v_constants_6069_ = lean_ctor_get(v_mdata_6068_, 2);
lean_inc_ref(v_constants_6069_);
lean_dec(v_mdata_6068_);
v___x_6070_ = lean_array_get_size(v_constants_6069_);
lean_dec_ref(v_constants_6069_);
v_cnt_6071_ = lean_nat_add(v_cnt_6043_, v___x_6070_);
lean_dec(v_cnt_6043_);
v___x_6072_ = lean_nat_dec_lt(v_constantsPerTask_6038_, v_cnt_6071_);
if (v___x_6072_ == 0)
{
lean_object* v___x_6073_; lean_object* v___x_6074_; 
v___x_6073_ = lean_unsigned_to_nat(1u);
v___x_6074_ = lean_nat_add(v_idx_6044_, v___x_6073_);
lean_dec(v_idx_6044_);
v_cnt_6043_ = v_cnt_6071_;
v_idx_6044_ = v___x_6074_;
goto _start;
}
else
{
lean_object* v_namePrefix_6076_; lean_object* v_idx_6077_; lean_object* v___x_6079_; uint8_t v_isShared_6080_; uint8_t v_isSharedCheck_6094_; 
lean_dec(v_cnt_6071_);
v_namePrefix_6076_ = lean_ctor_get(v_ngen_6040_, 0);
v_idx_6077_ = lean_ctor_get(v_ngen_6040_, 1);
v_isSharedCheck_6094_ = !lean_is_exclusive(v_ngen_6040_);
if (v_isSharedCheck_6094_ == 0)
{
v___x_6079_ = v_ngen_6040_;
v_isShared_6080_ = v_isSharedCheck_6094_;
goto v_resetjp_6078_;
}
else
{
lean_inc(v_idx_6077_);
lean_inc(v_namePrefix_6076_);
lean_dec(v_ngen_6040_);
v___x_6079_ = lean_box(0);
v_isShared_6080_ = v_isSharedCheck_6094_;
goto v_resetjp_6078_;
}
v_resetjp_6078_:
{
lean_object* v___x_6081_; lean_object* v___x_6082_; lean_object* v___x_6084_; 
lean_inc(v_idx_6077_);
lean_inc(v_namePrefix_6076_);
v___x_6081_ = l_Lean_Name_num___override(v_namePrefix_6076_, v_idx_6077_);
v___x_6082_ = lean_unsigned_to_nat(1u);
if (v_isShared_6080_ == 0)
{
lean_ctor_set(v___x_6079_, 1, v___x_6082_);
lean_ctor_set(v___x_6079_, 0, v___x_6081_);
v___x_6084_ = v___x_6079_;
goto v_reusejp_6083_;
}
else
{
lean_object* v_reuseFailAlloc_6093_; 
v_reuseFailAlloc_6093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6093_, 0, v___x_6081_);
lean_ctor_set(v_reuseFailAlloc_6093_, 1, v___x_6082_);
v___x_6084_ = v_reuseFailAlloc_6093_;
goto v_reusejp_6083_;
}
v_reusejp_6083_:
{
lean_object* v___x_6085_; lean_object* v___x_6086_; lean_object* v___x_6087_; lean_object* v___x_6088_; lean_object* v___x_6089_; lean_object* v___x_6090_; lean_object* v___x_6091_; 
v___x_6085_ = lean_nat_add(v_idx_6077_, v___x_6082_);
lean_dec(v_idx_6077_);
v___x_6086_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6086_, 0, v_namePrefix_6076_);
lean_ctor_set(v___x_6086_, 1, v___x_6085_);
v___x_6087_ = lean_nat_add(v_idx_6044_, v___x_6082_);
lean_dec(v_idx_6044_);
lean_inc_n(v___x_6087_, 2);
lean_inc_ref(v_act_6037_);
lean_inc_ref(v_env_6036_);
lean_inc_ref(v_cctx_6035_);
v___x_6088_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createImportedEnvironmentSeq___boxed), 8, 7);
lean_closure_set(v___x_6088_, 0, lean_box(0));
lean_closure_set(v___x_6088_, 1, v_cctx_6035_);
lean_closure_set(v___x_6088_, 2, v___x_6084_);
lean_closure_set(v___x_6088_, 3, v_env_6036_);
lean_closure_set(v___x_6088_, 4, v_act_6037_);
lean_closure_set(v___x_6088_, 5, v_start_6042_);
lean_closure_set(v___x_6088_, 6, v___x_6087_);
v___x_6089_ = lean_unsigned_to_nat(0u);
v___x_6090_ = lean_io_as_task(v___x_6088_, v___x_6089_);
v___x_6091_ = lean_array_push(v_tasks_6041_, v___x_6090_);
v_ngen_6040_ = v___x_6086_;
v_tasks_6041_ = v___x_6091_;
v_start_6042_ = v___x_6087_;
v_cnt_6043_ = v___x_6089_;
v_idx_6044_ = v___x_6087_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg___boxed(lean_object* v_cctx_6095_, lean_object* v_env_6096_, lean_object* v_act_6097_, lean_object* v_constantsPerTask_6098_, lean_object* v_n_6099_, lean_object* v_ngen_6100_, lean_object* v_tasks_6101_, lean_object* v_start_6102_, lean_object* v_cnt_6103_, lean_object* v_idx_6104_, lean_object* v___y_6105_){
_start:
{
lean_object* v_res_6106_; 
v_res_6106_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg(v_cctx_6095_, v_env_6096_, v_act_6097_, v_constantsPerTask_6098_, v_n_6099_, v_ngen_6100_, v_tasks_6101_, v_start_6102_, v_cnt_6103_, v_idx_6104_);
lean_dec(v_constantsPerTask_6098_);
return v_res_6106_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0(uint8_t v_suppressElabErrors_6115_, lean_object* v_x_6116_){
_start:
{
if (lean_obj_tag(v_x_6116_) == 1)
{
lean_object* v_pre_6117_; 
v_pre_6117_ = lean_ctor_get(v_x_6116_, 0);
switch(lean_obj_tag(v_pre_6117_))
{
case 1:
{
lean_object* v_pre_6118_; 
v_pre_6118_ = lean_ctor_get(v_pre_6117_, 0);
switch(lean_obj_tag(v_pre_6118_))
{
case 0:
{
lean_object* v_str_6119_; lean_object* v_str_6120_; lean_object* v___x_6121_; uint8_t v___x_6122_; 
v_str_6119_ = lean_ctor_get(v_x_6116_, 1);
v_str_6120_ = lean_ctor_get(v_pre_6117_, 1);
v___x_6121_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__0));
v___x_6122_ = lean_string_dec_eq(v_str_6120_, v___x_6121_);
if (v___x_6122_ == 0)
{
lean_object* v___x_6123_; uint8_t v___x_6124_; 
v___x_6123_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__1));
v___x_6124_ = lean_string_dec_eq(v_str_6120_, v___x_6123_);
if (v___x_6124_ == 0)
{
return v___x_6124_;
}
else
{
lean_object* v___x_6125_; uint8_t v___x_6126_; 
v___x_6125_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__2));
v___x_6126_ = lean_string_dec_eq(v_str_6119_, v___x_6125_);
if (v___x_6126_ == 0)
{
return v___x_6126_;
}
else
{
return v_suppressElabErrors_6115_;
}
}
}
else
{
lean_object* v___x_6127_; uint8_t v___x_6128_; 
v___x_6127_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__3));
v___x_6128_ = lean_string_dec_eq(v_str_6119_, v___x_6127_);
if (v___x_6128_ == 0)
{
return v___x_6128_;
}
else
{
return v_suppressElabErrors_6115_;
}
}
}
case 1:
{
lean_object* v_pre_6129_; 
v_pre_6129_ = lean_ctor_get(v_pre_6118_, 0);
if (lean_obj_tag(v_pre_6129_) == 0)
{
lean_object* v_str_6130_; lean_object* v_str_6131_; lean_object* v_str_6132_; lean_object* v___x_6133_; uint8_t v___x_6134_; 
v_str_6130_ = lean_ctor_get(v_x_6116_, 1);
v_str_6131_ = lean_ctor_get(v_pre_6117_, 1);
v_str_6132_ = lean_ctor_get(v_pre_6118_, 1);
v___x_6133_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__4));
v___x_6134_ = lean_string_dec_eq(v_str_6132_, v___x_6133_);
if (v___x_6134_ == 0)
{
return v___x_6134_;
}
else
{
lean_object* v___x_6135_; uint8_t v___x_6136_; 
v___x_6135_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__5));
v___x_6136_ = lean_string_dec_eq(v_str_6131_, v___x_6135_);
if (v___x_6136_ == 0)
{
return v___x_6136_;
}
else
{
lean_object* v___x_6137_; uint8_t v___x_6138_; 
v___x_6137_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__6));
v___x_6138_ = lean_string_dec_eq(v_str_6130_, v___x_6137_);
if (v___x_6138_ == 0)
{
return v___x_6138_;
}
else
{
return v_suppressElabErrors_6115_;
}
}
}
}
else
{
uint8_t v___x_6139_; 
v___x_6139_ = 0;
return v___x_6139_;
}
}
default: 
{
uint8_t v___x_6140_; 
v___x_6140_ = 0;
return v___x_6140_;
}
}
}
case 0:
{
lean_object* v_str_6141_; lean_object* v___x_6142_; uint8_t v___x_6143_; 
v_str_6141_ = lean_ctor_get(v_x_6116_, 1);
v___x_6142_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___closed__7));
v___x_6143_ = lean_string_dec_eq(v_str_6141_, v___x_6142_);
if (v___x_6143_ == 0)
{
return v___x_6143_;
}
else
{
return v_suppressElabErrors_6115_;
}
}
default: 
{
uint8_t v___x_6144_; 
v___x_6144_ = 0;
return v___x_6144_;
}
}
}
else
{
uint8_t v___x_6145_; 
v___x_6145_ = 0;
return v___x_6145_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___boxed(lean_object* v_suppressElabErrors_6146_, lean_object* v_x_6147_){
_start:
{
uint8_t v_suppressElabErrors_boxed_6148_; uint8_t v_res_6149_; lean_object* v_r_6150_; 
v_suppressElabErrors_boxed_6148_ = lean_unbox(v_suppressElabErrors_6146_);
v_res_6149_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0(v_suppressElabErrors_boxed_6148_, v_x_6147_);
lean_dec(v_x_6147_);
v_r_6150_ = lean_box(v_res_6149_);
return v_r_6150_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9(lean_object* v_opts_6151_, lean_object* v_opt_6152_){
_start:
{
lean_object* v_name_6153_; lean_object* v_defValue_6154_; lean_object* v_map_6155_; lean_object* v___x_6156_; 
v_name_6153_ = lean_ctor_get(v_opt_6152_, 0);
v_defValue_6154_ = lean_ctor_get(v_opt_6152_, 1);
v_map_6155_ = lean_ctor_get(v_opts_6151_, 0);
v___x_6156_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_6155_, v_name_6153_);
if (!lean_is_scalar(v___x_6156_))
{
lean_object* v_val_6158_; 
v_val_6158_ = lean_ctor_get(v___x_6156_, 0);
lean_inc(v_val_6158_);
lean_dec_ref_known(v___x_6156_, 1);
if (lean_obj_tag(v_val_6158_) == 1)
{
uint8_t v_v_6159_; 
v_v_6159_ = lean_ctor_get_uint8(v_val_6158_, 0);
lean_dec_ref_known(v_val_6158_, 0);
return v_v_6159_;
}
else
{
uint8_t v___x_6160_; 
lean_dec(v_val_6158_);
v___x_6160_ = lean_unbox(v_defValue_6154_);
return v___x_6160_;
}
}
else
{
uint8_t v___x_6157_; 
v___x_6157_ = lean_unbox(v_defValue_6154_);
return v___x_6157_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9___boxed(lean_object* v_opts_6161_, lean_object* v_opt_6162_){
_start:
{
uint8_t v_res_6163_; lean_object* v_r_6164_; 
v_res_6163_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9(v_opts_6161_, v_opt_6162_);
lean_dec_ref(v_opt_6162_);
lean_dec_ref(v_opts_6161_);
v_r_6164_ = lean_box(v_res_6163_);
return v_r_6164_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7(lean_object* v_ref_6166_, lean_object* v_msgData_6167_, uint8_t v_severity_6168_, uint8_t v_isSilent_6169_, lean_object* v___y_6170_, lean_object* v___y_6171_, lean_object* v___y_6172_, lean_object* v___y_6173_){
_start:
{
lean_object* v___y_6176_; uint8_t v___y_6177_; lean_object* v___y_6178_; lean_object* v___y_6179_; lean_object* v___y_6180_; lean_object* v___y_6181_; uint8_t v___y_6182_; lean_object* v_toCold_6183_; lean_object* v___y_6184_; lean_object* v___y_6213_; lean_object* v___y_6214_; uint8_t v___y_6215_; uint8_t v___y_6216_; lean_object* v___y_6217_; lean_object* v___y_6218_; uint8_t v___y_6219_; lean_object* v___y_6220_; uint8_t v___y_6240_; lean_object* v___y_6241_; lean_object* v___y_6242_; uint8_t v___y_6243_; lean_object* v___y_6244_; uint8_t v___y_6245_; lean_object* v___y_6246_; uint8_t v___y_6250_; uint8_t v___y_6251_; uint8_t v___x_6261_; uint8_t v___y_6263_; uint8_t v___x_6269_; 
v___x_6261_ = 2;
v___x_6269_ = l_Lean_instBEqMessageSeverity_beq(v_severity_6168_, v___x_6261_);
if (v___x_6269_ == 0)
{
v___y_6263_ = v___x_6269_;
goto v___jp_6262_;
}
else
{
uint8_t v___x_6270_; 
lean_inc_ref(v_msgData_6167_);
v___x_6270_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_6167_);
if (v___x_6270_ == 0)
{
v___y_6263_ = v___x_6270_;
goto v___jp_6262_;
}
else
{
lean_object* v___x_6271_; lean_object* v___x_6272_; 
lean_dec_ref(v_msgData_6167_);
v___x_6271_ = lean_box(0);
v___x_6272_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6272_, 0, v___x_6271_);
return v___x_6272_;
}
}
v___jp_6175_:
{
lean_object* v_currNamespace_6185_; lean_object* v_openDecls_6186_; lean_object* v___x_6187_; lean_object* v___x_6188_; lean_object* v___x_6189_; lean_object* v___x_6190_; lean_object* v_env_6191_; lean_object* v_nextMacroScope_6192_; lean_object* v_ngen_6193_; lean_object* v_auxDeclNGen_6194_; lean_object* v_traceState_6195_; lean_object* v_cache_6196_; lean_object* v_recordedDeps_6197_; lean_object* v_messages_6198_; lean_object* v_infoState_6199_; lean_object* v_snapshotTasks_6200_; lean_object* v___x_6202_; uint8_t v_isShared_6203_; uint8_t v_isSharedCheck_6211_; 
v_currNamespace_6185_ = lean_ctor_get(v_toCold_6183_, 4);
v_openDecls_6186_ = lean_ctor_get(v_toCold_6183_, 5);
lean_inc(v_openDecls_6186_);
lean_inc(v_currNamespace_6185_);
v___x_6187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6187_, 0, v_currNamespace_6185_);
lean_ctor_set(v___x_6187_, 1, v_openDecls_6186_);
v___x_6188_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6188_, 0, v___x_6187_);
lean_ctor_set(v___x_6188_, 1, v___y_6178_);
lean_inc_ref(v___y_6179_);
lean_inc_ref(v___y_6181_);
v___x_6189_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_6189_, 0, v___y_6181_);
lean_ctor_set(v___x_6189_, 1, v___y_6176_);
lean_ctor_set(v___x_6189_, 2, v___y_6180_);
lean_ctor_set(v___x_6189_, 3, v___y_6179_);
lean_ctor_set(v___x_6189_, 4, v___x_6188_);
lean_ctor_set_uint8(v___x_6189_, sizeof(void*)*5, v___y_6182_);
lean_ctor_set_uint8(v___x_6189_, sizeof(void*)*5 + 1, v___y_6177_);
lean_ctor_set_uint8(v___x_6189_, sizeof(void*)*5 + 2, v_isSilent_6169_);
v___x_6190_ = lean_st_ref_take(v___y_6184_);
v_env_6191_ = lean_ctor_get(v___x_6190_, 0);
v_nextMacroScope_6192_ = lean_ctor_get(v___x_6190_, 1);
v_ngen_6193_ = lean_ctor_get(v___x_6190_, 2);
v_auxDeclNGen_6194_ = lean_ctor_get(v___x_6190_, 3);
v_traceState_6195_ = lean_ctor_get(v___x_6190_, 4);
v_cache_6196_ = lean_ctor_get(v___x_6190_, 5);
v_recordedDeps_6197_ = lean_ctor_get(v___x_6190_, 6);
v_messages_6198_ = lean_ctor_get(v___x_6190_, 7);
v_infoState_6199_ = lean_ctor_get(v___x_6190_, 8);
v_snapshotTasks_6200_ = lean_ctor_get(v___x_6190_, 9);
v_isSharedCheck_6211_ = !lean_is_exclusive(v___x_6190_);
if (v_isSharedCheck_6211_ == 0)
{
v___x_6202_ = v___x_6190_;
v_isShared_6203_ = v_isSharedCheck_6211_;
goto v_resetjp_6201_;
}
else
{
lean_inc(v_snapshotTasks_6200_);
lean_inc(v_infoState_6199_);
lean_inc(v_messages_6198_);
lean_inc(v_recordedDeps_6197_);
lean_inc(v_cache_6196_);
lean_inc(v_traceState_6195_);
lean_inc(v_auxDeclNGen_6194_);
lean_inc(v_ngen_6193_);
lean_inc(v_nextMacroScope_6192_);
lean_inc(v_env_6191_);
lean_dec(v___x_6190_);
v___x_6202_ = lean_box(0);
v_isShared_6203_ = v_isSharedCheck_6211_;
goto v_resetjp_6201_;
}
v_resetjp_6201_:
{
lean_object* v___x_6204_; lean_object* v___x_6205_; lean_object* v___x_6207_; 
v___x_6204_ = lean_box(0);
v___x_6205_ = l_Lean_MessageLog_add(v___x_6189_, v_messages_6198_);
if (v_isShared_6203_ == 0)
{
lean_ctor_set(v___x_6202_, 7, v___x_6205_);
v___x_6207_ = v___x_6202_;
goto v_reusejp_6206_;
}
else
{
lean_object* v_reuseFailAlloc_6210_; 
v_reuseFailAlloc_6210_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6210_, 0, v_env_6191_);
lean_ctor_set(v_reuseFailAlloc_6210_, 1, v_nextMacroScope_6192_);
lean_ctor_set(v_reuseFailAlloc_6210_, 2, v_ngen_6193_);
lean_ctor_set(v_reuseFailAlloc_6210_, 3, v_auxDeclNGen_6194_);
lean_ctor_set(v_reuseFailAlloc_6210_, 4, v_traceState_6195_);
lean_ctor_set(v_reuseFailAlloc_6210_, 5, v_cache_6196_);
lean_ctor_set(v_reuseFailAlloc_6210_, 6, v_recordedDeps_6197_);
lean_ctor_set(v_reuseFailAlloc_6210_, 7, v___x_6205_);
lean_ctor_set(v_reuseFailAlloc_6210_, 8, v_infoState_6199_);
lean_ctor_set(v_reuseFailAlloc_6210_, 9, v_snapshotTasks_6200_);
v___x_6207_ = v_reuseFailAlloc_6210_;
goto v_reusejp_6206_;
}
v_reusejp_6206_:
{
lean_object* v___x_6208_; lean_object* v___x_6209_; 
v___x_6208_ = lean_st_ref_put(v___y_6184_, v___x_6207_);
v___x_6209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6209_, 0, v___x_6204_);
return v___x_6209_;
}
}
}
v___jp_6212_:
{
lean_object* v_fileName_6221_; lean_object* v_fileMap_6222_; lean_object* v___x_6223_; lean_object* v___x_6224_; lean_object* v_a_6225_; lean_object* v___x_6227_; uint8_t v_isShared_6228_; uint8_t v_isSharedCheck_6238_; 
v_fileName_6221_ = lean_ctor_get(v___y_6217_, 0);
v_fileMap_6222_ = lean_ctor_get(v___y_6217_, 1);
v___x_6223_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_6167_);
v___x_6224_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_LazyDiscrTree_pushArgs_spec__0_spec__0(v___x_6223_, v___y_6170_, v___y_6171_, v___y_6172_, v___y_6173_);
v_a_6225_ = lean_ctor_get(v___x_6224_, 0);
v_isSharedCheck_6238_ = !lean_is_exclusive(v___x_6224_);
if (v_isSharedCheck_6238_ == 0)
{
v___x_6227_ = v___x_6224_;
v_isShared_6228_ = v_isSharedCheck_6238_;
goto v_resetjp_6226_;
}
else
{
lean_inc(v_a_6225_);
lean_dec(v___x_6224_);
v___x_6227_ = lean_box(0);
v_isShared_6228_ = v_isSharedCheck_6238_;
goto v_resetjp_6226_;
}
v_resetjp_6226_:
{
lean_object* v___x_6229_; lean_object* v___x_6230_; lean_object* v___x_6231_; lean_object* v___x_6232_; 
lean_inc_ref_n(v_fileMap_6222_, 2);
v___x_6229_ = l_Lean_FileMap_toPosition(v_fileMap_6222_, v___y_6218_);
lean_dec(v___y_6218_);
v___x_6230_ = l_Lean_FileMap_toPosition(v_fileMap_6222_, v___y_6220_);
lean_dec(v___y_6220_);
v___x_6231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6231_, 0, v___x_6230_);
v___x_6232_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___closed__0));
if (v___y_6215_ == 0)
{
lean_del_object(v___x_6227_);
lean_dec_ref(v___y_6214_);
v___y_6176_ = v___x_6229_;
v___y_6177_ = v___y_6216_;
v___y_6178_ = v_a_6225_;
v___y_6179_ = v___x_6232_;
v___y_6180_ = v___x_6231_;
v___y_6181_ = v_fileName_6221_;
v___y_6182_ = v___y_6219_;
v_toCold_6183_ = v___y_6213_;
v___y_6184_ = v___y_6173_;
goto v___jp_6175_;
}
else
{
uint8_t v___x_6233_; 
lean_inc(v_a_6225_);
v___x_6233_ = l_Lean_MessageData_hasTag(v___y_6214_, v_a_6225_);
if (v___x_6233_ == 0)
{
lean_object* v___x_6234_; lean_object* v___x_6236_; 
lean_dec_ref_known(v___x_6231_, 1);
lean_dec_ref(v___x_6229_);
lean_dec(v_a_6225_);
v___x_6234_ = lean_box(0);
if (v_isShared_6228_ == 0)
{
lean_ctor_set(v___x_6227_, 0, v___x_6234_);
v___x_6236_ = v___x_6227_;
goto v_reusejp_6235_;
}
else
{
lean_object* v_reuseFailAlloc_6237_; 
v_reuseFailAlloc_6237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6237_, 0, v___x_6234_);
v___x_6236_ = v_reuseFailAlloc_6237_;
goto v_reusejp_6235_;
}
v_reusejp_6235_:
{
return v___x_6236_;
}
}
else
{
lean_del_object(v___x_6227_);
v___y_6176_ = v___x_6229_;
v___y_6177_ = v___y_6216_;
v___y_6178_ = v_a_6225_;
v___y_6179_ = v___x_6232_;
v___y_6180_ = v___x_6231_;
v___y_6181_ = v_fileName_6221_;
v___y_6182_ = v___y_6219_;
v_toCold_6183_ = v___y_6213_;
v___y_6184_ = v___y_6173_;
goto v___jp_6175_;
}
}
}
}
v___jp_6239_:
{
lean_object* v___x_6247_; 
v___x_6247_ = l_Lean_Syntax_getTailPos_x3f(v___y_6244_, v___y_6245_);
lean_dec(v___y_6244_);
if (!lean_is_scalar(v___x_6247_))
{
lean_object* v_val_6248_; 
v_val_6248_ = lean_ctor_get(v___x_6247_, 0);
lean_inc(v_val_6248_);
lean_dec_ref_known(v___x_6247_, 1);
v___y_6213_ = v___y_6241_;
v___y_6214_ = v___y_6242_;
v___y_6215_ = v___y_6240_;
v___y_6216_ = v___y_6243_;
v___y_6217_ = v___y_6241_;
v___y_6218_ = v___y_6246_;
v___y_6219_ = v___y_6245_;
v___y_6220_ = v_val_6248_;
goto v___jp_6212_;
}
else
{
lean_inc(v___y_6246_);
v___y_6213_ = v___y_6241_;
v___y_6214_ = v___y_6242_;
v___y_6215_ = v___y_6240_;
v___y_6216_ = v___y_6243_;
v___y_6217_ = v___y_6241_;
v___y_6218_ = v___y_6246_;
v___y_6219_ = v___y_6245_;
v___y_6220_ = v___y_6246_;
goto v___jp_6212_;
}
}
v___jp_6249_:
{
lean_object* v_toCold_6252_; lean_object* v_ref_6253_; uint8_t v_suppressElabErrors_6254_; lean_object* v___x_6255_; lean_object* v___f_6256_; lean_object* v_ref_6257_; lean_object* v___x_6258_; 
v_toCold_6252_ = lean_ctor_get(v___y_6172_, 0);
v_ref_6253_ = lean_ctor_get(v___y_6172_, 2);
v_suppressElabErrors_6254_ = lean_ctor_get_uint8(v___y_6172_, sizeof(void*)*3 + 2);
v___x_6255_ = lean_box(v_suppressElabErrors_6254_);
v___f_6256_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___boxed), 2, 1);
lean_closure_set(v___f_6256_, 0, v___x_6255_);
v_ref_6257_ = l_Lean_replaceRef(v_ref_6166_, v_ref_6253_);
v___x_6258_ = l_Lean_Syntax_getPos_x3f(v_ref_6257_, v___y_6250_);
if (!lean_is_scalar(v___x_6258_))
{
lean_object* v_val_6260_; 
v_val_6260_ = lean_ctor_get(v___x_6258_, 0);
lean_inc(v_val_6260_);
lean_dec_ref_known(v___x_6258_, 1);
v___y_6240_ = v_suppressElabErrors_6254_;
v___y_6241_ = v_toCold_6252_;
v___y_6242_ = v___f_6256_;
v___y_6243_ = v___y_6251_;
v___y_6244_ = v_ref_6257_;
v___y_6245_ = v___y_6250_;
v___y_6246_ = v_val_6260_;
goto v___jp_6239_;
}
else
{
lean_object* v___x_6259_; 
v___x_6259_ = lean_unsigned_to_nat(0u);
v___y_6240_ = v_suppressElabErrors_6254_;
v___y_6241_ = v_toCold_6252_;
v___y_6242_ = v___f_6256_;
v___y_6243_ = v___y_6251_;
v___y_6244_ = v_ref_6257_;
v___y_6245_ = v___y_6250_;
v___y_6246_ = v___x_6259_;
goto v___jp_6239_;
}
}
v___jp_6262_:
{
uint8_t v___x_6264_; uint8_t v___x_6265_; 
v___x_6264_ = 1;
v___x_6265_ = l_Lean_instBEqMessageSeverity_beq(v_severity_6168_, v___x_6264_);
if (v___x_6265_ == 0)
{
v___y_6250_ = v___y_6263_;
v___y_6251_ = v_severity_6168_;
goto v___jp_6249_;
}
else
{
lean_object* v___x_6266_; lean_object* v___x_6267_; uint8_t v___x_6268_; 
v___x_6266_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_6172_);
v___x_6267_ = l_Lean_warningAsError;
v___x_6268_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9(v___x_6266_, v___x_6267_);
lean_dec_ref(v___x_6266_);
if (v___x_6268_ == 0)
{
v___y_6250_ = v___y_6263_;
v___y_6251_ = v_severity_6168_;
goto v___jp_6249_;
}
else
{
v___y_6250_ = v___y_6263_;
v___y_6251_ = v___x_6261_;
goto v___jp_6249_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___boxed(lean_object* v_ref_6273_, lean_object* v_msgData_6274_, lean_object* v_severity_6275_, lean_object* v_isSilent_6276_, lean_object* v___y_6277_, lean_object* v___y_6278_, lean_object* v___y_6279_, lean_object* v___y_6280_, lean_object* v___y_6281_){
_start:
{
uint8_t v_severity_boxed_6282_; uint8_t v_isSilent_boxed_6283_; lean_object* v_res_6284_; 
v_severity_boxed_6282_ = lean_unbox(v_severity_6275_);
v_isSilent_boxed_6283_ = lean_unbox(v_isSilent_6276_);
v_res_6284_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7(v_ref_6273_, v_msgData_6274_, v_severity_boxed_6282_, v_isSilent_boxed_6283_, v___y_6277_, v___y_6278_, v___y_6279_, v___y_6280_);
lean_dec(v___y_6280_);
lean_dec_ref(v___y_6279_);
lean_dec(v___y_6278_);
lean_dec_ref(v___y_6277_);
lean_dec(v_ref_6273_);
return v_res_6284_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3(lean_object* v_msgData_6285_, uint8_t v_severity_6286_, uint8_t v_isSilent_6287_, lean_object* v___y_6288_, lean_object* v___y_6289_, lean_object* v___y_6290_, lean_object* v___y_6291_){
_start:
{
lean_object* v_ref_6293_; lean_object* v___x_6294_; 
v_ref_6293_ = lean_ctor_get(v___y_6290_, 2);
v___x_6294_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7(v_ref_6293_, v_msgData_6285_, v_severity_6286_, v_isSilent_6287_, v___y_6288_, v___y_6289_, v___y_6290_, v___y_6291_);
return v___x_6294_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_msgData_6295_, lean_object* v_severity_6296_, lean_object* v_isSilent_6297_, lean_object* v___y_6298_, lean_object* v___y_6299_, lean_object* v___y_6300_, lean_object* v___y_6301_, lean_object* v___y_6302_){
_start:
{
uint8_t v_severity_boxed_6303_; uint8_t v_isSilent_boxed_6304_; lean_object* v_res_6305_; 
v_severity_boxed_6303_ = lean_unbox(v_severity_6296_);
v_isSilent_boxed_6304_ = lean_unbox(v_isSilent_6297_);
v_res_6305_ = l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3(v_msgData_6295_, v_severity_boxed_6303_, v_isSilent_boxed_6304_, v___y_6298_, v___y_6299_, v___y_6300_, v___y_6301_);
lean_dec(v___y_6301_);
lean_dec_ref(v___y_6300_);
lean_dec(v___y_6299_);
lean_dec_ref(v___y_6298_);
return v_res_6305_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2(lean_object* v_msgData_6306_, lean_object* v___y_6307_, lean_object* v___y_6308_, lean_object* v___y_6309_, lean_object* v___y_6310_){
_start:
{
uint8_t v___x_6312_; uint8_t v___x_6313_; lean_object* v___x_6314_; 
v___x_6312_ = 2;
v___x_6313_ = 0;
v___x_6314_ = l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3(v_msgData_6306_, v___x_6312_, v___x_6313_, v___y_6307_, v___y_6308_, v___y_6309_, v___y_6310_);
return v___x_6314_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2___boxed(lean_object* v_msgData_6315_, lean_object* v___y_6316_, lean_object* v___y_6317_, lean_object* v___y_6318_, lean_object* v___y_6319_, lean_object* v___y_6320_){
_start:
{
lean_object* v_res_6321_; 
v_res_6321_ = l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2(v_msgData_6315_, v___y_6316_, v___y_6317_, v___y_6318_, v___y_6319_);
lean_dec(v___y_6319_);
lean_dec_ref(v___y_6318_);
lean_dec(v___y_6317_);
lean_dec_ref(v___y_6316_);
return v_res_6321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0(lean_object* v_f_6322_, lean_object* v___y_6323_, lean_object* v___y_6324_, lean_object* v___y_6325_, lean_object* v___y_6326_){
_start:
{
lean_object* v_module_6328_; lean_object* v_const_6329_; lean_object* v_exception_6330_; lean_object* v___x_6331_; lean_object* v___x_6332_; lean_object* v___x_6333_; lean_object* v___x_6334_; lean_object* v___x_6335_; lean_object* v___x_6336_; lean_object* v___x_6337_; lean_object* v___x_6338_; lean_object* v___x_6339_; lean_object* v___x_6340_; lean_object* v___x_6341_; lean_object* v___x_6342_; 
v_module_6328_ = lean_ctor_get(v_f_6322_, 0);
lean_inc(v_module_6328_);
v_const_6329_ = lean_ctor_get(v_f_6322_, 1);
lean_inc(v_const_6329_);
v_exception_6330_ = lean_ctor_get(v_f_6322_, 2);
lean_inc_ref(v_exception_6330_);
lean_dec_ref(v_f_6322_);
v___x_6331_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1);
v___x_6332_ = l_Lean_MessageData_ofName(v_const_6329_);
v___x_6333_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6333_, 0, v___x_6331_);
lean_ctor_set(v___x_6333_, 1, v___x_6332_);
v___x_6334_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3);
v___x_6335_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6335_, 0, v___x_6333_);
lean_ctor_set(v___x_6335_, 1, v___x_6334_);
v___x_6336_ = l_Lean_MessageData_ofName(v_module_6328_);
v___x_6337_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6337_, 0, v___x_6335_);
lean_ctor_set(v___x_6337_, 1, v___x_6336_);
v___x_6338_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5);
v___x_6339_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6339_, 0, v___x_6337_);
lean_ctor_set(v___x_6339_, 1, v___x_6338_);
v___x_6340_ = l_Lean_Exception_toMessageData(v_exception_6330_);
lean_dec_ref(v_exception_6330_);
v___x_6341_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6341_, 0, v___x_6339_);
lean_ctor_set(v___x_6341_, 1, v___x_6340_);
v___x_6342_ = l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2(v___x_6341_, v___y_6323_, v___y_6324_, v___y_6325_, v___y_6326_);
return v___x_6342_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0___boxed(lean_object* v_f_6343_, lean_object* v___y_6344_, lean_object* v___y_6345_, lean_object* v___y_6346_, lean_object* v___y_6347_, lean_object* v___y_6348_){
_start:
{
lean_object* v_res_6349_; 
v_res_6349_ = l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0(v_f_6343_, v___y_6344_, v___y_6345_, v___y_6346_, v___y_6347_);
lean_dec(v___y_6347_);
lean_dec_ref(v___y_6346_);
lean_dec(v___y_6345_);
lean_dec_ref(v___y_6344_);
return v_res_6349_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__3(lean_object* v_as_6350_, size_t v_i_6351_, size_t v_stop_6352_, lean_object* v_b_6353_, lean_object* v___y_6354_, lean_object* v___y_6355_, lean_object* v___y_6356_, lean_object* v___y_6357_){
_start:
{
uint8_t v___x_6359_; 
v___x_6359_ = lean_usize_dec_eq(v_i_6351_, v_stop_6352_);
if (v___x_6359_ == 0)
{
lean_object* v___x_6360_; lean_object* v___x_6361_; 
v___x_6360_ = lean_array_uget_borrowed(v_as_6350_, v_i_6351_);
lean_inc(v___x_6360_);
v___x_6361_ = l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0(v___x_6360_, v___y_6354_, v___y_6355_, v___y_6356_, v___y_6357_);
if (lean_ptr_tag(v___x_6361_) == 0)
{
lean_object* v_a_6362_; size_t v___x_6363_; size_t v___x_6364_; 
v_a_6362_ = lean_ctor_get(v___x_6361_, 0);
lean_inc(v_a_6362_);
lean_dec_ref_known(v___x_6361_, 1);
v___x_6363_ = ((size_t)1ULL);
v___x_6364_ = lean_usize_add(v_i_6351_, v___x_6363_);
v_i_6351_ = v___x_6364_;
v_b_6353_ = v_a_6362_;
goto _start;
}
else
{
return v___x_6361_;
}
}
else
{
lean_object* v___x_6366_; 
v___x_6366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6366_, 0, v_b_6353_);
return v___x_6366_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__3___boxed(lean_object* v_as_6367_, lean_object* v_i_6368_, lean_object* v_stop_6369_, lean_object* v_b_6370_, lean_object* v___y_6371_, lean_object* v___y_6372_, lean_object* v___y_6373_, lean_object* v___y_6374_, lean_object* v___y_6375_){
_start:
{
size_t v_i_boxed_6376_; size_t v_stop_boxed_6377_; lean_object* v_res_6378_; 
v_i_boxed_6376_ = lean_unbox_usize(v_i_6368_);
lean_dec(v_i_6368_);
v_stop_boxed_6377_ = lean_unbox_usize(v_stop_6369_);
lean_dec(v_stop_6369_);
v_res_6378_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__3(v_as_6367_, v_i_boxed_6376_, v_stop_boxed_6377_, v_b_6370_, v___y_6371_, v___y_6372_, v___y_6373_, v___y_6374_);
lean_dec(v___y_6374_);
lean_dec_ref(v___y_6373_);
lean_dec(v___y_6372_);
lean_dec_ref(v___y_6371_);
lean_dec_ref(v_as_6367_);
return v_res_6378_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg(lean_object* v_as_6379_, size_t v_i_6380_, size_t v_stop_6381_, lean_object* v_b_6382_){
_start:
{
uint8_t v___x_6383_; 
v___x_6383_ = lean_usize_dec_eq(v_i_6380_, v_stop_6381_);
if (v___x_6383_ == 0)
{
lean_object* v___x_6384_; lean_object* v___x_6385_; lean_object* v___x_6386_; size_t v___x_6387_; size_t v___x_6388_; 
v___x_6384_ = lean_array_uget_borrowed(v_as_6379_, v_i_6380_);
lean_inc(v___x_6384_);
v___x_6385_ = lean_task_get_own(v___x_6384_);
v___x_6386_ = l_Lean_Meta_LazyDiscrTree_InitResults_append___redArg(v_b_6382_, v___x_6385_);
v___x_6387_ = ((size_t)1ULL);
v___x_6388_ = lean_usize_add(v_i_6380_, v___x_6387_);
v_i_6380_ = v___x_6388_;
v_b_6382_ = v___x_6386_;
goto _start;
}
else
{
return v_b_6382_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_as_6390_, lean_object* v_i_6391_, lean_object* v_stop_6392_, lean_object* v_b_6393_){
_start:
{
size_t v_i_boxed_6394_; size_t v_stop_boxed_6395_; lean_object* v_res_6396_; 
v_i_boxed_6394_ = lean_unbox_usize(v_i_6391_);
lean_dec(v_i_6391_);
v_stop_boxed_6395_ = lean_unbox_usize(v_stop_6392_);
lean_dec(v_stop_6392_);
v_res_6396_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg(v_as_6390_, v_i_boxed_6394_, v_stop_boxed_6395_, v_b_6393_);
lean_dec_ref(v_as_6390_);
return v_res_6396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg(lean_object* v_z_6397_, lean_object* v_tasks_6398_){
_start:
{
lean_object* v___x_6399_; lean_object* v___x_6400_; uint8_t v___x_6401_; 
v___x_6399_ = lean_unsigned_to_nat(0u);
v___x_6400_ = lean_array_get_size(v_tasks_6398_);
v___x_6401_ = lean_nat_dec_lt(v___x_6399_, v___x_6400_);
if (v___x_6401_ == 0)
{
return v_z_6397_;
}
else
{
size_t v___x_6402_; size_t v___x_6403_; lean_object* v___x_6404_; 
v___x_6402_ = ((size_t)0ULL);
v___x_6403_ = lean_usize_of_nat(v___x_6400_);
v___x_6404_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg(v_tasks_6398_, v___x_6402_, v___x_6403_, v_z_6397_);
return v___x_6404_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg___boxed(lean_object* v_z_6405_, lean_object* v_tasks_6406_){
_start:
{
lean_object* v_res_6407_; 
v_res_6407_ = l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg(v_z_6405_, v_tasks_6406_);
lean_dec_ref(v_tasks_6406_);
return v_res_6407_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_6408_; lean_object* v___x_6409_; lean_object* v___x_6410_; 
v___x_6408_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___closed__0));
v___x_6409_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2, &l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2_once, _init_l_Lean_Meta_LazyDiscrTree_instInhabitedTrie_default___redArg___closed__2);
v___x_6410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6410_, 0, v___x_6409_);
lean_ctor_set(v___x_6410_, 1, v___x_6408_);
return v___x_6410_;
}
}
static lean_object* _init_l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_6411_; lean_object* v___x_6412_; lean_object* v___x_6413_; 
v___x_6411_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___closed__0));
v___x_6412_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__0);
v___x_6413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6413_, 0, v___x_6412_);
lean_ctor_set(v___x_6413_, 1, v___x_6411_);
return v___x_6413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg(lean_object* v_cctx_6414_, lean_object* v_ngen_6415_, lean_object* v_env_6416_, lean_object* v_act_6417_, lean_object* v_constantsPerTask_6418_, lean_object* v___y_6419_, lean_object* v___y_6420_, lean_object* v___y_6421_, lean_object* v___y_6422_){
_start:
{
lean_object* v___x_6424_; lean_object* v_moduleData_6425_; lean_object* v_n_6426_; lean_object* v___x_6427_; lean_object* v___x_6428_; lean_object* v___x_6429_; lean_object* v_a_6430_; lean_object* v___x_6432_; uint8_t v_isShared_6433_; uint8_t v_isSharedCheck_6465_; 
v___x_6424_ = l_Lean_Environment_header(v_env_6416_);
v_moduleData_6425_ = lean_ctor_get(v___x_6424_, 7);
lean_inc_ref(v_moduleData_6425_);
lean_dec_ref(v___x_6424_);
v_n_6426_ = lean_array_get_size(v_moduleData_6425_);
lean_dec_ref(v_moduleData_6425_);
v___x_6427_ = lean_unsigned_to_nat(0u);
v___x_6428_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___redArg___closed__0));
v___x_6429_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg(v_cctx_6414_, v_env_6416_, v_act_6417_, v_constantsPerTask_6418_, v_n_6426_, v_ngen_6415_, v___x_6428_, v___x_6427_, v___x_6427_, v___x_6427_);
v_a_6430_ = lean_ctor_get(v___x_6429_, 0);
v_isSharedCheck_6465_ = !lean_is_exclusive(v___x_6429_);
if (v_isSharedCheck_6465_ == 0)
{
v___x_6432_ = v___x_6429_;
v_isShared_6433_ = v_isSharedCheck_6465_;
goto v_resetjp_6431_;
}
else
{
lean_inc(v_a_6430_);
lean_dec(v___x_6429_);
v___x_6432_ = lean_box(0);
v_isShared_6433_ = v_isSharedCheck_6465_;
goto v_resetjp_6431_;
}
v_resetjp_6431_:
{
lean_object* v___x_6434_; lean_object* v_r_6435_; lean_object* v_tree_6436_; lean_object* v_errors_6437_; lean_object* v___x_6438_; uint8_t v___x_6439_; 
v___x_6434_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___closed__1);
v_r_6435_ = l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg(v___x_6434_, v_a_6430_);
lean_dec(v_a_6430_);
v_tree_6436_ = lean_ctor_get(v_r_6435_, 0);
lean_inc_ref(v_tree_6436_);
v_errors_6437_ = lean_ctor_get(v_r_6435_, 1);
lean_inc_ref(v_errors_6437_);
lean_dec_ref(v_r_6435_);
v___x_6438_ = lean_array_get_size(v_errors_6437_);
v___x_6439_ = lean_nat_dec_lt(v___x_6427_, v___x_6438_);
if (v___x_6439_ == 0)
{
lean_object* v___x_6440_; lean_object* v___x_6442_; 
lean_dec_ref(v_errors_6437_);
v___x_6440_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(v_tree_6436_);
if (v_isShared_6433_ == 0)
{
lean_ctor_set(v___x_6432_, 0, v___x_6440_);
v___x_6442_ = v___x_6432_;
goto v_reusejp_6441_;
}
else
{
lean_object* v_reuseFailAlloc_6443_; 
v_reuseFailAlloc_6443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6443_, 0, v___x_6440_);
v___x_6442_ = v_reuseFailAlloc_6443_;
goto v_reusejp_6441_;
}
v_reusejp_6441_:
{
return v___x_6442_;
}
}
else
{
lean_object* v___x_6444_; size_t v___x_6445_; size_t v___x_6446_; lean_object* v___x_6447_; 
lean_del_object(v___x_6432_);
v___x_6444_ = lean_box(0);
v___x_6445_ = ((size_t)0ULL);
v___x_6446_ = lean_usize_of_nat(v___x_6438_);
v___x_6447_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__3(v_errors_6437_, v___x_6445_, v___x_6446_, v___x_6444_, v___y_6419_, v___y_6420_, v___y_6421_, v___y_6422_);
lean_dec_ref(v_errors_6437_);
if (lean_ptr_tag(v___x_6447_) == 0)
{
lean_object* v___x_6449_; uint8_t v_isShared_6450_; uint8_t v_isSharedCheck_6455_; 
v_isSharedCheck_6455_ = !lean_is_exclusive(v___x_6447_);
if (v_isSharedCheck_6455_ == 0)
{
lean_object* v_unused_6456_; 
v_unused_6456_ = lean_ctor_get(v___x_6447_, 0);
lean_dec(v_unused_6456_);
v___x_6449_ = v___x_6447_;
v_isShared_6450_ = v_isSharedCheck_6455_;
goto v_resetjp_6448_;
}
else
{
lean_dec(v___x_6447_);
v___x_6449_ = lean_box(0);
v_isShared_6450_ = v_isSharedCheck_6455_;
goto v_resetjp_6448_;
}
v_resetjp_6448_:
{
lean_object* v___x_6451_; lean_object* v___x_6453_; 
v___x_6451_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(v_tree_6436_);
if (v_isShared_6450_ == 0)
{
lean_ctor_set(v___x_6449_, 0, v___x_6451_);
v___x_6453_ = v___x_6449_;
goto v_reusejp_6452_;
}
else
{
lean_object* v_reuseFailAlloc_6454_; 
v_reuseFailAlloc_6454_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6454_, 0, v___x_6451_);
v___x_6453_ = v_reuseFailAlloc_6454_;
goto v_reusejp_6452_;
}
v_reusejp_6452_:
{
return v___x_6453_;
}
}
}
else
{
lean_object* v_a_6457_; lean_object* v___x_6459_; uint8_t v_isShared_6460_; uint8_t v_isSharedCheck_6464_; 
lean_dec_ref(v_tree_6436_);
v_a_6457_ = lean_ctor_get(v___x_6447_, 0);
v_isSharedCheck_6464_ = !lean_is_exclusive(v___x_6447_);
if (v_isSharedCheck_6464_ == 0)
{
v___x_6459_ = v___x_6447_;
v_isShared_6460_ = v_isSharedCheck_6464_;
goto v_resetjp_6458_;
}
else
{
lean_inc(v_a_6457_);
lean_dec(v___x_6447_);
v___x_6459_ = lean_box(0);
v_isShared_6460_ = v_isSharedCheck_6464_;
goto v_resetjp_6458_;
}
v_resetjp_6458_:
{
lean_object* v___x_6462_; 
if (v_isShared_6460_ == 0)
{
v___x_6462_ = v___x_6459_;
goto v_reusejp_6461_;
}
else
{
lean_object* v_reuseFailAlloc_6463_; 
v_reuseFailAlloc_6463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6463_, 0, v_a_6457_);
v___x_6462_ = v_reuseFailAlloc_6463_;
goto v_reusejp_6461_;
}
v_reusejp_6461_:
{
return v___x_6462_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg___boxed(lean_object* v_cctx_6466_, lean_object* v_ngen_6467_, lean_object* v_env_6468_, lean_object* v_act_6469_, lean_object* v_constantsPerTask_6470_, lean_object* v___y_6471_, lean_object* v___y_6472_, lean_object* v___y_6473_, lean_object* v___y_6474_, lean_object* v___y_6475_){
_start:
{
lean_object* v_res_6476_; 
v_res_6476_ = l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg(v_cctx_6466_, v_ngen_6467_, v_env_6468_, v_act_6469_, v_constantsPerTask_6470_, v___y_6471_, v___y_6472_, v___y_6473_, v___y_6474_);
lean_dec(v___y_6474_);
lean_dec_ref(v___y_6473_);
lean_dec(v___y_6472_);
lean_dec_ref(v___y_6471_);
lean_dec(v_constantsPerTask_6470_);
return v_res_6476_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___lam__0(lean_object* v_a_6477_, lean_object* v___x_6478_, lean_object* v_addEntry_6479_, lean_object* v_constantsPerTask_6480_, lean_object* v_droppedEntriesRef_6481_, lean_object* v_droppedKeys_6482_, lean_object* v___y_6483_, lean_object* v___y_6484_, lean_object* v___y_6485_, lean_object* v___y_6486_){
_start:
{
lean_object* v___x_6488_; lean_object* v_env_6489_; lean_object* v___x_6490_; lean_object* v___x_6491_; 
v___x_6488_ = lean_st_ref_get(v___y_6486_);
v_env_6489_ = lean_ctor_get(v___x_6488_, 0);
lean_inc_ref(v_env_6489_);
lean_dec(v___x_6488_);
lean_inc_ref(v_a_6477_);
v___x_6490_ = l_Lean_Meta_LazyDiscrTree_createTreeCtx(v_a_6477_);
v___x_6491_ = l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg(v___x_6490_, v___x_6478_, v_env_6489_, v_addEntry_6479_, v_constantsPerTask_6480_, v___y_6483_, v___y_6484_, v___y_6485_, v___y_6486_);
if (lean_ptr_tag(v___x_6491_) == 0)
{
if (lean_obj_tag(v_droppedEntriesRef_6481_) == 1)
{
lean_object* v_a_6492_; lean_object* v_val_6493_; lean_object* v___x_6495_; uint8_t v_isShared_6496_; uint8_t v_isSharedCheck_6526_; 
v_a_6492_ = lean_ctor_get(v___x_6491_, 0);
lean_inc(v_a_6492_);
lean_dec_ref_known(v___x_6491_, 1);
v_val_6493_ = lean_ctor_get(v_droppedEntriesRef_6481_, 0);
v_isSharedCheck_6526_ = !lean_is_exclusive(v_droppedEntriesRef_6481_);
if (v_isSharedCheck_6526_ == 0)
{
v___x_6495_ = v_droppedEntriesRef_6481_;
v_isShared_6496_ = v_isSharedCheck_6526_;
goto v_resetjp_6494_;
}
else
{
lean_inc(v_val_6493_);
lean_dec(v_droppedEntriesRef_6481_);
v___x_6495_ = lean_box(0);
v_isShared_6496_ = v_isSharedCheck_6526_;
goto v_resetjp_6494_;
}
v_resetjp_6494_:
{
lean_object* v___x_6497_; 
v___x_6497_ = l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(v_a_6492_, v_droppedKeys_6482_, v___y_6483_, v___y_6484_, v___y_6485_, v___y_6486_);
lean_dec(v_droppedKeys_6482_);
if (lean_ptr_tag(v___x_6497_) == 0)
{
lean_object* v_a_6498_; lean_object* v___x_6500_; uint8_t v_isShared_6501_; uint8_t v_isSharedCheck_6517_; 
v_a_6498_ = lean_ctor_get(v___x_6497_, 0);
v_isSharedCheck_6517_ = !lean_is_exclusive(v___x_6497_);
if (v_isSharedCheck_6517_ == 0)
{
v___x_6500_ = v___x_6497_;
v_isShared_6501_ = v_isSharedCheck_6517_;
goto v_resetjp_6499_;
}
else
{
lean_inc(v_a_6498_);
lean_dec(v___x_6497_);
v___x_6500_ = lean_box(0);
v_isShared_6501_ = v_isSharedCheck_6517_;
goto v_resetjp_6499_;
}
v_resetjp_6499_:
{
lean_object* v_fst_6502_; lean_object* v_snd_6503_; lean_object* v___x_6504_; lean_object* v___y_6506_; 
v_fst_6502_ = lean_ctor_get(v_a_6498_, 0);
lean_inc(v_fst_6502_);
v_snd_6503_ = lean_ctor_get(v_a_6498_, 1);
lean_inc(v_snd_6503_);
lean_dec(v_a_6498_);
v___x_6504_ = lean_st_ref_get(v_val_6493_);
if (!lean_is_scalar(v___x_6504_))
{
lean_object* v_val_6516_; 
v_val_6516_ = lean_ctor_get(v___x_6504_, 0);
lean_inc(v_val_6516_);
lean_dec_ref_known(v___x_6504_, 1);
v___y_6506_ = v_val_6516_;
goto v___jp_6505_;
}
else
{
lean_object* v___x_6515_; 
v___x_6515_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___y_6506_ = v___x_6515_;
goto v___jp_6505_;
}
v___jp_6505_:
{
lean_object* v___x_6507_; lean_object* v___x_6509_; 
v___x_6507_ = l_Array_append___redArg(v___y_6506_, v_fst_6502_);
lean_dec(v_fst_6502_);
if (v_isShared_6496_ == 0)
{
lean_ctor_set(v___x_6495_, 0, v___x_6507_);
v___x_6509_ = v___x_6495_;
goto v_reusejp_6508_;
}
else
{
lean_object* v_reuseFailAlloc_6514_; 
v_reuseFailAlloc_6514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6514_, 0, v___x_6507_);
v___x_6509_ = v_reuseFailAlloc_6514_;
goto v_reusejp_6508_;
}
v_reusejp_6508_:
{
lean_object* v___x_6510_; lean_object* v___x_6512_; 
v___x_6510_ = lean_st_ref_swap(v_val_6493_, v___x_6509_);
lean_dec(v_val_6493_);
lean_dec(v___x_6510_);
if (v_isShared_6501_ == 0)
{
lean_ctor_set(v___x_6500_, 0, v_snd_6503_);
v___x_6512_ = v___x_6500_;
goto v_reusejp_6511_;
}
else
{
lean_object* v_reuseFailAlloc_6513_; 
v_reuseFailAlloc_6513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6513_, 0, v_snd_6503_);
v___x_6512_ = v_reuseFailAlloc_6513_;
goto v_reusejp_6511_;
}
v_reusejp_6511_:
{
return v___x_6512_;
}
}
}
}
}
else
{
lean_object* v_a_6518_; lean_object* v___x_6520_; uint8_t v_isShared_6521_; uint8_t v_isSharedCheck_6525_; 
lean_del_object(v___x_6495_);
lean_dec(v_val_6493_);
v_a_6518_ = lean_ctor_get(v___x_6497_, 0);
v_isSharedCheck_6525_ = !lean_is_exclusive(v___x_6497_);
if (v_isSharedCheck_6525_ == 0)
{
v___x_6520_ = v___x_6497_;
v_isShared_6521_ = v_isSharedCheck_6525_;
goto v_resetjp_6519_;
}
else
{
lean_inc(v_a_6518_);
lean_dec(v___x_6497_);
v___x_6520_ = lean_box(0);
v_isShared_6521_ = v_isSharedCheck_6525_;
goto v_resetjp_6519_;
}
v_resetjp_6519_:
{
lean_object* v___x_6523_; 
if (v_isShared_6521_ == 0)
{
v___x_6523_ = v___x_6520_;
goto v_reusejp_6522_;
}
else
{
lean_object* v_reuseFailAlloc_6524_; 
v_reuseFailAlloc_6524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6524_, 0, v_a_6518_);
v___x_6523_ = v_reuseFailAlloc_6524_;
goto v_reusejp_6522_;
}
v_reusejp_6522_:
{
return v___x_6523_;
}
}
}
}
}
else
{
lean_object* v_a_6527_; lean_object* v___x_6528_; 
lean_dec(v_droppedEntriesRef_6481_);
v_a_6527_ = lean_ctor_get(v___x_6491_, 0);
lean_inc(v_a_6527_);
lean_dec_ref_known(v___x_6491_, 1);
v___x_6528_ = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v_a_6527_, v_droppedKeys_6482_, v___y_6483_, v___y_6484_, v___y_6485_, v___y_6486_);
return v___x_6528_;
}
}
else
{
lean_dec(v_droppedKeys_6482_);
lean_dec(v_droppedEntriesRef_6481_);
return v___x_6491_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___lam__0___boxed(lean_object* v_a_6529_, lean_object* v___x_6530_, lean_object* v_addEntry_6531_, lean_object* v_constantsPerTask_6532_, lean_object* v_droppedEntriesRef_6533_, lean_object* v_droppedKeys_6534_, lean_object* v___y_6535_, lean_object* v___y_6536_, lean_object* v___y_6537_, lean_object* v___y_6538_, lean_object* v___y_6539_){
_start:
{
lean_object* v_res_6540_; 
v_res_6540_ = l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___lam__0(v_a_6529_, v___x_6530_, v_addEntry_6531_, v_constantsPerTask_6532_, v_droppedEntriesRef_6533_, v_droppedKeys_6534_, v___y_6535_, v___y_6536_, v___y_6537_, v___y_6538_);
lean_dec(v___y_6538_);
lean_dec_ref(v___y_6537_);
lean_dec(v___y_6536_);
lean_dec_ref(v___y_6535_);
lean_dec(v_constantsPerTask_6532_);
lean_dec_ref(v_a_6529_);
return v_res_6540_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg(lean_object* v_ref_6542_, lean_object* v_addEntry_6543_, lean_object* v_droppedKeys_6544_, lean_object* v_constantsPerTask_6545_, lean_object* v_droppedEntriesRef_6546_, lean_object* v_ty_6547_, lean_object* v_a_6548_, lean_object* v_a_6549_, lean_object* v_a_6550_, lean_object* v_a_6551_){
_start:
{
lean_object* v_a_6554_; lean_object* v___x_6576_; lean_object* v_ngen_6577_; lean_object* v_namePrefix_6578_; lean_object* v_idx_6579_; lean_object* v___x_6581_; uint8_t v_isShared_6582_; uint8_t v_isSharedCheck_6625_; 
v___x_6576_ = lean_st_ref_get(v_a_6551_);
v_ngen_6577_ = lean_ctor_get(v___x_6576_, 2);
lean_inc_ref(v_ngen_6577_);
lean_dec(v___x_6576_);
v_namePrefix_6578_ = lean_ctor_get(v_ngen_6577_, 0);
v_idx_6579_ = lean_ctor_get(v_ngen_6577_, 1);
v_isSharedCheck_6625_ = !lean_is_exclusive(v_ngen_6577_);
if (v_isSharedCheck_6625_ == 0)
{
v___x_6581_ = v_ngen_6577_;
v_isShared_6582_ = v_isSharedCheck_6625_;
goto v_resetjp_6580_;
}
else
{
lean_inc(v_idx_6579_);
lean_inc(v_namePrefix_6578_);
lean_dec(v_ngen_6577_);
v___x_6581_ = lean_box(0);
v_isShared_6582_ = v_isSharedCheck_6625_;
goto v_resetjp_6580_;
}
v___jp_6553_:
{
lean_object* v___x_6555_; 
v___x_6555_ = l_Lean_Meta_LazyDiscrTree_getMatch___redArg(v_a_6554_, v_ty_6547_, v_a_6548_, v_a_6549_, v_a_6550_, v_a_6551_);
if (lean_ptr_tag(v___x_6555_) == 0)
{
lean_object* v_a_6556_; lean_object* v___x_6558_; uint8_t v_isShared_6559_; uint8_t v_isSharedCheck_6567_; 
v_a_6556_ = lean_ctor_get(v___x_6555_, 0);
v_isSharedCheck_6567_ = !lean_is_exclusive(v___x_6555_);
if (v_isSharedCheck_6567_ == 0)
{
v___x_6558_ = v___x_6555_;
v_isShared_6559_ = v_isSharedCheck_6567_;
goto v_resetjp_6557_;
}
else
{
lean_inc(v_a_6556_);
lean_dec(v___x_6555_);
v___x_6558_ = lean_box(0);
v_isShared_6559_ = v_isSharedCheck_6567_;
goto v_resetjp_6557_;
}
v_resetjp_6557_:
{
lean_object* v_fst_6560_; lean_object* v_snd_6561_; lean_object* v___x_6562_; lean_object* v___x_6563_; lean_object* v___x_6565_; 
v_fst_6560_ = lean_ctor_get(v_a_6556_, 0);
lean_inc(v_fst_6560_);
v_snd_6561_ = lean_ctor_get(v_a_6556_, 1);
lean_inc(v_snd_6561_);
lean_dec(v_a_6556_);
v___x_6562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6562_, 0, v_snd_6561_);
v___x_6563_ = lean_st_ref_swap(v_ref_6542_, v___x_6562_);
lean_dec(v___x_6563_);
if (v_isShared_6559_ == 0)
{
lean_ctor_set(v___x_6558_, 0, v_fst_6560_);
v___x_6565_ = v___x_6558_;
goto v_reusejp_6564_;
}
else
{
lean_object* v_reuseFailAlloc_6566_; 
v_reuseFailAlloc_6566_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6566_, 0, v_fst_6560_);
v___x_6565_ = v_reuseFailAlloc_6566_;
goto v_reusejp_6564_;
}
v_reusejp_6564_:
{
return v___x_6565_;
}
}
}
else
{
lean_object* v_a_6568_; lean_object* v___x_6570_; uint8_t v_isShared_6571_; uint8_t v_isSharedCheck_6575_; 
v_a_6568_ = lean_ctor_get(v___x_6555_, 0);
v_isSharedCheck_6575_ = !lean_is_exclusive(v___x_6555_);
if (v_isSharedCheck_6575_ == 0)
{
v___x_6570_ = v___x_6555_;
v_isShared_6571_ = v_isSharedCheck_6575_;
goto v_resetjp_6569_;
}
else
{
lean_inc(v_a_6568_);
lean_dec(v___x_6555_);
v___x_6570_ = lean_box(0);
v_isShared_6571_ = v_isSharedCheck_6575_;
goto v_resetjp_6569_;
}
v_resetjp_6569_:
{
lean_object* v___x_6573_; 
if (v_isShared_6571_ == 0)
{
v___x_6573_ = v___x_6570_;
goto v_reusejp_6572_;
}
else
{
lean_object* v_reuseFailAlloc_6574_; 
v_reuseFailAlloc_6574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6574_, 0, v_a_6568_);
v___x_6573_ = v_reuseFailAlloc_6574_;
goto v_reusejp_6572_;
}
v_reusejp_6572_:
{
return v___x_6573_;
}
}
}
}
v_resetjp_6580_:
{
lean_object* v___x_6583_; lean_object* v___x_6584_; lean_object* v___x_6586_; 
lean_inc(v_idx_6579_);
lean_inc(v_namePrefix_6578_);
v___x_6583_ = l_Lean_Name_num___override(v_namePrefix_6578_, v_idx_6579_);
v___x_6584_ = lean_unsigned_to_nat(1u);
if (v_isShared_6582_ == 0)
{
lean_ctor_set(v___x_6581_, 1, v___x_6584_);
lean_ctor_set(v___x_6581_, 0, v___x_6583_);
v___x_6586_ = v___x_6581_;
goto v_reusejp_6585_;
}
else
{
lean_object* v_reuseFailAlloc_6624_; 
v_reuseFailAlloc_6624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6624_, 0, v___x_6583_);
lean_ctor_set(v_reuseFailAlloc_6624_, 1, v___x_6584_);
v___x_6586_ = v_reuseFailAlloc_6624_;
goto v_reusejp_6585_;
}
v_reusejp_6585_:
{
lean_object* v___f_6587_; lean_object* v___x_6588_; lean_object* v___x_6589_; lean_object* v___x_6590_; lean_object* v_env_6591_; lean_object* v_nextMacroScope_6592_; lean_object* v_auxDeclNGen_6593_; lean_object* v_traceState_6594_; lean_object* v_cache_6595_; lean_object* v_recordedDeps_6596_; lean_object* v_messages_6597_; lean_object* v_infoState_6598_; lean_object* v_snapshotTasks_6599_; lean_object* v___x_6601_; uint8_t v_isShared_6602_; uint8_t v_isSharedCheck_6622_; 
lean_inc_ref(v_a_6550_);
v___f_6587_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_6587_, 0, v_a_6550_);
lean_closure_set(v___f_6587_, 1, v___x_6586_);
lean_closure_set(v___f_6587_, 2, v_addEntry_6543_);
lean_closure_set(v___f_6587_, 3, v_constantsPerTask_6545_);
lean_closure_set(v___f_6587_, 4, v_droppedEntriesRef_6546_);
lean_closure_set(v___f_6587_, 5, v_droppedKeys_6544_);
v___x_6588_ = lean_nat_add(v_idx_6579_, v___x_6584_);
lean_dec(v_idx_6579_);
v___x_6589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6589_, 0, v_namePrefix_6578_);
lean_ctor_set(v___x_6589_, 1, v___x_6588_);
v___x_6590_ = lean_st_ref_take(v_a_6551_);
v_env_6591_ = lean_ctor_get(v___x_6590_, 0);
v_nextMacroScope_6592_ = lean_ctor_get(v___x_6590_, 1);
v_auxDeclNGen_6593_ = lean_ctor_get(v___x_6590_, 3);
v_traceState_6594_ = lean_ctor_get(v___x_6590_, 4);
v_cache_6595_ = lean_ctor_get(v___x_6590_, 5);
v_recordedDeps_6596_ = lean_ctor_get(v___x_6590_, 6);
v_messages_6597_ = lean_ctor_get(v___x_6590_, 7);
v_infoState_6598_ = lean_ctor_get(v___x_6590_, 8);
v_snapshotTasks_6599_ = lean_ctor_get(v___x_6590_, 9);
v_isSharedCheck_6622_ = !lean_is_exclusive(v___x_6590_);
if (v_isSharedCheck_6622_ == 0)
{
lean_object* v_unused_6623_; 
v_unused_6623_ = lean_ctor_get(v___x_6590_, 2);
lean_dec(v_unused_6623_);
v___x_6601_ = v___x_6590_;
v_isShared_6602_ = v_isSharedCheck_6622_;
goto v_resetjp_6600_;
}
else
{
lean_inc(v_snapshotTasks_6599_);
lean_inc(v_infoState_6598_);
lean_inc(v_messages_6597_);
lean_inc(v_recordedDeps_6596_);
lean_inc(v_cache_6595_);
lean_inc(v_traceState_6594_);
lean_inc(v_auxDeclNGen_6593_);
lean_inc(v_nextMacroScope_6592_);
lean_inc(v_env_6591_);
lean_dec(v___x_6590_);
v___x_6601_ = lean_box(0);
v_isShared_6602_ = v_isSharedCheck_6622_;
goto v_resetjp_6600_;
}
v_resetjp_6600_:
{
lean_object* v___x_6604_; 
if (v_isShared_6602_ == 0)
{
lean_ctor_set(v___x_6601_, 2, v___x_6589_);
v___x_6604_ = v___x_6601_;
goto v_reusejp_6603_;
}
else
{
lean_object* v_reuseFailAlloc_6621_; 
v_reuseFailAlloc_6621_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6621_, 0, v_env_6591_);
lean_ctor_set(v_reuseFailAlloc_6621_, 1, v_nextMacroScope_6592_);
lean_ctor_set(v_reuseFailAlloc_6621_, 2, v___x_6589_);
lean_ctor_set(v_reuseFailAlloc_6621_, 3, v_auxDeclNGen_6593_);
lean_ctor_set(v_reuseFailAlloc_6621_, 4, v_traceState_6594_);
lean_ctor_set(v_reuseFailAlloc_6621_, 5, v_cache_6595_);
lean_ctor_set(v_reuseFailAlloc_6621_, 6, v_recordedDeps_6596_);
lean_ctor_set(v_reuseFailAlloc_6621_, 7, v_messages_6597_);
lean_ctor_set(v_reuseFailAlloc_6621_, 8, v_infoState_6598_);
lean_ctor_set(v_reuseFailAlloc_6621_, 9, v_snapshotTasks_6599_);
v___x_6604_ = v_reuseFailAlloc_6621_;
goto v_reusejp_6603_;
}
v_reusejp_6603_:
{
lean_object* v___x_6605_; lean_object* v___x_6606_; 
v___x_6605_ = lean_st_ref_put(v_a_6551_, v___x_6604_);
v___x_6606_ = lean_st_ref_get(v_ref_6542_);
if (!lean_is_scalar(v___x_6606_))
{
lean_object* v_val_6620_; 
lean_dec_ref(v___f_6587_);
v_val_6620_ = lean_ctor_get(v___x_6606_, 0);
lean_inc(v_val_6620_);
lean_dec_ref_known(v___x_6606_, 1);
v_a_6554_ = v_val_6620_;
goto v___jp_6553_;
}
else
{
lean_object* v___x_6607_; lean_object* v___x_6608_; lean_object* v___x_6609_; lean_object* v___x_6610_; 
v___x_6607_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_6550_);
v___x_6608_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___closed__0));
v___x_6609_ = lean_box(0);
v___x_6610_ = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(v___x_6608_, v___x_6607_, v___f_6587_, v___x_6609_, v_a_6548_, v_a_6549_, v_a_6550_, v_a_6551_);
lean_dec_ref(v___x_6607_);
if (lean_ptr_tag(v___x_6610_) == 0)
{
lean_object* v_a_6611_; 
v_a_6611_ = lean_ctor_get(v___x_6610_, 0);
lean_inc(v_a_6611_);
lean_dec_ref_known(v___x_6610_, 1);
v_a_6554_ = v_a_6611_;
goto v___jp_6553_;
}
else
{
lean_object* v_a_6612_; lean_object* v___x_6614_; uint8_t v_isShared_6615_; uint8_t v_isSharedCheck_6619_; 
lean_dec_ref(v_ty_6547_);
v_a_6612_ = lean_ctor_get(v___x_6610_, 0);
v_isSharedCheck_6619_ = !lean_is_exclusive(v___x_6610_);
if (v_isSharedCheck_6619_ == 0)
{
v___x_6614_ = v___x_6610_;
v_isShared_6615_ = v_isSharedCheck_6619_;
goto v_resetjp_6613_;
}
else
{
lean_inc(v_a_6612_);
lean_dec(v___x_6610_);
v___x_6614_ = lean_box(0);
v_isShared_6615_ = v_isSharedCheck_6619_;
goto v_resetjp_6613_;
}
v_resetjp_6613_:
{
lean_object* v___x_6617_; 
if (v_isShared_6615_ == 0)
{
v___x_6617_ = v___x_6614_;
goto v_reusejp_6616_;
}
else
{
lean_object* v_reuseFailAlloc_6618_; 
v_reuseFailAlloc_6618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6618_, 0, v_a_6612_);
v___x_6617_ = v_reuseFailAlloc_6618_;
goto v_reusejp_6616_;
}
v_reusejp_6616_:
{
return v___x_6617_;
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
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg___boxed(lean_object* v_ref_6626_, lean_object* v_addEntry_6627_, lean_object* v_droppedKeys_6628_, lean_object* v_constantsPerTask_6629_, lean_object* v_droppedEntriesRef_6630_, lean_object* v_ty_6631_, lean_object* v_a_6632_, lean_object* v_a_6633_, lean_object* v_a_6634_, lean_object* v_a_6635_, lean_object* v_a_6636_){
_start:
{
lean_object* v_res_6637_; 
v_res_6637_ = l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg(v_ref_6626_, v_addEntry_6627_, v_droppedKeys_6628_, v_constantsPerTask_6629_, v_droppedEntriesRef_6630_, v_ty_6631_, v_a_6632_, v_a_6633_, v_a_6634_, v_a_6635_);
lean_dec(v_a_6635_);
lean_dec_ref(v_a_6634_);
lean_dec(v_a_6633_);
lean_dec_ref(v_a_6632_);
lean_dec(v_ref_6626_);
return v_res_6637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches(lean_object* v_00_u03b1_6638_, lean_object* v_ref_6639_, lean_object* v_addEntry_6640_, lean_object* v_droppedKeys_6641_, lean_object* v_constantsPerTask_6642_, lean_object* v_droppedEntriesRef_6643_, lean_object* v_ty_6644_, lean_object* v_a_6645_, lean_object* v_a_6646_, lean_object* v_a_6647_, lean_object* v_a_6648_){
_start:
{
lean_object* v___x_6650_; 
v___x_6650_ = l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg(v_ref_6639_, v_addEntry_6640_, v_droppedKeys_6641_, v_constantsPerTask_6642_, v_droppedEntriesRef_6643_, v_ty_6644_, v_a_6645_, v_a_6646_, v_a_6647_, v_a_6648_);
return v___x_6650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findImportMatches___boxed(lean_object* v_00_u03b1_6651_, lean_object* v_ref_6652_, lean_object* v_addEntry_6653_, lean_object* v_droppedKeys_6654_, lean_object* v_constantsPerTask_6655_, lean_object* v_droppedEntriesRef_6656_, lean_object* v_ty_6657_, lean_object* v_a_6658_, lean_object* v_a_6659_, lean_object* v_a_6660_, lean_object* v_a_6661_, lean_object* v_a_6662_){
_start:
{
lean_object* v_res_6663_; 
v_res_6663_ = l_Lean_Meta_LazyDiscrTree_findImportMatches(v_00_u03b1_6651_, v_ref_6652_, v_addEntry_6653_, v_droppedKeys_6654_, v_constantsPerTask_6655_, v_droppedEntriesRef_6656_, v_ty_6657_, v_a_6658_, v_a_6659_, v_a_6660_, v_a_6661_);
lean_dec(v_a_6661_);
lean_dec_ref(v_a_6660_);
lean_dec(v_a_6659_);
lean_dec_ref(v_a_6658_);
lean_dec(v_ref_6652_);
return v_res_6663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0(lean_object* v_00_u03b1_6664_, lean_object* v_cctx_6665_, lean_object* v_ngen_6666_, lean_object* v_env_6667_, lean_object* v_act_6668_, lean_object* v_constantsPerTask_6669_, lean_object* v___y_6670_, lean_object* v___y_6671_, lean_object* v___y_6672_, lean_object* v___y_6673_){
_start:
{
lean_object* v___x_6675_; 
v___x_6675_ = l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___redArg(v_cctx_6665_, v_ngen_6666_, v_env_6667_, v_act_6668_, v_constantsPerTask_6669_, v___y_6670_, v___y_6671_, v___y_6672_, v___y_6673_);
return v___x_6675_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0___boxed(lean_object* v_00_u03b1_6676_, lean_object* v_cctx_6677_, lean_object* v_ngen_6678_, lean_object* v_env_6679_, lean_object* v_act_6680_, lean_object* v_constantsPerTask_6681_, lean_object* v___y_6682_, lean_object* v___y_6683_, lean_object* v___y_6684_, lean_object* v___y_6685_, lean_object* v___y_6686_){
_start:
{
lean_object* v_res_6687_; 
v_res_6687_ = l_Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0(v_00_u03b1_6676_, v_cctx_6677_, v_ngen_6678_, v_env_6679_, v_act_6680_, v_constantsPerTask_6681_, v___y_6682_, v___y_6683_, v___y_6684_, v___y_6685_);
lean_dec(v___y_6685_);
lean_dec_ref(v___y_6684_);
lean_dec(v___y_6683_);
lean_dec_ref(v___y_6682_);
lean_dec(v_constantsPerTask_6681_);
return v_res_6687_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1(lean_object* v_00_u03b1_6688_, lean_object* v_cctx_6689_, lean_object* v_env_6690_, lean_object* v_act_6691_, lean_object* v_constantsPerTask_6692_, lean_object* v_n_6693_, lean_object* v_ngen_6694_, lean_object* v_tasks_6695_, lean_object* v_start_6696_, lean_object* v_cnt_6697_, lean_object* v_idx_6698_, lean_object* v___y_6699_, lean_object* v___y_6700_, lean_object* v___y_6701_, lean_object* v___y_6702_){
_start:
{
lean_object* v___x_6704_; 
v___x_6704_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___redArg(v_cctx_6689_, v_env_6690_, v_act_6691_, v_constantsPerTask_6692_, v_n_6693_, v_ngen_6694_, v_tasks_6695_, v_start_6696_, v_cnt_6697_, v_idx_6698_);
return v___x_6704_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1___boxed(lean_object* v_00_u03b1_6705_, lean_object* v_cctx_6706_, lean_object* v_env_6707_, lean_object* v_act_6708_, lean_object* v_constantsPerTask_6709_, lean_object* v_n_6710_, lean_object* v_ngen_6711_, lean_object* v_tasks_6712_, lean_object* v_start_6713_, lean_object* v_cnt_6714_, lean_object* v_idx_6715_, lean_object* v___y_6716_, lean_object* v___y_6717_, lean_object* v___y_6718_, lean_object* v___y_6719_, lean_object* v___y_6720_){
_start:
{
lean_object* v_res_6721_; 
v_res_6721_ = l___private_Lean_Meta_LazyDiscrTree_0__Lean_Meta_LazyDiscrTree_createImportedDiscrTree_go___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__1(v_00_u03b1_6705_, v_cctx_6706_, v_env_6707_, v_act_6708_, v_constantsPerTask_6709_, v_n_6710_, v_ngen_6711_, v_tasks_6712_, v_start_6713_, v_cnt_6714_, v_idx_6715_, v___y_6716_, v___y_6717_, v___y_6718_, v___y_6719_);
lean_dec(v___y_6719_);
lean_dec_ref(v___y_6718_);
lean_dec(v___y_6717_);
lean_dec_ref(v___y_6716_);
lean_dec(v_constantsPerTask_6709_);
return v_res_6721_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2(lean_object* v_00_u03b1_6722_, lean_object* v_z_6723_, lean_object* v_tasks_6724_){
_start:
{
lean_object* v___x_6725_; 
v___x_6725_ = l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___redArg(v_z_6723_, v_tasks_6724_);
return v___x_6725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2___boxed(lean_object* v_00_u03b1_6726_, lean_object* v_z_6727_, lean_object* v_tasks_6728_){
_start:
{
lean_object* v_res_6729_; 
v_res_6729_ = l_Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2(v_00_u03b1_6726_, v_z_6727_, v_tasks_6728_);
lean_dec_ref(v_tasks_6728_);
return v_res_6729_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5(lean_object* v_00_u03b1_6730_, lean_object* v_as_6731_, size_t v_i_6732_, size_t v_stop_6733_, lean_object* v_b_6734_){
_start:
{
lean_object* v___x_6735_; 
v___x_6735_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___redArg(v_as_6731_, v_i_6732_, v_stop_6733_, v_b_6734_);
return v___x_6735_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b1_6736_, lean_object* v_as_6737_, lean_object* v_i_6738_, lean_object* v_stop_6739_, lean_object* v_b_6740_){
_start:
{
size_t v_i_boxed_6741_; size_t v_stop_boxed_6742_; lean_object* v_res_6743_; 
v_i_boxed_6741_ = lean_unbox_usize(v_i_6738_);
lean_dec(v_i_6738_);
v_stop_boxed_6742_ = lean_unbox_usize(v_stop_6739_);
lean_dec(v_stop_6739_);
v_res_6743_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_combineGet___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__2_spec__5(v_00_u03b1_6736_, v_as_6737_, v_i_boxed_6741_, v_stop_boxed_6742_, v_b_6740_);
lean_dec_ref(v_as_6737_);
return v_res_6743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg(lean_object* v___y_6744_){
_start:
{
lean_object* v___x_6746_; lean_object* v_ngen_6747_; lean_object* v_namePrefix_6748_; lean_object* v_idx_6749_; lean_object* v___x_6751_; uint8_t v_isShared_6752_; uint8_t v_isSharedCheck_6780_; 
v___x_6746_ = lean_st_ref_get(v___y_6744_);
v_ngen_6747_ = lean_ctor_get(v___x_6746_, 2);
lean_inc_ref(v_ngen_6747_);
lean_dec(v___x_6746_);
v_namePrefix_6748_ = lean_ctor_get(v_ngen_6747_, 0);
v_idx_6749_ = lean_ctor_get(v_ngen_6747_, 1);
v_isSharedCheck_6780_ = !lean_is_exclusive(v_ngen_6747_);
if (v_isSharedCheck_6780_ == 0)
{
v___x_6751_ = v_ngen_6747_;
v_isShared_6752_ = v_isSharedCheck_6780_;
goto v_resetjp_6750_;
}
else
{
lean_inc(v_idx_6749_);
lean_inc(v_namePrefix_6748_);
lean_dec(v_ngen_6747_);
v___x_6751_ = lean_box(0);
v_isShared_6752_ = v_isSharedCheck_6780_;
goto v_resetjp_6750_;
}
v_resetjp_6750_:
{
lean_object* v___x_6753_; lean_object* v___x_6754_; lean_object* v___x_6756_; 
lean_inc(v_idx_6749_);
lean_inc(v_namePrefix_6748_);
v___x_6753_ = l_Lean_Name_num___override(v_namePrefix_6748_, v_idx_6749_);
v___x_6754_ = lean_unsigned_to_nat(1u);
if (v_isShared_6752_ == 0)
{
lean_ctor_set(v___x_6751_, 1, v___x_6754_);
lean_ctor_set(v___x_6751_, 0, v___x_6753_);
v___x_6756_ = v___x_6751_;
goto v_reusejp_6755_;
}
else
{
lean_object* v_reuseFailAlloc_6779_; 
v_reuseFailAlloc_6779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6779_, 0, v___x_6753_);
lean_ctor_set(v_reuseFailAlloc_6779_, 1, v___x_6754_);
v___x_6756_ = v_reuseFailAlloc_6779_;
goto v_reusejp_6755_;
}
v_reusejp_6755_:
{
lean_object* v___x_6757_; lean_object* v___x_6758_; lean_object* v___x_6759_; lean_object* v_env_6760_; lean_object* v_nextMacroScope_6761_; lean_object* v_auxDeclNGen_6762_; lean_object* v_traceState_6763_; lean_object* v_cache_6764_; lean_object* v_recordedDeps_6765_; lean_object* v_messages_6766_; lean_object* v_infoState_6767_; lean_object* v_snapshotTasks_6768_; lean_object* v___x_6770_; uint8_t v_isShared_6771_; uint8_t v_isSharedCheck_6777_; 
v___x_6757_ = lean_nat_add(v_idx_6749_, v___x_6754_);
lean_dec(v_idx_6749_);
v___x_6758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6758_, 0, v_namePrefix_6748_);
lean_ctor_set(v___x_6758_, 1, v___x_6757_);
v___x_6759_ = lean_st_ref_take(v___y_6744_);
v_env_6760_ = lean_ctor_get(v___x_6759_, 0);
v_nextMacroScope_6761_ = lean_ctor_get(v___x_6759_, 1);
v_auxDeclNGen_6762_ = lean_ctor_get(v___x_6759_, 3);
v_traceState_6763_ = lean_ctor_get(v___x_6759_, 4);
v_cache_6764_ = lean_ctor_get(v___x_6759_, 5);
v_recordedDeps_6765_ = lean_ctor_get(v___x_6759_, 6);
v_messages_6766_ = lean_ctor_get(v___x_6759_, 7);
v_infoState_6767_ = lean_ctor_get(v___x_6759_, 8);
v_snapshotTasks_6768_ = lean_ctor_get(v___x_6759_, 9);
v_isSharedCheck_6777_ = !lean_is_exclusive(v___x_6759_);
if (v_isSharedCheck_6777_ == 0)
{
lean_object* v_unused_6778_; 
v_unused_6778_ = lean_ctor_get(v___x_6759_, 2);
lean_dec(v_unused_6778_);
v___x_6770_ = v___x_6759_;
v_isShared_6771_ = v_isSharedCheck_6777_;
goto v_resetjp_6769_;
}
else
{
lean_inc(v_snapshotTasks_6768_);
lean_inc(v_infoState_6767_);
lean_inc(v_messages_6766_);
lean_inc(v_recordedDeps_6765_);
lean_inc(v_cache_6764_);
lean_inc(v_traceState_6763_);
lean_inc(v_auxDeclNGen_6762_);
lean_inc(v_nextMacroScope_6761_);
lean_inc(v_env_6760_);
lean_dec(v___x_6759_);
v___x_6770_ = lean_box(0);
v_isShared_6771_ = v_isSharedCheck_6777_;
goto v_resetjp_6769_;
}
v_resetjp_6769_:
{
lean_object* v___x_6773_; 
if (v_isShared_6771_ == 0)
{
lean_ctor_set(v___x_6770_, 2, v___x_6758_);
v___x_6773_ = v___x_6770_;
goto v_reusejp_6772_;
}
else
{
lean_object* v_reuseFailAlloc_6776_; 
v_reuseFailAlloc_6776_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6776_, 0, v_env_6760_);
lean_ctor_set(v_reuseFailAlloc_6776_, 1, v_nextMacroScope_6761_);
lean_ctor_set(v_reuseFailAlloc_6776_, 2, v___x_6758_);
lean_ctor_set(v_reuseFailAlloc_6776_, 3, v_auxDeclNGen_6762_);
lean_ctor_set(v_reuseFailAlloc_6776_, 4, v_traceState_6763_);
lean_ctor_set(v_reuseFailAlloc_6776_, 5, v_cache_6764_);
lean_ctor_set(v_reuseFailAlloc_6776_, 6, v_recordedDeps_6765_);
lean_ctor_set(v_reuseFailAlloc_6776_, 7, v_messages_6766_);
lean_ctor_set(v_reuseFailAlloc_6776_, 8, v_infoState_6767_);
lean_ctor_set(v_reuseFailAlloc_6776_, 9, v_snapshotTasks_6768_);
v___x_6773_ = v_reuseFailAlloc_6776_;
goto v_reusejp_6772_;
}
v_reusejp_6772_:
{
lean_object* v___x_6774_; lean_object* v___x_6775_; 
v___x_6774_ = lean_st_ref_put(v___y_6744_, v___x_6773_);
v___x_6775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6775_, 0, v___x_6756_);
return v___x_6775_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg___boxed(lean_object* v___y_6781_, lean_object* v___y_6782_){
_start:
{
lean_object* v_res_6783_; 
v_res_6783_ = l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg(v___y_6781_);
lean_dec(v___y_6781_);
return v_res_6783_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1(lean_object* v___y_6784_, lean_object* v___y_6785_){
_start:
{
lean_object* v___x_6787_; 
v___x_6787_ = l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg(v___y_6785_);
return v___x_6787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___boxed(lean_object* v___y_6788_, lean_object* v___y_6789_, lean_object* v___y_6790_){
_start:
{
lean_object* v_res_6791_; 
v_res_6791_ = l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1(v___y_6788_, v___y_6789_);
lean_dec(v___y_6789_);
lean_dec_ref(v___y_6788_);
return v_res_6791_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__0(void){
_start:
{
lean_object* v___x_6792_; lean_object* v___x_6793_; lean_object* v___x_6794_; 
v___x_6792_ = lean_unsigned_to_nat(32u);
v___x_6793_ = lean_mk_empty_array_with_capacity(v___x_6792_);
v___x_6794_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6794_, 0, v___x_6793_);
return v___x_6794_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__1(void){
_start:
{
size_t v___x_6795_; lean_object* v___x_6796_; lean_object* v___x_6797_; lean_object* v___x_6798_; lean_object* v___x_6799_; lean_object* v___x_6800_; 
v___x_6795_ = ((size_t)5ULL);
v___x_6796_ = lean_unsigned_to_nat(0u);
v___x_6797_ = lean_unsigned_to_nat(32u);
v___x_6798_ = lean_mk_empty_array_with_capacity(v___x_6797_);
v___x_6799_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__0);
v___x_6800_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_6800_, 0, v___x_6799_);
lean_ctor_set(v___x_6800_, 1, v___x_6798_);
lean_ctor_set(v___x_6800_, 2, v___x_6796_);
lean_ctor_set(v___x_6800_, 3, v___x_6796_);
lean_ctor_set_usize(v___x_6800_, 4, v___x_6795_);
return v___x_6800_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__2(void){
_start:
{
lean_object* v___x_6801_; lean_object* v___x_6802_; lean_object* v___x_6803_; lean_object* v___x_6804_; 
v___x_6801_ = lean_box(1);
v___x_6802_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__1);
v___x_6803_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__0);
v___x_6804_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6804_, 0, v___x_6803_);
lean_ctor_set(v___x_6804_, 1, v___x_6802_);
lean_ctor_set(v___x_6804_, 2, v___x_6801_);
return v___x_6804_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object* v_msgData_6805_, lean_object* v___y_6806_, lean_object* v___y_6807_){
_start:
{
lean_object* v___x_6809_; lean_object* v_toCold_6810_; lean_object* v_env_6811_; lean_object* v_options_6812_; uint8_t v___x_6813_; lean_object* v_env_6814_; lean_object* v___x_6815_; lean_object* v___x_6816_; lean_object* v___x_6817_; lean_object* v___x_6818_; lean_object* v___x_6819_; 
v___x_6809_ = lean_st_ref_get(v___y_6807_);
v_toCold_6810_ = lean_ctor_get(v___y_6806_, 0);
v_env_6811_ = lean_ctor_get(v___x_6809_, 0);
lean_inc_ref(v_env_6811_);
lean_dec(v___x_6809_);
v_options_6812_ = lean_ctor_get(v_toCold_6810_, 2);
v___x_6813_ = 0;
v_env_6814_ = l_Lean_Environment_setRecordingDeps(v_env_6811_, v___x_6813_);
v___x_6815_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_addConstImportData___redArg___closed__1);
v___x_6816_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___closed__2);
lean_inc_ref(v_options_6812_);
v___x_6817_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_6817_, 0, v_env_6814_);
lean_ctor_set(v___x_6817_, 1, v___x_6815_);
lean_ctor_set(v___x_6817_, 2, v___x_6816_);
lean_ctor_set(v___x_6817_, 3, v_options_6812_);
v___x_6818_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_6818_, 0, v___x_6817_);
lean_ctor_set(v___x_6818_, 1, v_msgData_6805_);
v___x_6819_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6819_, 0, v___x_6818_);
return v___x_6819_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5___boxed(lean_object* v_msgData_6820_, lean_object* v___y_6821_, lean_object* v___y_6822_, lean_object* v___y_6823_){
_start:
{
lean_object* v_res_6824_; 
v_res_6824_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5(v_msgData_6820_, v___y_6821_, v___y_6822_);
lean_dec(v___y_6822_);
lean_dec_ref(v___y_6821_);
return v_res_6824_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4(lean_object* v_ref_6825_, lean_object* v_msgData_6826_, uint8_t v_severity_6827_, uint8_t v_isSilent_6828_, lean_object* v___y_6829_, lean_object* v___y_6830_){
_start:
{
lean_object* v___y_6833_; uint8_t v___y_6834_; lean_object* v___y_6835_; lean_object* v___y_6836_; lean_object* v___y_6837_; uint8_t v___y_6838_; lean_object* v___y_6839_; lean_object* v_toCold_6840_; lean_object* v___y_6841_; lean_object* v___y_6870_; lean_object* v___y_6871_; uint8_t v___y_6872_; uint8_t v___y_6873_; lean_object* v___y_6874_; lean_object* v___y_6875_; uint8_t v___y_6876_; lean_object* v___y_6877_; lean_object* v___y_6897_; uint8_t v___y_6898_; lean_object* v___y_6899_; uint8_t v___y_6900_; lean_object* v___y_6901_; uint8_t v___y_6902_; lean_object* v___y_6903_; uint8_t v___y_6907_; uint8_t v___y_6908_; uint8_t v___x_6918_; uint8_t v___y_6920_; uint8_t v___x_6926_; 
v___x_6918_ = 2;
v___x_6926_ = l_Lean_instBEqMessageSeverity_beq(v_severity_6827_, v___x_6918_);
if (v___x_6926_ == 0)
{
v___y_6920_ = v___x_6926_;
goto v___jp_6919_;
}
else
{
uint8_t v___x_6927_; 
lean_inc_ref(v_msgData_6826_);
v___x_6927_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_6826_);
if (v___x_6927_ == 0)
{
v___y_6920_ = v___x_6927_;
goto v___jp_6919_;
}
else
{
lean_object* v___x_6928_; lean_object* v___x_6929_; 
lean_dec_ref(v_msgData_6826_);
v___x_6928_ = lean_box(0);
v___x_6929_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6929_, 0, v___x_6928_);
return v___x_6929_;
}
}
v___jp_6832_:
{
lean_object* v_currNamespace_6842_; lean_object* v_openDecls_6843_; lean_object* v___x_6844_; lean_object* v___x_6845_; lean_object* v___x_6846_; lean_object* v___x_6847_; lean_object* v_env_6848_; lean_object* v_nextMacroScope_6849_; lean_object* v_ngen_6850_; lean_object* v_auxDeclNGen_6851_; lean_object* v_traceState_6852_; lean_object* v_cache_6853_; lean_object* v_recordedDeps_6854_; lean_object* v_messages_6855_; lean_object* v_infoState_6856_; lean_object* v_snapshotTasks_6857_; lean_object* v___x_6859_; uint8_t v_isShared_6860_; uint8_t v_isSharedCheck_6868_; 
v_currNamespace_6842_ = lean_ctor_get(v_toCold_6840_, 4);
v_openDecls_6843_ = lean_ctor_get(v_toCold_6840_, 5);
lean_inc(v_openDecls_6843_);
lean_inc(v_currNamespace_6842_);
v___x_6844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6844_, 0, v_currNamespace_6842_);
lean_ctor_set(v___x_6844_, 1, v_openDecls_6843_);
v___x_6845_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_6845_, 0, v___x_6844_);
lean_ctor_set(v___x_6845_, 1, v___y_6836_);
lean_inc_ref(v___y_6833_);
lean_inc_ref(v___y_6835_);
v___x_6846_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_6846_, 0, v___y_6835_);
lean_ctor_set(v___x_6846_, 1, v___y_6839_);
lean_ctor_set(v___x_6846_, 2, v___y_6837_);
lean_ctor_set(v___x_6846_, 3, v___y_6833_);
lean_ctor_set(v___x_6846_, 4, v___x_6845_);
lean_ctor_set_uint8(v___x_6846_, sizeof(void*)*5, v___y_6838_);
lean_ctor_set_uint8(v___x_6846_, sizeof(void*)*5 + 1, v___y_6834_);
lean_ctor_set_uint8(v___x_6846_, sizeof(void*)*5 + 2, v_isSilent_6828_);
v___x_6847_ = lean_st_ref_take(v___y_6841_);
v_env_6848_ = lean_ctor_get(v___x_6847_, 0);
v_nextMacroScope_6849_ = lean_ctor_get(v___x_6847_, 1);
v_ngen_6850_ = lean_ctor_get(v___x_6847_, 2);
v_auxDeclNGen_6851_ = lean_ctor_get(v___x_6847_, 3);
v_traceState_6852_ = lean_ctor_get(v___x_6847_, 4);
v_cache_6853_ = lean_ctor_get(v___x_6847_, 5);
v_recordedDeps_6854_ = lean_ctor_get(v___x_6847_, 6);
v_messages_6855_ = lean_ctor_get(v___x_6847_, 7);
v_infoState_6856_ = lean_ctor_get(v___x_6847_, 8);
v_snapshotTasks_6857_ = lean_ctor_get(v___x_6847_, 9);
v_isSharedCheck_6868_ = !lean_is_exclusive(v___x_6847_);
if (v_isSharedCheck_6868_ == 0)
{
v___x_6859_ = v___x_6847_;
v_isShared_6860_ = v_isSharedCheck_6868_;
goto v_resetjp_6858_;
}
else
{
lean_inc(v_snapshotTasks_6857_);
lean_inc(v_infoState_6856_);
lean_inc(v_messages_6855_);
lean_inc(v_recordedDeps_6854_);
lean_inc(v_cache_6853_);
lean_inc(v_traceState_6852_);
lean_inc(v_auxDeclNGen_6851_);
lean_inc(v_ngen_6850_);
lean_inc(v_nextMacroScope_6849_);
lean_inc(v_env_6848_);
lean_dec(v___x_6847_);
v___x_6859_ = lean_box(0);
v_isShared_6860_ = v_isSharedCheck_6868_;
goto v_resetjp_6858_;
}
v_resetjp_6858_:
{
lean_object* v___x_6861_; lean_object* v___x_6862_; lean_object* v___x_6864_; 
v___x_6861_ = lean_box(0);
v___x_6862_ = l_Lean_MessageLog_add(v___x_6846_, v_messages_6855_);
if (v_isShared_6860_ == 0)
{
lean_ctor_set(v___x_6859_, 7, v___x_6862_);
v___x_6864_ = v___x_6859_;
goto v_reusejp_6863_;
}
else
{
lean_object* v_reuseFailAlloc_6867_; 
v_reuseFailAlloc_6867_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_6867_, 0, v_env_6848_);
lean_ctor_set(v_reuseFailAlloc_6867_, 1, v_nextMacroScope_6849_);
lean_ctor_set(v_reuseFailAlloc_6867_, 2, v_ngen_6850_);
lean_ctor_set(v_reuseFailAlloc_6867_, 3, v_auxDeclNGen_6851_);
lean_ctor_set(v_reuseFailAlloc_6867_, 4, v_traceState_6852_);
lean_ctor_set(v_reuseFailAlloc_6867_, 5, v_cache_6853_);
lean_ctor_set(v_reuseFailAlloc_6867_, 6, v_recordedDeps_6854_);
lean_ctor_set(v_reuseFailAlloc_6867_, 7, v___x_6862_);
lean_ctor_set(v_reuseFailAlloc_6867_, 8, v_infoState_6856_);
lean_ctor_set(v_reuseFailAlloc_6867_, 9, v_snapshotTasks_6857_);
v___x_6864_ = v_reuseFailAlloc_6867_;
goto v_reusejp_6863_;
}
v_reusejp_6863_:
{
lean_object* v___x_6865_; lean_object* v___x_6866_; 
v___x_6865_ = lean_st_ref_put(v___y_6841_, v___x_6864_);
v___x_6866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6866_, 0, v___x_6861_);
return v___x_6866_;
}
}
}
v___jp_6869_:
{
lean_object* v_fileName_6878_; lean_object* v_fileMap_6879_; lean_object* v___x_6880_; lean_object* v___x_6881_; lean_object* v_a_6882_; lean_object* v___x_6884_; uint8_t v_isShared_6885_; uint8_t v_isSharedCheck_6895_; 
v_fileName_6878_ = lean_ctor_get(v___y_6875_, 0);
v_fileMap_6879_ = lean_ctor_get(v___y_6875_, 1);
v___x_6880_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_6826_);
v___x_6881_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4_spec__5(v___x_6880_, v___y_6829_, v___y_6830_);
v_a_6882_ = lean_ctor_get(v___x_6881_, 0);
v_isSharedCheck_6895_ = !lean_is_exclusive(v___x_6881_);
if (v_isSharedCheck_6895_ == 0)
{
v___x_6884_ = v___x_6881_;
v_isShared_6885_ = v_isSharedCheck_6895_;
goto v_resetjp_6883_;
}
else
{
lean_inc(v_a_6882_);
lean_dec(v___x_6881_);
v___x_6884_ = lean_box(0);
v_isShared_6885_ = v_isSharedCheck_6895_;
goto v_resetjp_6883_;
}
v_resetjp_6883_:
{
lean_object* v___x_6886_; lean_object* v___x_6887_; lean_object* v___x_6888_; lean_object* v___x_6889_; 
lean_inc_ref_n(v_fileMap_6879_, 2);
v___x_6886_ = l_Lean_FileMap_toPosition(v_fileMap_6879_, v___y_6874_);
lean_dec(v___y_6874_);
v___x_6887_ = l_Lean_FileMap_toPosition(v_fileMap_6879_, v___y_6877_);
lean_dec(v___y_6877_);
v___x_6888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6888_, 0, v___x_6887_);
v___x_6889_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___closed__0));
if (v___y_6873_ == 0)
{
lean_del_object(v___x_6884_);
lean_dec_ref(v___y_6870_);
v___y_6833_ = v___x_6889_;
v___y_6834_ = v___y_6872_;
v___y_6835_ = v_fileName_6878_;
v___y_6836_ = v_a_6882_;
v___y_6837_ = v___x_6888_;
v___y_6838_ = v___y_6876_;
v___y_6839_ = v___x_6886_;
v_toCold_6840_ = v___y_6871_;
v___y_6841_ = v___y_6830_;
goto v___jp_6832_;
}
else
{
uint8_t v___x_6890_; 
lean_inc(v_a_6882_);
v___x_6890_ = l_Lean_MessageData_hasTag(v___y_6870_, v_a_6882_);
if (v___x_6890_ == 0)
{
lean_object* v___x_6891_; lean_object* v___x_6893_; 
lean_dec_ref_known(v___x_6888_, 1);
lean_dec_ref(v___x_6886_);
lean_dec(v_a_6882_);
v___x_6891_ = lean_box(0);
if (v_isShared_6885_ == 0)
{
lean_ctor_set(v___x_6884_, 0, v___x_6891_);
v___x_6893_ = v___x_6884_;
goto v_reusejp_6892_;
}
else
{
lean_object* v_reuseFailAlloc_6894_; 
v_reuseFailAlloc_6894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6894_, 0, v___x_6891_);
v___x_6893_ = v_reuseFailAlloc_6894_;
goto v_reusejp_6892_;
}
v_reusejp_6892_:
{
return v___x_6893_;
}
}
else
{
lean_del_object(v___x_6884_);
v___y_6833_ = v___x_6889_;
v___y_6834_ = v___y_6872_;
v___y_6835_ = v_fileName_6878_;
v___y_6836_ = v_a_6882_;
v___y_6837_ = v___x_6888_;
v___y_6838_ = v___y_6876_;
v___y_6839_ = v___x_6886_;
v_toCold_6840_ = v___y_6871_;
v___y_6841_ = v___y_6830_;
goto v___jp_6832_;
}
}
}
}
v___jp_6896_:
{
lean_object* v___x_6904_; 
v___x_6904_ = l_Lean_Syntax_getTailPos_x3f(v___y_6901_, v___y_6902_);
lean_dec(v___y_6901_);
if (!lean_is_scalar(v___x_6904_))
{
lean_object* v_val_6905_; 
v_val_6905_ = lean_ctor_get(v___x_6904_, 0);
lean_inc(v_val_6905_);
lean_dec_ref_known(v___x_6904_, 1);
v___y_6870_ = v___y_6897_;
v___y_6871_ = v___y_6899_;
v___y_6872_ = v___y_6900_;
v___y_6873_ = v___y_6898_;
v___y_6874_ = v___y_6903_;
v___y_6875_ = v___y_6899_;
v___y_6876_ = v___y_6902_;
v___y_6877_ = v_val_6905_;
goto v___jp_6869_;
}
else
{
lean_inc(v___y_6903_);
v___y_6870_ = v___y_6897_;
v___y_6871_ = v___y_6899_;
v___y_6872_ = v___y_6900_;
v___y_6873_ = v___y_6898_;
v___y_6874_ = v___y_6903_;
v___y_6875_ = v___y_6899_;
v___y_6876_ = v___y_6902_;
v___y_6877_ = v___y_6903_;
goto v___jp_6869_;
}
}
v___jp_6906_:
{
lean_object* v_toCold_6909_; lean_object* v_ref_6910_; uint8_t v_suppressElabErrors_6911_; lean_object* v___x_6912_; lean_object* v___f_6913_; lean_object* v_ref_6914_; lean_object* v___x_6915_; 
v_toCold_6909_ = lean_ctor_get(v___y_6829_, 0);
v_ref_6910_ = lean_ctor_get(v___y_6829_, 2);
v_suppressElabErrors_6911_ = lean_ctor_get_uint8(v___y_6829_, sizeof(void*)*3 + 2);
v___x_6912_ = lean_box(v_suppressElabErrors_6911_);
v___f_6913_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7___lam__0___boxed), 2, 1);
lean_closure_set(v___f_6913_, 0, v___x_6912_);
v_ref_6914_ = l_Lean_replaceRef(v_ref_6825_, v_ref_6910_);
v___x_6915_ = l_Lean_Syntax_getPos_x3f(v_ref_6914_, v___y_6907_);
if (!lean_is_scalar(v___x_6915_))
{
lean_object* v_val_6917_; 
v_val_6917_ = lean_ctor_get(v___x_6915_, 0);
lean_inc(v_val_6917_);
lean_dec_ref_known(v___x_6915_, 1);
v___y_6897_ = v___f_6913_;
v___y_6898_ = v_suppressElabErrors_6911_;
v___y_6899_ = v_toCold_6909_;
v___y_6900_ = v___y_6908_;
v___y_6901_ = v_ref_6914_;
v___y_6902_ = v___y_6907_;
v___y_6903_ = v_val_6917_;
goto v___jp_6896_;
}
else
{
lean_object* v___x_6916_; 
v___x_6916_ = lean_unsigned_to_nat(0u);
v___y_6897_ = v___f_6913_;
v___y_6898_ = v_suppressElabErrors_6911_;
v___y_6899_ = v_toCold_6909_;
v___y_6900_ = v___y_6908_;
v___y_6901_ = v_ref_6914_;
v___y_6902_ = v___y_6907_;
v___y_6903_ = v___x_6916_;
goto v___jp_6896_;
}
}
v___jp_6919_:
{
uint8_t v___x_6921_; uint8_t v___x_6922_; 
v___x_6921_ = 1;
v___x_6922_ = l_Lean_instBEqMessageSeverity_beq(v_severity_6827_, v___x_6921_);
if (v___x_6922_ == 0)
{
v___y_6907_ = v___y_6920_;
v___y_6908_ = v_severity_6827_;
goto v___jp_6906_;
}
else
{
lean_object* v___x_6923_; lean_object* v___x_6924_; uint8_t v___x_6925_; 
v___x_6923_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_6829_);
v___x_6924_ = l_Lean_warningAsError;
v___x_6925_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createImportedDiscrTree___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__0_spec__0_spec__2_spec__3_spec__7_spec__9(v___x_6923_, v___x_6924_);
lean_dec_ref(v___x_6923_);
if (v___x_6925_ == 0)
{
v___y_6907_ = v___y_6920_;
v___y_6908_ = v_severity_6827_;
goto v___jp_6906_;
}
else
{
v___y_6907_ = v___y_6920_;
v___y_6908_ = v___x_6918_;
goto v___jp_6906_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_ref_6930_, lean_object* v_msgData_6931_, lean_object* v_severity_6932_, lean_object* v_isSilent_6933_, lean_object* v___y_6934_, lean_object* v___y_6935_, lean_object* v___y_6936_){
_start:
{
uint8_t v_severity_boxed_6937_; uint8_t v_isSilent_boxed_6938_; lean_object* v_res_6939_; 
v_severity_boxed_6937_ = lean_unbox(v_severity_6932_);
v_isSilent_boxed_6938_ = lean_unbox(v_isSilent_6933_);
v_res_6939_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4(v_ref_6930_, v_msgData_6931_, v_severity_boxed_6937_, v_isSilent_boxed_6938_, v___y_6934_, v___y_6935_);
lean_dec(v___y_6935_);
lean_dec_ref(v___y_6934_);
lean_dec(v_ref_6930_);
return v_res_6939_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2(lean_object* v_msgData_6940_, uint8_t v_severity_6941_, uint8_t v_isSilent_6942_, lean_object* v___y_6943_, lean_object* v___y_6944_){
_start:
{
lean_object* v_ref_6946_; lean_object* v___x_6947_; 
v_ref_6946_ = lean_ctor_get(v___y_6943_, 2);
v___x_6947_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2_spec__4(v_ref_6946_, v_msgData_6940_, v_severity_6941_, v_isSilent_6942_, v___y_6943_, v___y_6944_);
return v___x_6947_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2___boxed(lean_object* v_msgData_6948_, lean_object* v_severity_6949_, lean_object* v_isSilent_6950_, lean_object* v___y_6951_, lean_object* v___y_6952_, lean_object* v___y_6953_){
_start:
{
uint8_t v_severity_boxed_6954_; uint8_t v_isSilent_boxed_6955_; lean_object* v_res_6956_; 
v_severity_boxed_6954_ = lean_unbox(v_severity_6949_);
v_isSilent_boxed_6955_ = lean_unbox(v_isSilent_6950_);
v_res_6956_ = l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2(v_msgData_6948_, v_severity_boxed_6954_, v_isSilent_boxed_6955_, v___y_6951_, v___y_6952_);
lean_dec(v___y_6952_);
lean_dec_ref(v___y_6951_);
return v_res_6956_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0(lean_object* v_msgData_6957_, lean_object* v___y_6958_, lean_object* v___y_6959_){
_start:
{
uint8_t v___x_6961_; uint8_t v___x_6962_; lean_object* v___x_6963_; 
v___x_6961_ = 2;
v___x_6962_ = 0;
v___x_6963_ = l_Lean_log___at___00Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0_spec__2(v_msgData_6957_, v___x_6961_, v___x_6962_, v___y_6958_, v___y_6959_);
return v___x_6963_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0___boxed(lean_object* v_msgData_6964_, lean_object* v___y_6965_, lean_object* v___y_6966_, lean_object* v___y_6967_){
_start:
{
lean_object* v_res_6968_; 
v_res_6968_ = l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0(v_msgData_6964_, v___y_6965_, v___y_6966_);
lean_dec(v___y_6966_);
lean_dec_ref(v___y_6965_);
return v_res_6968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0(lean_object* v_f_6969_, lean_object* v___y_6970_, lean_object* v___y_6971_){
_start:
{
lean_object* v_module_6973_; lean_object* v_const_6974_; lean_object* v_exception_6975_; lean_object* v___x_6976_; lean_object* v___x_6977_; lean_object* v___x_6978_; lean_object* v___x_6979_; lean_object* v___x_6980_; lean_object* v___x_6981_; lean_object* v___x_6982_; lean_object* v___x_6983_; lean_object* v___x_6984_; lean_object* v___x_6985_; lean_object* v___x_6986_; lean_object* v___x_6987_; 
v_module_6973_ = lean_ctor_get(v_f_6969_, 0);
lean_inc(v_module_6973_);
v_const_6974_ = lean_ctor_get(v_f_6969_, 1);
lean_inc(v_const_6974_);
v_exception_6975_ = lean_ctor_get(v_f_6969_, 2);
lean_inc_ref(v_exception_6975_);
lean_dec_ref(v_f_6969_);
v___x_6976_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__1);
v___x_6977_ = l_Lean_MessageData_ofName(v_const_6974_);
v___x_6978_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6978_, 0, v___x_6976_);
lean_ctor_set(v___x_6978_, 1, v___x_6977_);
v___x_6979_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__3);
v___x_6980_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6980_, 0, v___x_6978_);
lean_ctor_set(v___x_6980_, 1, v___x_6979_);
v___x_6981_ = l_Lean_MessageData_ofName(v_module_6973_);
v___x_6982_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6982_, 0, v___x_6980_);
lean_ctor_set(v___x_6982_, 1, v___x_6981_);
v___x_6983_ = lean_obj_once(&l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5, &l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5_once, _init_l_Lean_Meta_LazyDiscrTree_logImportFailure___redArg___closed__5);
v___x_6984_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6984_, 0, v___x_6982_);
lean_ctor_set(v___x_6984_, 1, v___x_6983_);
v___x_6985_ = l_Lean_Exception_toMessageData(v_exception_6975_);
lean_dec_ref(v_exception_6975_);
v___x_6986_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6986_, 0, v___x_6984_);
lean_ctor_set(v___x_6986_, 1, v___x_6985_);
v___x_6987_ = l_Lean_logError___at___00Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0_spec__0(v___x_6986_, v___y_6970_, v___y_6971_);
return v___x_6987_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0___boxed(lean_object* v_f_6988_, lean_object* v___y_6989_, lean_object* v___y_6990_, lean_object* v___y_6991_){
_start:
{
lean_object* v_res_6992_; 
v_res_6992_ = l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0(v_f_6988_, v___y_6989_, v___y_6990_);
lean_dec(v___y_6990_);
lean_dec_ref(v___y_6989_);
return v_res_6992_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__2(lean_object* v_as_6993_, size_t v_i_6994_, size_t v_stop_6995_, lean_object* v_b_6996_, lean_object* v___y_6997_, lean_object* v___y_6998_){
_start:
{
uint8_t v___x_7000_; 
v___x_7000_ = lean_usize_dec_eq(v_i_6994_, v_stop_6995_);
if (v___x_7000_ == 0)
{
lean_object* v___x_7001_; lean_object* v___x_7002_; 
v___x_7001_ = lean_array_uget_borrowed(v_as_6993_, v_i_6994_);
lean_inc(v___x_7001_);
v___x_7002_ = l_Lean_Meta_LazyDiscrTree_logImportFailure___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__0(v___x_7001_, v___y_6997_, v___y_6998_);
if (lean_ptr_tag(v___x_7002_) == 0)
{
lean_object* v_a_7003_; size_t v___x_7004_; size_t v___x_7005_; 
v_a_7003_ = lean_ctor_get(v___x_7002_, 0);
lean_inc(v_a_7003_);
lean_dec_ref_known(v___x_7002_, 1);
v___x_7004_ = ((size_t)1ULL);
v___x_7005_ = lean_usize_add(v_i_6994_, v___x_7004_);
v_i_6994_ = v___x_7005_;
v_b_6996_ = v_a_7003_;
goto _start;
}
else
{
return v___x_7002_;
}
}
else
{
lean_object* v___x_7007_; 
v___x_7007_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_7007_, 0, v_b_6996_);
return v___x_7007_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__2___boxed(lean_object* v_as_7008_, lean_object* v_i_7009_, lean_object* v_stop_7010_, lean_object* v_b_7011_, lean_object* v___y_7012_, lean_object* v___y_7013_, lean_object* v___y_7014_){
_start:
{
size_t v_i_boxed_7015_; size_t v_stop_boxed_7016_; lean_object* v_res_7017_; 
v_i_boxed_7015_ = lean_unbox_usize(v_i_7009_);
lean_dec(v_i_7009_);
v_stop_boxed_7016_ = lean_unbox_usize(v_stop_7010_);
lean_dec(v_stop_7010_);
v_res_7017_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__2(v_as_7008_, v_i_boxed_7015_, v_stop_boxed_7016_, v_b_7011_, v___y_7012_, v___y_7013_);
lean_dec(v___y_7013_);
lean_dec_ref(v___y_7012_);
lean_dec_ref(v_as_7008_);
return v_res_7017_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg(lean_object* v_entriesForConst_7018_, lean_object* v_a_7019_, lean_object* v_a_7020_){
_start:
{
lean_object* v___x_7022_; lean_object* v_env_7023_; lean_object* v___x_7024_; lean_object* v_a_7025_; lean_object* v___x_7027_; uint8_t v_isShared_7028_; uint8_t v_isSharedCheck_7052_; 
v___x_7022_ = lean_st_ref_get(v_a_7020_);
v_env_7023_ = lean_ctor_get(v___x_7022_, 0);
lean_inc_ref(v_env_7023_);
lean_dec(v___x_7022_);
v___x_7024_ = l_Lean_Meta_LazyDiscrTree_getChildNgen___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__1___redArg(v_a_7020_);
v_a_7025_ = lean_ctor_get(v___x_7024_, 0);
v_isSharedCheck_7052_ = !lean_is_exclusive(v___x_7024_);
if (v_isSharedCheck_7052_ == 0)
{
v___x_7027_ = v___x_7024_;
v_isShared_7028_ = v_isSharedCheck_7052_;
goto v_resetjp_7026_;
}
else
{
lean_inc(v_a_7025_);
lean_dec(v___x_7024_);
v___x_7027_ = lean_box(0);
v_isShared_7028_ = v_isSharedCheck_7052_;
goto v_resetjp_7026_;
}
v_resetjp_7026_:
{
lean_object* v___x_7029_; lean_object* v___x_7030_; lean_object* v___x_7036_; lean_object* v___x_7037_; lean_object* v___x_7038_; uint8_t v___x_7039_; 
v___x_7029_ = l_Lean_Meta_LazyDiscrTree_ImportData_new();
lean_inc_ref(v_a_7019_);
v___x_7030_ = l_Lean_Meta_LazyDiscrTree_createLocalPreDiscrTree___redArg(v_a_7019_, v_a_7025_, v_env_7023_, v___x_7029_, v_entriesForConst_7018_);
v___x_7036_ = lean_st_ref_get(v___x_7029_);
lean_dec(v___x_7029_);
v___x_7037_ = lean_unsigned_to_nat(0u);
v___x_7038_ = lean_array_get_size(v___x_7036_);
v___x_7039_ = lean_nat_dec_lt(v___x_7037_, v___x_7038_);
if (v___x_7039_ == 0)
{
lean_dec(v___x_7036_);
goto v___jp_7031_;
}
else
{
lean_object* v___x_7040_; size_t v___x_7041_; size_t v___x_7042_; lean_object* v___x_7043_; 
v___x_7040_ = lean_box(0);
v___x_7041_ = ((size_t)0ULL);
v___x_7042_ = lean_usize_of_nat(v___x_7038_);
v___x_7043_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_createModuleDiscrTree_spec__2(v___x_7036_, v___x_7041_, v___x_7042_, v___x_7040_, v_a_7019_, v_a_7020_);
lean_dec(v___x_7036_);
if (lean_ptr_tag(v___x_7043_) == 0)
{
lean_dec_ref_known(v___x_7043_, 1);
goto v___jp_7031_;
}
else
{
lean_object* v_a_7044_; lean_object* v___x_7046_; uint8_t v_isShared_7047_; uint8_t v_isSharedCheck_7051_; 
lean_dec_ref(v___x_7030_);
lean_del_object(v___x_7027_);
v_a_7044_ = lean_ctor_get(v___x_7043_, 0);
v_isSharedCheck_7051_ = !lean_is_exclusive(v___x_7043_);
if (v_isSharedCheck_7051_ == 0)
{
v___x_7046_ = v___x_7043_;
v_isShared_7047_ = v_isSharedCheck_7051_;
goto v_resetjp_7045_;
}
else
{
lean_inc(v_a_7044_);
lean_dec(v___x_7043_);
v___x_7046_ = lean_box(0);
v_isShared_7047_ = v_isSharedCheck_7051_;
goto v_resetjp_7045_;
}
v_resetjp_7045_:
{
lean_object* v___x_7049_; 
if (v_isShared_7047_ == 0)
{
v___x_7049_ = v___x_7046_;
goto v_reusejp_7048_;
}
else
{
lean_object* v_reuseFailAlloc_7050_; 
v_reuseFailAlloc_7050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7050_, 0, v_a_7044_);
v___x_7049_ = v_reuseFailAlloc_7050_;
goto v_reusejp_7048_;
}
v_reusejp_7048_:
{
return v___x_7049_;
}
}
}
}
v___jp_7031_:
{
lean_object* v___x_7032_; lean_object* v___x_7034_; 
v___x_7032_ = l_Lean_Meta_LazyDiscrTree_PreDiscrTree_toLazy___redArg(v___x_7030_);
if (v_isShared_7028_ == 0)
{
lean_ctor_set(v___x_7027_, 0, v___x_7032_);
v___x_7034_ = v___x_7027_;
goto v_reusejp_7033_;
}
else
{
lean_object* v_reuseFailAlloc_7035_; 
v_reuseFailAlloc_7035_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7035_, 0, v___x_7032_);
v___x_7034_ = v_reuseFailAlloc_7035_;
goto v_reusejp_7033_;
}
v_reusejp_7033_:
{
return v___x_7034_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg___boxed(lean_object* v_entriesForConst_7053_, lean_object* v_a_7054_, lean_object* v_a_7055_, lean_object* v_a_7056_){
_start:
{
lean_object* v_res_7057_; 
v_res_7057_ = l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg(v_entriesForConst_7053_, v_a_7054_, v_a_7055_);
lean_dec(v_a_7055_);
lean_dec_ref(v_a_7054_);
return v_res_7057_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree(lean_object* v_00_u03b1_7058_, lean_object* v_entriesForConst_7059_, lean_object* v_a_7060_, lean_object* v_a_7061_){
_start:
{
lean_object* v___x_7063_; 
v___x_7063_ = l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg(v_entriesForConst_7059_, v_a_7060_, v_a_7061_);
return v___x_7063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___boxed(lean_object* v_00_u03b1_7064_, lean_object* v_entriesForConst_7065_, lean_object* v_a_7066_, lean_object* v_a_7067_, lean_object* v_a_7068_){
_start:
{
lean_object* v_res_7069_; 
v_res_7069_ = l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree(v_00_u03b1_7064_, v_entriesForConst_7065_, v_a_7066_, v_a_7067_);
lean_dec(v_a_7067_);
lean_dec_ref(v_a_7066_);
return v_res_7069_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___lam__0(lean_object* v_entriesForConst_7070_, lean_object* v_droppedEntriesRef_7071_, lean_object* v_droppedKeys_7072_, lean_object* v___y_7073_, lean_object* v___y_7074_, lean_object* v___y_7075_, lean_object* v___y_7076_){
_start:
{
lean_object* v_t_7079_; lean_object* v___x_7082_; 
v___x_7082_ = l_Lean_Meta_LazyDiscrTree_createModuleDiscrTree___redArg(v_entriesForConst_7070_, v___y_7075_, v___y_7076_);
if (lean_ptr_tag(v___x_7082_) == 0)
{
if (lean_obj_tag(v_droppedEntriesRef_7071_) == 1)
{
lean_object* v_a_7083_; lean_object* v_val_7084_; lean_object* v___x_7086_; uint8_t v_isShared_7087_; uint8_t v_isSharedCheck_7110_; 
v_a_7083_ = lean_ctor_get(v___x_7082_, 0);
lean_inc(v_a_7083_);
lean_dec_ref_known(v___x_7082_, 1);
v_val_7084_ = lean_ctor_get(v_droppedEntriesRef_7071_, 0);
v_isSharedCheck_7110_ = !lean_is_exclusive(v_droppedEntriesRef_7071_);
if (v_isSharedCheck_7110_ == 0)
{
v___x_7086_ = v_droppedEntriesRef_7071_;
v_isShared_7087_ = v_isSharedCheck_7110_;
goto v_resetjp_7085_;
}
else
{
lean_inc(v_val_7084_);
lean_dec(v_droppedEntriesRef_7071_);
v___x_7086_ = lean_box(0);
v_isShared_7087_ = v_isSharedCheck_7110_;
goto v_resetjp_7085_;
}
v_resetjp_7085_:
{
lean_object* v___x_7088_; 
v___x_7088_ = l_Lean_Meta_LazyDiscrTree_extractKeys___redArg(v_a_7083_, v_droppedKeys_7072_, v___y_7073_, v___y_7074_, v___y_7075_, v___y_7076_);
lean_dec(v_droppedKeys_7072_);
if (lean_ptr_tag(v___x_7088_) == 0)
{
lean_object* v_a_7089_; lean_object* v_fst_7090_; lean_object* v_snd_7091_; lean_object* v___x_7092_; lean_object* v___y_7094_; 
v_a_7089_ = lean_ctor_get(v___x_7088_, 0);
lean_inc(v_a_7089_);
lean_dec_ref_known(v___x_7088_, 1);
v_fst_7090_ = lean_ctor_get(v_a_7089_, 0);
lean_inc(v_fst_7090_);
v_snd_7091_ = lean_ctor_get(v_a_7089_, 1);
lean_inc(v_snd_7091_);
lean_dec(v_a_7089_);
v___x_7092_ = lean_st_ref_get(v_val_7084_);
if (!lean_is_scalar(v___x_7092_))
{
lean_object* v_val_7101_; 
v_val_7101_ = lean_ctor_get(v___x_7092_, 0);
lean_inc(v_val_7101_);
lean_dec_ref_known(v___x_7092_, 1);
v___y_7094_ = v_val_7101_;
goto v___jp_7093_;
}
else
{
lean_object* v___x_7100_; 
v___x_7100_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_instEmptyCollectionTrie___redArg___closed__0));
v___y_7094_ = v___x_7100_;
goto v___jp_7093_;
}
v___jp_7093_:
{
lean_object* v___x_7095_; lean_object* v___x_7097_; 
v___x_7095_ = l_Array_append___redArg(v___y_7094_, v_fst_7090_);
lean_dec(v_fst_7090_);
if (v_isShared_7087_ == 0)
{
lean_ctor_set(v___x_7086_, 0, v___x_7095_);
v___x_7097_ = v___x_7086_;
goto v_reusejp_7096_;
}
else
{
lean_object* v_reuseFailAlloc_7099_; 
v_reuseFailAlloc_7099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7099_, 0, v___x_7095_);
v___x_7097_ = v_reuseFailAlloc_7099_;
goto v_reusejp_7096_;
}
v_reusejp_7096_:
{
lean_object* v___x_7098_; 
v___x_7098_ = lean_st_ref_swap(v_val_7084_, v___x_7097_);
lean_dec(v_val_7084_);
lean_dec(v___x_7098_);
v_t_7079_ = v_snd_7091_;
goto v___jp_7078_;
}
}
}
else
{
lean_object* v_a_7102_; lean_object* v___x_7104_; uint8_t v_isShared_7105_; uint8_t v_isSharedCheck_7109_; 
lean_del_object(v___x_7086_);
lean_dec(v_val_7084_);
v_a_7102_ = lean_ctor_get(v___x_7088_, 0);
v_isSharedCheck_7109_ = !lean_is_exclusive(v___x_7088_);
if (v_isSharedCheck_7109_ == 0)
{
v___x_7104_ = v___x_7088_;
v_isShared_7105_ = v_isSharedCheck_7109_;
goto v_resetjp_7103_;
}
else
{
lean_inc(v_a_7102_);
lean_dec(v___x_7088_);
v___x_7104_ = lean_box(0);
v_isShared_7105_ = v_isSharedCheck_7109_;
goto v_resetjp_7103_;
}
v_resetjp_7103_:
{
lean_object* v___x_7107_; 
if (v_isShared_7105_ == 0)
{
v___x_7107_ = v___x_7104_;
goto v_reusejp_7106_;
}
else
{
lean_object* v_reuseFailAlloc_7108_; 
v_reuseFailAlloc_7108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7108_, 0, v_a_7102_);
v___x_7107_ = v_reuseFailAlloc_7108_;
goto v_reusejp_7106_;
}
v_reusejp_7106_:
{
return v___x_7107_;
}
}
}
}
}
else
{
lean_object* v_a_7111_; lean_object* v___x_7112_; 
lean_dec(v_droppedEntriesRef_7071_);
v_a_7111_ = lean_ctor_get(v___x_7082_, 0);
lean_inc(v_a_7111_);
lean_dec_ref_known(v___x_7082_, 1);
v___x_7112_ = l_List_foldlM___at___00Lean_Meta_LazyDiscrTree_dropKeys_spec__0___redArg(v_a_7111_, v_droppedKeys_7072_, v___y_7073_, v___y_7074_, v___y_7075_, v___y_7076_);
if (lean_ptr_tag(v___x_7112_) == 0)
{
lean_object* v_a_7113_; 
v_a_7113_ = lean_ctor_get(v___x_7112_, 0);
lean_inc(v_a_7113_);
lean_dec_ref_known(v___x_7112_, 1);
v_t_7079_ = v_a_7113_;
goto v___jp_7078_;
}
else
{
lean_object* v_a_7114_; lean_object* v___x_7116_; uint8_t v_isShared_7117_; uint8_t v_isSharedCheck_7121_; 
v_a_7114_ = lean_ctor_get(v___x_7112_, 0);
v_isSharedCheck_7121_ = !lean_is_exclusive(v___x_7112_);
if (v_isSharedCheck_7121_ == 0)
{
v___x_7116_ = v___x_7112_;
v_isShared_7117_ = v_isSharedCheck_7121_;
goto v_resetjp_7115_;
}
else
{
lean_inc(v_a_7114_);
lean_dec(v___x_7112_);
v___x_7116_ = lean_box(0);
v_isShared_7117_ = v_isSharedCheck_7121_;
goto v_resetjp_7115_;
}
v_resetjp_7115_:
{
lean_object* v___x_7119_; 
if (v_isShared_7117_ == 0)
{
v___x_7119_ = v___x_7116_;
goto v_reusejp_7118_;
}
else
{
lean_object* v_reuseFailAlloc_7120_; 
v_reuseFailAlloc_7120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7120_, 0, v_a_7114_);
v___x_7119_ = v_reuseFailAlloc_7120_;
goto v_reusejp_7118_;
}
v_reusejp_7118_:
{
return v___x_7119_;
}
}
}
}
}
else
{
lean_object* v_a_7122_; lean_object* v___x_7124_; uint8_t v_isShared_7125_; uint8_t v_isSharedCheck_7129_; 
lean_dec(v_droppedKeys_7072_);
lean_dec(v_droppedEntriesRef_7071_);
v_a_7122_ = lean_ctor_get(v___x_7082_, 0);
v_isSharedCheck_7129_ = !lean_is_exclusive(v___x_7082_);
if (v_isSharedCheck_7129_ == 0)
{
v___x_7124_ = v___x_7082_;
v_isShared_7125_ = v_isSharedCheck_7129_;
goto v_resetjp_7123_;
}
else
{
lean_inc(v_a_7122_);
lean_dec(v___x_7082_);
v___x_7124_ = lean_box(0);
v_isShared_7125_ = v_isSharedCheck_7129_;
goto v_resetjp_7123_;
}
v_resetjp_7123_:
{
lean_object* v___x_7127_; 
if (v_isShared_7125_ == 0)
{
v___x_7127_ = v___x_7124_;
goto v_reusejp_7126_;
}
else
{
lean_object* v_reuseFailAlloc_7128_; 
v_reuseFailAlloc_7128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7128_, 0, v_a_7122_);
v___x_7127_ = v_reuseFailAlloc_7128_;
goto v_reusejp_7126_;
}
v_reusejp_7126_:
{
return v___x_7127_;
}
}
}
v___jp_7078_:
{
lean_object* v___x_7080_; lean_object* v___x_7081_; 
v___x_7080_ = lean_st_mk_ref(v_t_7079_);
v___x_7081_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_7081_, 0, v___x_7080_);
return v___x_7081_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___lam__0___boxed(lean_object* v_entriesForConst_7130_, lean_object* v_droppedEntriesRef_7131_, lean_object* v_droppedKeys_7132_, lean_object* v___y_7133_, lean_object* v___y_7134_, lean_object* v___y_7135_, lean_object* v___y_7136_, lean_object* v___y_7137_){
_start:
{
lean_object* v_res_7138_; 
v_res_7138_ = l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___lam__0(v_entriesForConst_7130_, v_droppedEntriesRef_7131_, v_droppedKeys_7132_, v___y_7133_, v___y_7134_, v___y_7135_, v___y_7136_);
lean_dec(v___y_7136_);
lean_dec_ref(v___y_7135_);
lean_dec(v___y_7134_);
lean_dec_ref(v___y_7133_);
return v_res_7138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg(lean_object* v_entriesForConst_7140_, lean_object* v_droppedKeys_7141_, lean_object* v_droppedEntriesRef_7142_, lean_object* v_a_7143_, lean_object* v_a_7144_, lean_object* v_a_7145_, lean_object* v_a_7146_){
_start:
{
lean_object* v___f_7148_; lean_object* v___x_7149_; lean_object* v___x_7150_; lean_object* v___x_7151_; lean_object* v___x_7152_; 
v___f_7148_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_7148_, 0, v_entriesForConst_7140_);
lean_closure_set(v___f_7148_, 1, v_droppedEntriesRef_7142_);
lean_closure_set(v___f_7148_, 2, v_droppedKeys_7141_);
v___x_7149_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_7145_);
v___x_7150_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___closed__0));
v___x_7151_ = lean_box(0);
v___x_7152_ = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(v___x_7150_, v___x_7149_, v___f_7148_, v___x_7151_, v_a_7143_, v_a_7144_, v_a_7145_, v_a_7146_);
lean_dec_ref(v___x_7149_);
return v___x_7152_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg___boxed(lean_object* v_entriesForConst_7153_, lean_object* v_droppedKeys_7154_, lean_object* v_droppedEntriesRef_7155_, lean_object* v_a_7156_, lean_object* v_a_7157_, lean_object* v_a_7158_, lean_object* v_a_7159_, lean_object* v_a_7160_){
_start:
{
lean_object* v_res_7161_; 
v_res_7161_ = l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg(v_entriesForConst_7153_, v_droppedKeys_7154_, v_droppedEntriesRef_7155_, v_a_7156_, v_a_7157_, v_a_7158_, v_a_7159_);
lean_dec(v_a_7159_);
lean_dec_ref(v_a_7158_);
lean_dec(v_a_7157_);
lean_dec_ref(v_a_7156_);
return v_res_7161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef(lean_object* v_00_u03b1_7162_, lean_object* v_entriesForConst_7163_, lean_object* v_droppedKeys_7164_, lean_object* v_droppedEntriesRef_7165_, lean_object* v_a_7166_, lean_object* v_a_7167_, lean_object* v_a_7168_, lean_object* v_a_7169_){
_start:
{
lean_object* v___x_7171_; 
v___x_7171_ = l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg(v_entriesForConst_7163_, v_droppedKeys_7164_, v_droppedEntriesRef_7165_, v_a_7166_, v_a_7167_, v_a_7168_, v_a_7169_);
return v___x_7171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___boxed(lean_object* v_00_u03b1_7172_, lean_object* v_entriesForConst_7173_, lean_object* v_droppedKeys_7174_, lean_object* v_droppedEntriesRef_7175_, lean_object* v_a_7176_, lean_object* v_a_7177_, lean_object* v_a_7178_, lean_object* v_a_7179_, lean_object* v_a_7180_){
_start:
{
lean_object* v_res_7181_; 
v_res_7181_ = l_Lean_Meta_LazyDiscrTree_createModuleTreeRef(v_00_u03b1_7172_, v_entriesForConst_7173_, v_droppedKeys_7174_, v_droppedEntriesRef_7175_, v_a_7176_, v_a_7177_, v_a_7178_, v_a_7179_);
lean_dec(v_a_7179_);
lean_dec_ref(v_a_7178_);
lean_dec(v_a_7177_);
lean_dec_ref(v_a_7176_);
return v_res_7181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___lam__0(lean_object* v_moduleRef_7182_, lean_object* v_ty_7183_, lean_object* v___y_7184_, lean_object* v___y_7185_, lean_object* v___y_7186_, lean_object* v___y_7187_){
_start:
{
lean_object* v___x_7189_; lean_object* v___x_7190_; 
v___x_7189_ = lean_st_ref_get(v_moduleRef_7182_);
v___x_7190_ = l_Lean_Meta_LazyDiscrTree_getMatch___redArg(v___x_7189_, v_ty_7183_, v___y_7184_, v___y_7185_, v___y_7186_, v___y_7187_);
if (lean_ptr_tag(v___x_7190_) == 0)
{
lean_object* v_a_7191_; lean_object* v___x_7193_; uint8_t v_isShared_7194_; uint8_t v_isSharedCheck_7201_; 
v_a_7191_ = lean_ctor_get(v___x_7190_, 0);
v_isSharedCheck_7201_ = !lean_is_exclusive(v___x_7190_);
if (v_isSharedCheck_7201_ == 0)
{
v___x_7193_ = v___x_7190_;
v_isShared_7194_ = v_isSharedCheck_7201_;
goto v_resetjp_7192_;
}
else
{
lean_inc(v_a_7191_);
lean_dec(v___x_7190_);
v___x_7193_ = lean_box(0);
v_isShared_7194_ = v_isSharedCheck_7201_;
goto v_resetjp_7192_;
}
v_resetjp_7192_:
{
lean_object* v_fst_7195_; lean_object* v_snd_7196_; lean_object* v___x_7197_; lean_object* v___x_7199_; 
v_fst_7195_ = lean_ctor_get(v_a_7191_, 0);
lean_inc(v_fst_7195_);
v_snd_7196_ = lean_ctor_get(v_a_7191_, 1);
lean_inc(v_snd_7196_);
lean_dec(v_a_7191_);
v___x_7197_ = lean_st_ref_swap(v_moduleRef_7182_, v_snd_7196_);
lean_dec(v___x_7197_);
if (v_isShared_7194_ == 0)
{
lean_ctor_set(v___x_7193_, 0, v_fst_7195_);
v___x_7199_ = v___x_7193_;
goto v_reusejp_7198_;
}
else
{
lean_object* v_reuseFailAlloc_7200_; 
v_reuseFailAlloc_7200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7200_, 0, v_fst_7195_);
v___x_7199_ = v_reuseFailAlloc_7200_;
goto v_reusejp_7198_;
}
v_reusejp_7198_:
{
return v___x_7199_;
}
}
}
else
{
lean_object* v_a_7202_; lean_object* v___x_7204_; uint8_t v_isShared_7205_; uint8_t v_isSharedCheck_7209_; 
v_a_7202_ = lean_ctor_get(v___x_7190_, 0);
v_isSharedCheck_7209_ = !lean_is_exclusive(v___x_7190_);
if (v_isSharedCheck_7209_ == 0)
{
v___x_7204_ = v___x_7190_;
v_isShared_7205_ = v_isSharedCheck_7209_;
goto v_resetjp_7203_;
}
else
{
lean_inc(v_a_7202_);
lean_dec(v___x_7190_);
v___x_7204_ = lean_box(0);
v_isShared_7205_ = v_isSharedCheck_7209_;
goto v_resetjp_7203_;
}
v_resetjp_7203_:
{
lean_object* v___x_7207_; 
if (v_isShared_7205_ == 0)
{
v___x_7207_ = v___x_7204_;
goto v_reusejp_7206_;
}
else
{
lean_object* v_reuseFailAlloc_7208_; 
v_reuseFailAlloc_7208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7208_, 0, v_a_7202_);
v___x_7207_ = v_reuseFailAlloc_7208_;
goto v_reusejp_7206_;
}
v_reusejp_7206_:
{
return v___x_7207_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___lam__0___boxed(lean_object* v_moduleRef_7210_, lean_object* v_ty_7211_, lean_object* v___y_7212_, lean_object* v___y_7213_, lean_object* v___y_7214_, lean_object* v___y_7215_, lean_object* v___y_7216_){
_start:
{
lean_object* v_res_7217_; 
v_res_7217_ = l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___lam__0(v_moduleRef_7210_, v_ty_7211_, v___y_7212_, v___y_7213_, v___y_7214_, v___y_7215_);
lean_dec(v___y_7215_);
lean_dec_ref(v___y_7214_);
lean_dec(v___y_7213_);
lean_dec_ref(v___y_7212_);
lean_dec(v_moduleRef_7210_);
return v_res_7217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg(lean_object* v_moduleRef_7219_, lean_object* v_ty_7220_, lean_object* v_a_7221_, lean_object* v_a_7222_, lean_object* v_a_7223_, lean_object* v_a_7224_){
_start:
{
lean_object* v___f_7226_; lean_object* v___x_7227_; lean_object* v___x_7228_; lean_object* v___x_7229_; lean_object* v___x_7230_; 
v___f_7226_ = lean_alloc_closure((void*)(l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_7226_, 0, v_moduleRef_7219_);
lean_closure_set(v___f_7226_, 1, v_ty_7220_);
v___x_7227_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_7223_);
v___x_7228_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___closed__0));
v___x_7229_ = lean_box(0);
v___x_7230_ = l_Lean_profileitM___at___00Lean_Meta_LazyDiscrTree_findImportMatches_spec__1___redArg(v___x_7228_, v___x_7227_, v___f_7226_, v___x_7229_, v_a_7221_, v_a_7222_, v_a_7223_, v_a_7224_);
lean_dec_ref(v___x_7227_);
return v___x_7230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg___boxed(lean_object* v_moduleRef_7231_, lean_object* v_ty_7232_, lean_object* v_a_7233_, lean_object* v_a_7234_, lean_object* v_a_7235_, lean_object* v_a_7236_, lean_object* v_a_7237_){
_start:
{
lean_object* v_res_7238_; 
v_res_7238_ = l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg(v_moduleRef_7231_, v_ty_7232_, v_a_7233_, v_a_7234_, v_a_7235_, v_a_7236_);
lean_dec(v_a_7236_);
lean_dec_ref(v_a_7235_);
lean_dec(v_a_7234_);
lean_dec_ref(v_a_7233_);
return v_res_7238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches(lean_object* v_00_u03b1_7239_, lean_object* v_moduleRef_7240_, lean_object* v_ty_7241_, lean_object* v_a_7242_, lean_object* v_a_7243_, lean_object* v_a_7244_, lean_object* v_a_7245_){
_start:
{
lean_object* v___x_7247_; 
v___x_7247_ = l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg(v_moduleRef_7240_, v_ty_7241_, v_a_7242_, v_a_7243_, v_a_7244_, v_a_7245_);
return v___x_7247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findModuleMatches___boxed(lean_object* v_00_u03b1_7248_, lean_object* v_moduleRef_7249_, lean_object* v_ty_7250_, lean_object* v_a_7251_, lean_object* v_a_7252_, lean_object* v_a_7253_, lean_object* v_a_7254_, lean_object* v_a_7255_){
_start:
{
lean_object* v_res_7256_; 
v_res_7256_ = l_Lean_Meta_LazyDiscrTree_findModuleMatches(v_00_u03b1_7248_, v_moduleRef_7249_, v_ty_7250_, v_a_7251_, v_a_7252_, v_a_7253_, v_a_7254_);
lean_dec(v_a_7254_);
lean_dec_ref(v_a_7253_);
lean_dec(v_a_7252_);
lean_dec_ref(v_a_7251_);
return v_res_7256_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg(lean_object* v_adjustResult_7257_, lean_object* v_j_7258_, size_t v_sz_7259_, size_t v_i_7260_, lean_object* v_bs_7261_){
_start:
{
uint8_t v___x_7262_; 
v___x_7262_ = lean_usize_dec_lt(v_i_7260_, v_sz_7259_);
if (v___x_7262_ == 0)
{
lean_dec(v_j_7258_);
lean_dec(v_adjustResult_7257_);
return v_bs_7261_;
}
else
{
lean_object* v_v_7263_; lean_object* v___x_7264_; lean_object* v_bs_x27_7265_; lean_object* v___x_7266_; size_t v___x_7267_; size_t v___x_7268_; lean_object* v___x_7269_; 
v_v_7263_ = lean_array_uget(v_bs_7261_, v_i_7260_);
v___x_7264_ = lean_unsigned_to_nat(0u);
v_bs_x27_7265_ = lean_array_uset(v_bs_7261_, v_i_7260_, v___x_7264_);
lean_inc(v_adjustResult_7257_);
lean_inc(v_j_7258_);
v___x_7266_ = lean_apply_2(v_adjustResult_7257_, v_j_7258_, v_v_7263_);
v___x_7267_ = ((size_t)1ULL);
v___x_7268_ = lean_usize_add(v_i_7260_, v___x_7267_);
v___x_7269_ = lean_array_uset(v_bs_x27_7265_, v_i_7260_, v___x_7266_);
v_i_7260_ = v___x_7268_;
v_bs_7261_ = v___x_7269_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg___boxed(lean_object* v_adjustResult_7271_, lean_object* v_j_7272_, lean_object* v_sz_7273_, lean_object* v_i_7274_, lean_object* v_bs_7275_){
_start:
{
size_t v_sz_boxed_7276_; size_t v_i_boxed_7277_; lean_object* v_res_7278_; 
v_sz_boxed_7276_ = lean_unbox_usize(v_sz_7273_);
lean_dec(v_sz_7273_);
v_i_boxed_7277_ = lean_unbox_usize(v_i_7274_);
lean_dec(v_i_7274_);
v_res_7278_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg(v_adjustResult_7271_, v_j_7272_, v_sz_boxed_7276_, v_i_boxed_7277_, v_bs_7275_);
return v_res_7278_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg(lean_object* v_adjustResult_7279_, lean_object* v_j_7280_, lean_object* v_as_7281_, size_t v_i_7282_, size_t v_stop_7283_, lean_object* v_b_7284_){
_start:
{
uint8_t v___x_7285_; 
v___x_7285_ = lean_usize_dec_eq(v_i_7282_, v_stop_7283_);
if (v___x_7285_ == 0)
{
lean_object* v___x_7286_; size_t v_sz_7287_; size_t v___x_7288_; lean_object* v___x_7289_; lean_object* v___x_7290_; size_t v___x_7291_; size_t v___x_7292_; 
v___x_7286_ = lean_array_uget_borrowed(v_as_7281_, v_i_7282_);
v_sz_7287_ = lean_array_size(v___x_7286_);
v___x_7288_ = ((size_t)0ULL);
lean_inc(v___x_7286_);
lean_inc(v_j_7280_);
lean_inc(v_adjustResult_7279_);
v___x_7289_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg(v_adjustResult_7279_, v_j_7280_, v_sz_7287_, v___x_7288_, v___x_7286_);
v___x_7290_ = l_Array_append___redArg(v_b_7284_, v___x_7289_);
lean_dec_ref(v___x_7289_);
v___x_7291_ = ((size_t)1ULL);
v___x_7292_ = lean_usize_add(v_i_7282_, v___x_7291_);
v_i_7282_ = v___x_7292_;
v_b_7284_ = v___x_7290_;
goto _start;
}
else
{
lean_dec(v_j_7280_);
lean_dec(v_adjustResult_7279_);
return v_b_7284_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg___boxed(lean_object* v_adjustResult_7294_, lean_object* v_j_7295_, lean_object* v_as_7296_, lean_object* v_i_7297_, lean_object* v_stop_7298_, lean_object* v_b_7299_){
_start:
{
size_t v_i_boxed_7300_; size_t v_stop_boxed_7301_; lean_object* v_res_7302_; 
v_i_boxed_7300_ = lean_unbox_usize(v_i_7297_);
lean_dec(v_i_7297_);
v_stop_boxed_7301_ = lean_unbox_usize(v_stop_7298_);
lean_dec(v_stop_7298_);
v_res_7302_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg(v_adjustResult_7294_, v_j_7295_, v_as_7296_, v_i_boxed_7300_, v_stop_boxed_7301_, v_b_7299_);
lean_dec_ref(v_as_7296_);
return v_res_7302_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg(lean_object* v_n_7303_, lean_object* v_aa_7304_, lean_object* v_adjustResult_7305_, lean_object* v_n_7306_, lean_object* v_j_7307_, lean_object* v_a_7308_){
_start:
{
lean_object* v_zero_7309_; uint8_t v_isZero_7310_; 
v_zero_7309_ = lean_unsigned_to_nat(0u);
v_isZero_7310_ = lean_nat_dec_eq(v_j_7307_, v_zero_7309_);
if (v_isZero_7310_ == 1)
{
lean_dec(v_j_7307_);
lean_dec(v_adjustResult_7305_);
return v_a_7308_;
}
else
{
lean_object* v_one_7311_; lean_object* v_n_7312_; lean_object* v___x_7313_; lean_object* v___x_7314_; lean_object* v_j_7315_; lean_object* v_b_7316_; lean_object* v___x_7317_; uint8_t v___x_7318_; 
v_one_7311_ = lean_unsigned_to_nat(1u);
v_n_7312_ = lean_nat_sub(v_j_7307_, v_one_7311_);
v___x_7313_ = lean_nat_sub(v_n_7306_, v_j_7307_);
lean_dec(v_j_7307_);
v___x_7314_ = lean_nat_sub(v_n_7303_, v_one_7311_);
v_j_7315_ = lean_nat_sub(v___x_7314_, v___x_7313_);
lean_dec(v___x_7313_);
lean_dec(v___x_7314_);
v_b_7316_ = lean_array_fget_borrowed(v_aa_7304_, v_j_7315_);
v___x_7317_ = lean_array_get_size(v_b_7316_);
v___x_7318_ = lean_nat_dec_lt(v_zero_7309_, v___x_7317_);
if (v___x_7318_ == 0)
{
lean_dec(v_j_7315_);
v_j_7307_ = v_n_7312_;
goto _start;
}
else
{
size_t v___x_7320_; size_t v___x_7321_; lean_object* v___x_7322_; 
v___x_7320_ = ((size_t)0ULL);
v___x_7321_ = lean_usize_of_nat(v___x_7317_);
lean_inc(v_adjustResult_7305_);
v___x_7322_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg(v_adjustResult_7305_, v_j_7315_, v_b_7316_, v___x_7320_, v___x_7321_, v_a_7308_);
v_j_7307_ = v_n_7312_;
v_a_7308_ = v___x_7322_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg___boxed(lean_object* v_n_7324_, lean_object* v_aa_7325_, lean_object* v_adjustResult_7326_, lean_object* v_n_7327_, lean_object* v_j_7328_, lean_object* v_a_7329_){
_start:
{
lean_object* v_res_7330_; 
v_res_7330_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg(v_n_7324_, v_aa_7325_, v_adjustResult_7326_, v_n_7327_, v_j_7328_, v_a_7329_);
lean_dec(v_n_7327_);
lean_dec_ref(v_aa_7325_);
lean_dec(v_n_7324_);
return v_res_7330_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg(lean_object* v_n_7331_, lean_object* v_adjustResult_7332_, lean_object* v_aa_7333_, lean_object* v_n_7334_, lean_object* v_j_7335_, lean_object* v_a_7336_){
_start:
{
lean_object* v_zero_7337_; uint8_t v_isZero_7338_; 
v_zero_7337_ = lean_unsigned_to_nat(0u);
v_isZero_7338_ = lean_nat_dec_eq(v_j_7335_, v_zero_7337_);
if (v_isZero_7338_ == 1)
{
lean_dec(v_adjustResult_7332_);
return v_a_7336_;
}
else
{
lean_object* v_one_7339_; lean_object* v_n_7340_; lean_object* v___x_7341_; lean_object* v___x_7342_; lean_object* v_j_7343_; lean_object* v_b_7344_; lean_object* v___x_7345_; uint8_t v___x_7346_; 
v_one_7339_ = lean_unsigned_to_nat(1u);
v_n_7340_ = lean_nat_sub(v_j_7335_, v_one_7339_);
v___x_7341_ = lean_nat_sub(v_n_7334_, v_j_7335_);
v___x_7342_ = lean_nat_sub(v_n_7331_, v_one_7339_);
v_j_7343_ = lean_nat_sub(v___x_7342_, v___x_7341_);
lean_dec(v___x_7341_);
lean_dec(v___x_7342_);
v_b_7344_ = lean_array_fget_borrowed(v_aa_7333_, v_j_7343_);
v___x_7345_ = lean_array_get_size(v_b_7344_);
v___x_7346_ = lean_nat_dec_lt(v_zero_7337_, v___x_7345_);
if (v___x_7346_ == 0)
{
lean_object* v___x_7347_; 
lean_dec(v_j_7343_);
v___x_7347_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg(v_n_7331_, v_aa_7333_, v_adjustResult_7332_, v_n_7334_, v_n_7340_, v_a_7336_);
return v___x_7347_;
}
else
{
size_t v___x_7348_; size_t v___x_7349_; lean_object* v___x_7350_; lean_object* v___x_7351_; 
v___x_7348_ = ((size_t)0ULL);
v___x_7349_ = lean_usize_of_nat(v___x_7345_);
lean_inc(v_adjustResult_7332_);
v___x_7350_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg(v_adjustResult_7332_, v_j_7343_, v_b_7344_, v___x_7348_, v___x_7349_, v_a_7336_);
v___x_7351_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg(v_n_7331_, v_aa_7333_, v_adjustResult_7332_, v_n_7334_, v_n_7340_, v___x_7350_);
return v___x_7351_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg___boxed(lean_object* v_n_7352_, lean_object* v_adjustResult_7353_, lean_object* v_aa_7354_, lean_object* v_n_7355_, lean_object* v_j_7356_, lean_object* v_a_7357_){
_start:
{
lean_object* v_res_7358_; 
v_res_7358_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg(v_n_7352_, v_adjustResult_7353_, v_aa_7354_, v_n_7355_, v_j_7356_, v_a_7357_);
lean_dec(v_j_7356_);
lean_dec(v_n_7355_);
lean_dec_ref(v_aa_7354_);
lean_dec(v_n_7352_);
return v_res_7358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg(lean_object* v_adjustResult_7359_, lean_object* v_mr_7360_, lean_object* v_a_7361_){
_start:
{
lean_object* v_n_7362_; lean_object* v___x_7363_; 
v_n_7362_ = lean_array_get_size(v_mr_7360_);
v___x_7363_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg(v_n_7362_, v_adjustResult_7359_, v_mr_7360_, v_n_7362_, v_n_7362_, v_a_7361_);
return v___x_7363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg___boxed(lean_object* v_adjustResult_7364_, lean_object* v_mr_7365_, lean_object* v_a_7366_){
_start:
{
lean_object* v_res_7367_; 
v_res_7367_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg(v_adjustResult_7364_, v_mr_7365_, v_a_7366_);
lean_dec_ref(v_mr_7365_);
return v_res_7367_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg(lean_object* v_moduleTreeRef_7368_, lean_object* v_ref_7369_, lean_object* v_addEntry_7370_, lean_object* v_droppedKeys_7371_, lean_object* v_constantsPerTask_7372_, lean_object* v_droppedEntriesRef_7373_, lean_object* v_adjustResult_7374_, lean_object* v_ty_7375_, lean_object* v_a_7376_, lean_object* v_a_7377_, lean_object* v_a_7378_, lean_object* v_a_7379_){
_start:
{
lean_object* v___x_7381_; 
lean_inc_ref(v_ty_7375_);
v___x_7381_ = l_Lean_Meta_LazyDiscrTree_findModuleMatches___redArg(v_moduleTreeRef_7368_, v_ty_7375_, v_a_7376_, v_a_7377_, v_a_7378_, v_a_7379_);
if (lean_ptr_tag(v___x_7381_) == 0)
{
lean_object* v_a_7382_; lean_object* v___x_7383_; 
v_a_7382_ = lean_ctor_get(v___x_7381_, 0);
lean_inc(v_a_7382_);
lean_dec_ref_known(v___x_7381_, 1);
v___x_7383_ = l_Lean_Meta_LazyDiscrTree_findImportMatches___redArg(v_ref_7369_, v_addEntry_7370_, v_droppedKeys_7371_, v_constantsPerTask_7372_, v_droppedEntriesRef_7373_, v_ty_7375_, v_a_7376_, v_a_7377_, v_a_7378_, v_a_7379_);
if (lean_ptr_tag(v___x_7383_) == 0)
{
lean_object* v_a_7384_; lean_object* v___x_7386_; uint8_t v_isShared_7387_; uint8_t v_isSharedCheck_7397_; 
v_a_7384_ = lean_ctor_get(v___x_7383_, 0);
v_isSharedCheck_7397_ = !lean_is_exclusive(v___x_7383_);
if (v_isSharedCheck_7397_ == 0)
{
v___x_7386_ = v___x_7383_;
v_isShared_7387_ = v_isSharedCheck_7397_;
goto v_resetjp_7385_;
}
else
{
lean_inc(v_a_7384_);
lean_dec(v___x_7383_);
v___x_7386_ = lean_box(0);
v_isShared_7387_ = v_isSharedCheck_7397_;
goto v_resetjp_7385_;
}
v_resetjp_7385_:
{
lean_object* v___x_7388_; lean_object* v___x_7389_; lean_object* v___x_7390_; lean_object* v___x_7391_; lean_object* v___x_7392_; lean_object* v___x_7393_; lean_object* v___x_7395_; 
v___x_7388_ = l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg(v_a_7382_);
v___x_7389_ = l_Lean_Meta_LazyDiscrTree_MatchResult_size___redArg(v_a_7384_);
v___x_7390_ = lean_nat_add(v___x_7388_, v___x_7389_);
lean_dec(v___x_7389_);
lean_dec(v___x_7388_);
v___x_7391_ = lean_mk_empty_array_with_capacity(v___x_7390_);
lean_dec(v___x_7390_);
lean_inc(v_adjustResult_7374_);
v___x_7392_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg(v_adjustResult_7374_, v_a_7382_, v___x_7391_);
lean_dec(v_a_7382_);
v___x_7393_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg(v_adjustResult_7374_, v_a_7384_, v___x_7392_);
lean_dec(v_a_7384_);
if (v_isShared_7387_ == 0)
{
lean_ctor_set(v___x_7386_, 0, v___x_7393_);
v___x_7395_ = v___x_7386_;
goto v_reusejp_7394_;
}
else
{
lean_object* v_reuseFailAlloc_7396_; 
v_reuseFailAlloc_7396_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7396_, 0, v___x_7393_);
v___x_7395_ = v_reuseFailAlloc_7396_;
goto v_reusejp_7394_;
}
v_reusejp_7394_:
{
return v___x_7395_;
}
}
}
else
{
lean_object* v_a_7398_; lean_object* v___x_7400_; uint8_t v_isShared_7401_; uint8_t v_isSharedCheck_7405_; 
lean_dec(v_a_7382_);
lean_dec(v_adjustResult_7374_);
v_a_7398_ = lean_ctor_get(v___x_7383_, 0);
v_isSharedCheck_7405_ = !lean_is_exclusive(v___x_7383_);
if (v_isSharedCheck_7405_ == 0)
{
v___x_7400_ = v___x_7383_;
v_isShared_7401_ = v_isSharedCheck_7405_;
goto v_resetjp_7399_;
}
else
{
lean_inc(v_a_7398_);
lean_dec(v___x_7383_);
v___x_7400_ = lean_box(0);
v_isShared_7401_ = v_isSharedCheck_7405_;
goto v_resetjp_7399_;
}
v_resetjp_7399_:
{
lean_object* v___x_7403_; 
if (v_isShared_7401_ == 0)
{
v___x_7403_ = v___x_7400_;
goto v_reusejp_7402_;
}
else
{
lean_object* v_reuseFailAlloc_7404_; 
v_reuseFailAlloc_7404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7404_, 0, v_a_7398_);
v___x_7403_ = v_reuseFailAlloc_7404_;
goto v_reusejp_7402_;
}
v_reusejp_7402_:
{
return v___x_7403_;
}
}
}
}
else
{
lean_object* v_a_7406_; lean_object* v___x_7408_; uint8_t v_isShared_7409_; uint8_t v_isSharedCheck_7413_; 
lean_dec_ref(v_ty_7375_);
lean_dec(v_adjustResult_7374_);
lean_dec(v_droppedEntriesRef_7373_);
lean_dec(v_constantsPerTask_7372_);
lean_dec(v_droppedKeys_7371_);
lean_dec_ref(v_addEntry_7370_);
v_a_7406_ = lean_ctor_get(v___x_7381_, 0);
v_isSharedCheck_7413_ = !lean_is_exclusive(v___x_7381_);
if (v_isSharedCheck_7413_ == 0)
{
v___x_7408_ = v___x_7381_;
v_isShared_7409_ = v_isSharedCheck_7413_;
goto v_resetjp_7407_;
}
else
{
lean_inc(v_a_7406_);
lean_dec(v___x_7381_);
v___x_7408_ = lean_box(0);
v_isShared_7409_ = v_isSharedCheck_7413_;
goto v_resetjp_7407_;
}
v_resetjp_7407_:
{
lean_object* v___x_7411_; 
if (v_isShared_7409_ == 0)
{
v___x_7411_ = v___x_7408_;
goto v_reusejp_7410_;
}
else
{
lean_object* v_reuseFailAlloc_7412_; 
v_reuseFailAlloc_7412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7412_, 0, v_a_7406_);
v___x_7411_ = v_reuseFailAlloc_7412_;
goto v_reusejp_7410_;
}
v_reusejp_7410_:
{
return v___x_7411_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg___boxed(lean_object* v_moduleTreeRef_7414_, lean_object* v_ref_7415_, lean_object* v_addEntry_7416_, lean_object* v_droppedKeys_7417_, lean_object* v_constantsPerTask_7418_, lean_object* v_droppedEntriesRef_7419_, lean_object* v_adjustResult_7420_, lean_object* v_ty_7421_, lean_object* v_a_7422_, lean_object* v_a_7423_, lean_object* v_a_7424_, lean_object* v_a_7425_, lean_object* v_a_7426_){
_start:
{
lean_object* v_res_7427_; 
v_res_7427_ = l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg(v_moduleTreeRef_7414_, v_ref_7415_, v_addEntry_7416_, v_droppedKeys_7417_, v_constantsPerTask_7418_, v_droppedEntriesRef_7419_, v_adjustResult_7420_, v_ty_7421_, v_a_7422_, v_a_7423_, v_a_7424_, v_a_7425_);
lean_dec(v_a_7425_);
lean_dec_ref(v_a_7424_);
lean_dec(v_a_7423_);
lean_dec_ref(v_a_7422_);
lean_dec(v_ref_7415_);
return v_res_7427_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatchesExt(lean_object* v_00_u03b1_7428_, lean_object* v_00_u03b2_7429_, lean_object* v_moduleTreeRef_7430_, lean_object* v_ref_7431_, lean_object* v_addEntry_7432_, lean_object* v_droppedKeys_7433_, lean_object* v_constantsPerTask_7434_, lean_object* v_droppedEntriesRef_7435_, lean_object* v_adjustResult_7436_, lean_object* v_ty_7437_, lean_object* v_a_7438_, lean_object* v_a_7439_, lean_object* v_a_7440_, lean_object* v_a_7441_){
_start:
{
lean_object* v___x_7443_; 
v___x_7443_ = l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg(v_moduleTreeRef_7430_, v_ref_7431_, v_addEntry_7432_, v_droppedKeys_7433_, v_constantsPerTask_7434_, v_droppedEntriesRef_7435_, v_adjustResult_7436_, v_ty_7437_, v_a_7438_, v_a_7439_, v_a_7440_, v_a_7441_);
return v___x_7443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatchesExt___boxed(lean_object* v_00_u03b1_7444_, lean_object* v_00_u03b2_7445_, lean_object* v_moduleTreeRef_7446_, lean_object* v_ref_7447_, lean_object* v_addEntry_7448_, lean_object* v_droppedKeys_7449_, lean_object* v_constantsPerTask_7450_, lean_object* v_droppedEntriesRef_7451_, lean_object* v_adjustResult_7452_, lean_object* v_ty_7453_, lean_object* v_a_7454_, lean_object* v_a_7455_, lean_object* v_a_7456_, lean_object* v_a_7457_, lean_object* v_a_7458_){
_start:
{
lean_object* v_res_7459_; 
v_res_7459_ = l_Lean_Meta_LazyDiscrTree_findMatchesExt(v_00_u03b1_7444_, v_00_u03b2_7445_, v_moduleTreeRef_7446_, v_ref_7447_, v_addEntry_7448_, v_droppedKeys_7449_, v_constantsPerTask_7450_, v_droppedEntriesRef_7451_, v_adjustResult_7452_, v_ty_7453_, v_a_7454_, v_a_7455_, v_a_7456_, v_a_7457_);
lean_dec(v_a_7457_);
lean_dec_ref(v_a_7456_);
lean_dec(v_a_7455_);
lean_dec_ref(v_a_7454_);
lean_dec(v_ref_7447_);
return v_res_7459_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0(lean_object* v_00_u03b1_7460_, lean_object* v_00_u03b2_7461_, lean_object* v_adjustResult_7462_, lean_object* v_mr_7463_, lean_object* v_a_7464_){
_start:
{
lean_object* v___x_7465_; 
v___x_7465_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___redArg(v_adjustResult_7462_, v_mr_7463_, v_a_7464_);
return v___x_7465_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0___boxed(lean_object* v_00_u03b1_7466_, lean_object* v_00_u03b2_7467_, lean_object* v_adjustResult_7468_, lean_object* v_mr_7469_, lean_object* v_a_7470_){
_start:
{
lean_object* v_res_7471_; 
v_res_7471_ = l_Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0(v_00_u03b1_7466_, v_00_u03b2_7467_, v_adjustResult_7468_, v_mr_7469_, v_a_7470_);
lean_dec_ref(v_mr_7469_);
return v_res_7471_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0(lean_object* v_00_u03b1_7472_, lean_object* v_00_u03b2_7473_, lean_object* v_adjustResult_7474_, lean_object* v_j_7475_, size_t v_sz_7476_, size_t v_i_7477_, lean_object* v_bs_7478_){
_start:
{
lean_object* v___x_7479_; 
v___x_7479_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___redArg(v_adjustResult_7474_, v_j_7475_, v_sz_7476_, v_i_7477_, v_bs_7478_);
return v___x_7479_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0___boxed(lean_object* v_00_u03b1_7480_, lean_object* v_00_u03b2_7481_, lean_object* v_adjustResult_7482_, lean_object* v_j_7483_, lean_object* v_sz_7484_, lean_object* v_i_7485_, lean_object* v_bs_7486_){
_start:
{
size_t v_sz_boxed_7487_; size_t v_i_boxed_7488_; lean_object* v_res_7489_; 
v_sz_boxed_7487_ = lean_unbox_usize(v_sz_7484_);
lean_dec(v_sz_7484_);
v_i_boxed_7488_ = lean_unbox_usize(v_i_7485_);
lean_dec(v_i_7485_);
v_res_7489_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__0(v_00_u03b1_7480_, v_00_u03b2_7481_, v_adjustResult_7482_, v_j_7483_, v_sz_boxed_7487_, v_i_boxed_7488_, v_bs_7486_);
return v_res_7489_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1(lean_object* v_00_u03b1_7490_, lean_object* v_00_u03b2_7491_, lean_object* v_adjustResult_7492_, lean_object* v_j_7493_, lean_object* v_as_7494_, size_t v_i_7495_, size_t v_stop_7496_, lean_object* v_b_7497_){
_start:
{
lean_object* v___x_7498_; 
v___x_7498_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___redArg(v_adjustResult_7492_, v_j_7493_, v_as_7494_, v_i_7495_, v_stop_7496_, v_b_7497_);
return v___x_7498_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1___boxed(lean_object* v_00_u03b1_7499_, lean_object* v_00_u03b2_7500_, lean_object* v_adjustResult_7501_, lean_object* v_j_7502_, lean_object* v_as_7503_, lean_object* v_i_7504_, lean_object* v_stop_7505_, lean_object* v_b_7506_){
_start:
{
size_t v_i_boxed_7507_; size_t v_stop_boxed_7508_; lean_object* v_res_7509_; 
v_i_boxed_7507_ = lean_unbox_usize(v_i_7504_);
lean_dec(v_i_7504_);
v_stop_boxed_7508_ = lean_unbox_usize(v_stop_7505_);
lean_dec(v_stop_7505_);
v_res_7509_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__1(v_00_u03b1_7499_, v_00_u03b2_7500_, v_adjustResult_7501_, v_j_7502_, v_as_7503_, v_i_boxed_7507_, v_stop_boxed_7508_, v_b_7506_);
lean_dec_ref(v_as_7503_);
return v_res_7509_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2(lean_object* v_00_u03b2_7510_, lean_object* v_n_7511_, lean_object* v_00_u03b1_7512_, lean_object* v_adjustResult_7513_, lean_object* v_aa_7514_, lean_object* v_n_7515_, lean_object* v_j_7516_, lean_object* v_a_7517_, lean_object* v_a_7518_){
_start:
{
lean_object* v___x_7519_; 
v___x_7519_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___redArg(v_n_7511_, v_adjustResult_7513_, v_aa_7514_, v_n_7515_, v_j_7516_, v_a_7518_);
return v___x_7519_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2___boxed(lean_object* v_00_u03b2_7520_, lean_object* v_n_7521_, lean_object* v_00_u03b1_7522_, lean_object* v_adjustResult_7523_, lean_object* v_aa_7524_, lean_object* v_n_7525_, lean_object* v_j_7526_, lean_object* v_a_7527_, lean_object* v_a_7528_){
_start:
{
lean_object* v_res_7529_; 
v_res_7529_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2(v_00_u03b2_7520_, v_n_7521_, v_00_u03b1_7522_, v_adjustResult_7523_, v_aa_7524_, v_n_7525_, v_j_7526_, v_a_7527_, v_a_7528_);
lean_dec(v_j_7526_);
lean_dec(v_n_7525_);
lean_dec_ref(v_aa_7524_);
lean_dec(v_n_7521_);
return v_res_7529_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3(lean_object* v_00_u03b2_7530_, lean_object* v_n_7531_, lean_object* v_00_u03b1_7532_, lean_object* v_aa_7533_, lean_object* v_adjustResult_7534_, lean_object* v_n_7535_, lean_object* v_j_7536_, lean_object* v_a_7537_, lean_object* v_a_7538_){
_start:
{
lean_object* v___x_7539_; 
v___x_7539_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___redArg(v_n_7531_, v_aa_7533_, v_adjustResult_7534_, v_n_7535_, v_j_7536_, v_a_7538_);
return v___x_7539_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3___boxed(lean_object* v_00_u03b2_7540_, lean_object* v_n_7541_, lean_object* v_00_u03b1_7542_, lean_object* v_aa_7543_, lean_object* v_adjustResult_7544_, lean_object* v_n_7545_, lean_object* v_j_7546_, lean_object* v_a_7547_, lean_object* v_a_7548_){
_start:
{
lean_object* v_res_7549_; 
v_res_7549_ = l___private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00__private_Init_Data_Nat_Fold_0__Nat_foldTR_loop___at___00Lean_Meta_LazyDiscrTree_MatchResult_appendResultsAux___at___00Lean_Meta_LazyDiscrTree_findMatchesExt_spec__0_spec__2_spec__3(v_00_u03b2_7540_, v_n_7541_, v_00_u03b1_7542_, v_aa_7543_, v_adjustResult_7544_, v_n_7545_, v_j_7546_, v_a_7547_, v_a_7548_);
lean_dec(v_n_7545_);
lean_dec_ref(v_aa_7543_);
lean_dec(v_n_7541_);
return v_res_7549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg___lam__0(lean_object* v_x_7550_, lean_object* v_v_7551_){
_start:
{
lean_inc(v_v_7551_);
return v_v_7551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg___lam__0___boxed(lean_object* v_x_7552_, lean_object* v_v_7553_){
_start:
{
lean_object* v_res_7554_; 
v_res_7554_ = l_Lean_Meta_LazyDiscrTree_findMatches___redArg___lam__0(v_x_7552_, v_v_7553_);
lean_dec(v_v_7553_);
lean_dec(v_x_7552_);
return v_res_7554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg(lean_object* v_ref_7556_, lean_object* v_addEntry_7557_, lean_object* v_droppedKeys_7558_, lean_object* v_constantsPerTask_7559_, lean_object* v_droppedEntriesRef_7560_, lean_object* v_ty_7561_, lean_object* v_a_7562_, lean_object* v_a_7563_, lean_object* v_a_7564_, lean_object* v_a_7565_){
_start:
{
lean_object* v___f_7567_; lean_object* v___x_7568_; 
v___f_7567_ = ((lean_object*)(l_Lean_Meta_LazyDiscrTree_findMatches___redArg___closed__0));
lean_inc(v_droppedEntriesRef_7560_);
lean_inc(v_droppedKeys_7558_);
lean_inc_ref(v_addEntry_7557_);
v___x_7568_ = l_Lean_Meta_LazyDiscrTree_createModuleTreeRef___redArg(v_addEntry_7557_, v_droppedKeys_7558_, v_droppedEntriesRef_7560_, v_a_7562_, v_a_7563_, v_a_7564_, v_a_7565_);
if (lean_ptr_tag(v___x_7568_) == 0)
{
lean_object* v_a_7569_; lean_object* v___x_7570_; 
v_a_7569_ = lean_ctor_get(v___x_7568_, 0);
lean_inc(v_a_7569_);
lean_dec_ref_known(v___x_7568_, 1);
v___x_7570_ = l_Lean_Meta_LazyDiscrTree_findMatchesExt___redArg(v_a_7569_, v_ref_7556_, v_addEntry_7557_, v_droppedKeys_7558_, v_constantsPerTask_7559_, v_droppedEntriesRef_7560_, v___f_7567_, v_ty_7561_, v_a_7562_, v_a_7563_, v_a_7564_, v_a_7565_);
return v___x_7570_;
}
else
{
lean_object* v_a_7571_; lean_object* v___x_7573_; uint8_t v_isShared_7574_; uint8_t v_isSharedCheck_7578_; 
lean_dec_ref(v_ty_7561_);
lean_dec(v_droppedEntriesRef_7560_);
lean_dec(v_constantsPerTask_7559_);
lean_dec(v_droppedKeys_7558_);
lean_dec_ref(v_addEntry_7557_);
v_a_7571_ = lean_ctor_get(v___x_7568_, 0);
v_isSharedCheck_7578_ = !lean_is_exclusive(v___x_7568_);
if (v_isSharedCheck_7578_ == 0)
{
v___x_7573_ = v___x_7568_;
v_isShared_7574_ = v_isSharedCheck_7578_;
goto v_resetjp_7572_;
}
else
{
lean_inc(v_a_7571_);
lean_dec(v___x_7568_);
v___x_7573_ = lean_box(0);
v_isShared_7574_ = v_isSharedCheck_7578_;
goto v_resetjp_7572_;
}
v_resetjp_7572_:
{
lean_object* v___x_7576_; 
if (v_isShared_7574_ == 0)
{
v___x_7576_ = v___x_7573_;
goto v_reusejp_7575_;
}
else
{
lean_object* v_reuseFailAlloc_7577_; 
v_reuseFailAlloc_7577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7577_, 0, v_a_7571_);
v___x_7576_ = v_reuseFailAlloc_7577_;
goto v_reusejp_7575_;
}
v_reusejp_7575_:
{
return v___x_7576_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___redArg___boxed(lean_object* v_ref_7579_, lean_object* v_addEntry_7580_, lean_object* v_droppedKeys_7581_, lean_object* v_constantsPerTask_7582_, lean_object* v_droppedEntriesRef_7583_, lean_object* v_ty_7584_, lean_object* v_a_7585_, lean_object* v_a_7586_, lean_object* v_a_7587_, lean_object* v_a_7588_, lean_object* v_a_7589_){
_start:
{
lean_object* v_res_7590_; 
v_res_7590_ = l_Lean_Meta_LazyDiscrTree_findMatches___redArg(v_ref_7579_, v_addEntry_7580_, v_droppedKeys_7581_, v_constantsPerTask_7582_, v_droppedEntriesRef_7583_, v_ty_7584_, v_a_7585_, v_a_7586_, v_a_7587_, v_a_7588_);
lean_dec(v_a_7588_);
lean_dec_ref(v_a_7587_);
lean_dec(v_a_7586_);
lean_dec_ref(v_a_7585_);
lean_dec(v_ref_7579_);
return v_res_7590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches(lean_object* v_00_u03b1_7591_, lean_object* v_ref_7592_, lean_object* v_addEntry_7593_, lean_object* v_droppedKeys_7594_, lean_object* v_constantsPerTask_7595_, lean_object* v_droppedEntriesRef_7596_, lean_object* v_ty_7597_, lean_object* v_a_7598_, lean_object* v_a_7599_, lean_object* v_a_7600_, lean_object* v_a_7601_){
_start:
{
lean_object* v___x_7603_; 
v___x_7603_ = l_Lean_Meta_LazyDiscrTree_findMatches___redArg(v_ref_7592_, v_addEntry_7593_, v_droppedKeys_7594_, v_constantsPerTask_7595_, v_droppedEntriesRef_7596_, v_ty_7597_, v_a_7598_, v_a_7599_, v_a_7600_, v_a_7601_);
return v___x_7603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_LazyDiscrTree_findMatches___boxed(lean_object* v_00_u03b1_7604_, lean_object* v_ref_7605_, lean_object* v_addEntry_7606_, lean_object* v_droppedKeys_7607_, lean_object* v_constantsPerTask_7608_, lean_object* v_droppedEntriesRef_7609_, lean_object* v_ty_7610_, lean_object* v_a_7611_, lean_object* v_a_7612_, lean_object* v_a_7613_, lean_object* v_a_7614_, lean_object* v_a_7615_){
_start:
{
lean_object* v_res_7616_; 
v_res_7616_ = l_Lean_Meta_LazyDiscrTree_findMatches(v_00_u03b1_7604_, v_ref_7605_, v_addEntry_7606_, v_droppedKeys_7607_, v_constantsPerTask_7608_, v_droppedEntriesRef_7609_, v_ty_7610_, v_a_7611_, v_a_7612_, v_a_7613_, v_a_7614_);
lean_dec(v_a_7614_);
lean_dec_ref(v_a_7613_);
lean_dec(v_a_7612_);
lean_dec_ref(v_a_7611_);
lean_dec(v_ref_7605_);
return v_res_7616_;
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
